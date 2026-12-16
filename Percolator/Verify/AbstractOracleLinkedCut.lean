import Percolator.OracleAdapter
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

/-!
Forward cut of `OracleAdapter.handleCrank` at its Core CPI syscall (Issue #176).

`Par m p k` says that the program `m` is the prefix `p` followed by the continuation `k`. `crankPre` is the
text of `handleCrank` with its last two statements replaced by returning their arguments, and `invokeStage`
is `invokeOracleUpdate` up to the syscall. `crank_cut` and `invoke_cut` prove, by a syntax-directed search
over binds, conditionals and join points, that the handler is exactly these prefixes followed by the syscall,
its return-code check and the publication commit. Kernel witnesses evaluate the prefixes and never the
syscall.
-/
namespace Percolator.Verify.AbstractOracleLinkedCut

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Math Percolator Percolator.OracleAdapter

/-- `m` is the prefix `p` followed by the continuation `k`. -/
def Par {α : Type} (m : SolanaM Unit) (p : SolanaM α) (k : α → SolanaM Unit) : Prop :=
  ∀ s, m s = (p >>= k) s

theorem par_pure {α : Type} (a : α) (k : α → SolanaM Unit) : Par (k a) (pure a) k := fun _ => rfl

theorem par_bind {α β : Type} {x : SolanaM β} {f : β → SolanaM Unit} {g : β → SolanaM α}
    {k : α → SolanaM Unit} (h : ∀ b, Par (f b) (g b) k) : Par (x >>= f) (x >>= g) k := fun s => by
  change SolanaM.bind x f s = SolanaM.bind (SolanaM.bind x g) k s
  unfold SolanaM.bind
  cases x s with
  | ok b t => exact h b t
  | err e t => rfl

theorem par_ite {α : Type} (c : Prop) [Decidable c] {a b : SolanaM Unit} {p q : SolanaM α}
    {k : α → SolanaM Unit} (ha : Par a p k) (hb : Par b q k) :
    Par (if c then a else b) (if c then p else q) k := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ha
  · simpa only [hc, ↓reduceIte] using hb

/-- Syntax-directed `Par` search. -/
macro "par_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact par_pure _ _
  | with_reducible apply par_bind
  | with_reducible apply par_ite
  | with_reducible intro _
  | with_reducible split
  | dsimp only)

/-- Arguments of the crank tail: adapter, market, authority, Core program, price, funding sign and size,
    publication id and slot. -/
abbrev CrankArgs : Type :=
  AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8 × UInt64 × UInt64 × UInt64

/-- `handleCrank` up to its CPI builder, returning the arguments of the builder and of the commit. -/
def crankPre (input : Ptr) : SolanaM CrankArgs := do
  let (n, adp, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt         ← AccountView.nextCursor adp
  let feed        ← AccountView.nextCursor mkt
  let oracAuthPda ← AccountView.nextCursor feed
  let percProg    ← AccountView.nextCursor oracAuthPda

  SolanaM.require ((← rawLoadU8 adp) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 feed) == ABI.nonDupMarker &&
                   (← rawLoadU8 oracAuthPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) progId) Err.illegalOwner
  let adpLen ← AccountView.dataLen adp
  SolanaM.require (validAdapterSize adpLen) Err.invalidAccountData
  let aData := AccountView.dataPtr adp
  SolanaM.require ((← loadU32 aData AdpOff.magic) == MAGIC_ADAPTER) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (aData + AdpOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (aData + AdpOff.market))   PErr.marketMismatch

  let (curSlot, curTs) ← getClockSlotAndTs
  let maxAge     ← loadU64 aData AdpOff.maxFeedAge
  let maxConfBps ← loadU64 aData AdpOff.maxConfBps
  let feedType   ← loadU8  aData AdpOff.feedType
  let flags      ← loadU8  aData AdpOff.flags
  let alphaBps   ← loadU64 aData AdpOff.ewmaAlphaBps
  let prevEwma   ← loadU64 aData AdpOff.ewmaPrice
  let isHybrid   := (flags &&& FLAG_HYBRID_AH) != 0
  let useEwma    := alphaBps > 0 || isHybrid

  let (rawBaseP, baseC) ← parseOracleFeed feed
    (aData + AdpOff.feedAccount) (aData + AdpOff.feedOwner) (aData + AdpOff.feedId)
    feedType ((flags &&& FLAG_PIN_FID) != 0) isHybrid maxAge curSlot curTs
  let baseConfOk : Bool ← if rawBaseP > 0 then do
      let maxBaseC ← mulDiv64 rawBaseP maxConfBps BPS_DEN
      if baseC <= maxBaseC then pure true else pure false
    else pure false
  let newBaseId ← (if isHybrid then
      prepareHybridBase adp mkt feed percProg adpLen curSlot feedType (rawBaseP > 0 && baseConfOk)
    else pure 0)
  let baseP ← if rawBaseP > 0 && baseConfOk && (!isHybrid || newBaseId != 0) then do
      if useEwma then
        SolanaM.require (← AccountView.isWritable adp) Err.invalidAccountData
        let maxDevBps ← loadU64 aData AdpOff.ewmaMaxDevBps
        let clampedBase ← if maxDevBps > 0 && prevEwma > 0 then do
            let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
            if rawBaseP > prevEwma then
              let d := rawBaseP - prevEwma
              pure (if d > maxDev then prevEwma + maxDev else rawBaseP)
            else
              let d := prevEwma - rawBaseP
              pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawBaseP)
          else pure rawBaseP
        let nextEwma := ewmaBlendU64 prevEwma clampedBase alphaBps
        storeU64 aData AdpOff.ewmaPrice nextEwma
        pure nextEwma
      else pure rawBaseP
    else if isHybrid then do
      if rawBaseP == 0 then
        SolanaM.require (prevEwma > 0) OErr.feedStale
      else
        SolanaM.require (prevEwma > 0) OErr.feedWideConf
      pure prevEwma
    else SolanaM.fail OErr.feedWideConf

  let feedPrice ← if (flags &&& FLAG_HAS_QUOTE) != 0 then do
      SolanaM.require (n >= 6) Err.notEnoughAccountKeys
      let qFeed ← AccountView.nextCursor percProg
      SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
      let qType ← loadU8 aData AdpOff.quoteFeedType
      let (qP, qC) ← parseOracleFeed qFeed
        (aData + AdpOff.quoteFeed) (aData + AdpOff.quoteFeedOwner) (aData + AdpOff.quoteFeedId)
        qType ((flags &&& FLAG_PIN_QFID) != 0) false maxAge curSlot curTs
      let maxQC ← mulDiv64 qP maxConfBps BPS_DEN
      SolanaM.require (qC <= maxQC) OErr.feedWideConf
      let ratioP ← mulDiv64 baseP POS_SCALE qP
      SolanaM.require (ratioP > 0 && ratioP <= MAX_PRICE) PErr.invalidParams
      pure ratioP
    else pure baseP

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let oldP ← loadU64 mData MktOff.markPrice
  let lastSlot ← loadU64 mData MktOff.lastOracleSlot
  let oiL ← loadU64 mData MktOff.oiLong
  let oiS ← loadU64 mData MktOff.oiShort
  let rL  ← loadU64 mData MktOff.rawBasisLong
  let rS  ← loadU64 mData MktOff.rawBasisShort
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0

  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let mktFundCfg ← loadU64 mData MktOff.fundingCfg
  let rawFundBps ← loadU64 aData AdpOff.fundingBpsPerStep
  let (newP, fundSign, fundE6) ←
    computeCrankStep oldP feedPrice rawMaxMove rawFundBps mktFundCfg curSlot lastSlot isEmpty

  return (adp, mkt, oracAuthPda, percProg, newP, fundSign, fundE6, newBaseId, curSlot)

/-- The crank tail on the returned arguments. -/
def crankTail (t : CrankArgs) : SolanaM Unit :=
  invokeOracleUpdate t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 >>= fun _ =>
    commitBasePublication (AccountView.dataPtr t.1) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2

theorem crank_cut (input : Ptr) : Par (handleCrank input) (crankPre input) crankTail := by
  unfold handleCrank crankPre
  par_auto
  all_goals
    rename_i heq
    cases heq
    exact par_pure _ _

/-- `invokeOracleUpdate` up to the syscall, returning the instruction, infos and signer-seed pointers. -/
def invokeStage (adp mkt oracAuthPda percProg : AccountView)
    (newP : UInt64) (fundSign : UInt8) (fundE6 : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  let buf ← stackAlloc 280
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 208
  storeU8  data 0  IxOp.updateOracle
  storeU64 data 1  newP
  storeU8  data 9  fundSign
  storeU64 data 10 fundE6
  writeMeta metas        mkt         1 0
  writeMeta (metas + 16) oracAuthPda 0 1
  writeAccountInfo infos        mkt
  writeAccountInfo (infos + 56) oracAuthPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
  let bump ← loadU8 (AccountView.dataPtr adp) AdpOff.pdaBump
  let signersArr ← writeOracPdaSeeds sbuf (AccountView.keyPtr adp) bump
  return (buf, infos, signersArr)

/-- The syscall and its return-code check on the staged pointers. -/
def invokeTail (t : Ptr × Ptr × Ptr) : SolanaM Unit :=
  sysInvokeSignedC t.1 t.2.1 2 t.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc

theorem invoke_cut (adp mkt orac perc : AccountView) (newP : UInt64) (fs : UInt8) (fe : UInt64) :
    Par (invokeOracleUpdate adp mkt orac perc newP fs fe) (invokeStage adp mkt orac perc newP fs fe)
      invokeTail := by
  unfold invokeOracleUpdate invokeStage
  par_auto
  exact par_pure _ _

/-- **Forward cut.** If the crank prefix ends in `sA` with arguments `t`, the CPI stage ends in `sPre` with
    pointers `q`, the syscall at `sPre` returns 0 in `sCpi`, and the publication commit then ends in `post`,
    then `handleCrank` ends in `post`. -/
theorem crank_forward {input : Ptr} {s sA sPre sCpi post : SvmState} {t : CrankArgs} {q : Ptr × Ptr × Ptr}
    (hPre : crankPre input s = .ok t sA)
    (hStage : invokeStage t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 sA = .ok q sPre)
    (hSys : sysInvokeSignedC q.1 q.2.1 2 q.2.2 1 sPre = .ok 0 sCpi)
    (hCommit : commitBasePublication (AccountView.dataPtr t.1) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2 sCpi =
      .ok () post) : handleCrank input s = .ok () post := by
  rw [crank_cut input s]
  refine (bind_ok_iff ..).mpr ⟨t, sA, hPre, (bind_ok_iff ..).mpr ⟨(), sCpi, ?_, hCommit⟩⟩
  rw [invoke_cut _ _ _ _ _ _ _ sA]
  exact (bind_ok_iff ..).mpr ⟨q, sPre, hStage, (bind_ok_iff ..).mpr ⟨0, sCpi, hSys, rfl⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCut."
end Percolator.Verify.AbstractOracleLinkedCut
