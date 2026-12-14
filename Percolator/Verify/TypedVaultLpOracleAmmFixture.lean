import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Concrete 8-account Core Op 23 + `OracleAmmMatcher` fixture and fast-evaluation marshaling helpers
for `TypedVaultLpOracleAmmWitness` (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultLpOracleAmmHandler Percolator.Verify.TypedVaultLpWitnessFixture

def sampleTakerPflKey : Pubkey := ⟨0x54414b45525f5046, 0x4c00000000000010, 0, 16⟩
def sampleMktKey : Pubkey := ⟨0x4d41524b45545f31, 0x0000000000000011, 0, 17⟩
def sampleFeedKey : Pubkey := ⟨0x4f5241434c455f46, 0x4545440000000012, 0, 18⟩
def sampleFeedOwnerKey : Pubkey := ⟨0x464545445f4f574e, 0x4552000000000013, 0, 19⟩

/-- 104-byte active `Leg` on market 1 (`rawBasis = 100000`, `entryK = K_ZERO`, `posPnl = 0`,
`cachedMm = lockedMm = 5000`, `cachedIm = 10000`, `lastRefreshSlot = 10`, `postOracle = 1`). -/
def ammLegData (side : UInt64) : ByteArray :=
  wWord ((1 : UInt64) ||| (side <<< 8) ||| ((1 : UInt64) <<< 24)) ++
    wWord 1 ++ wPub sampleMktKey ++ wWord 100000 ++ wWord Percolator.K_ZERO ++
    wWord 0 ++ wWord 5000 ++ wWord 10000 ++ wWord 10 ++ wWord 5000

/-- 976-byte open LP `PortfolioHeader` bound to `sampleAmmCtxKey` with 1 short leg (`rawBasis = 100000`,
`capital = 995000`, `totalLockedMm = totalMm = 5000`, `totalIm = 10000`, `legCount = 1`). -/
def ammLpPflData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++ wWord 5000 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 995000 ++ wWord 5000 ++ wWord 10000 ++ wPub sampleAmmCtxKey ++
    ammLegData 2 ++ wZeros 728

/-- 976-byte open taker `PortfolioHeader` owned by `sampleUser2Key` with 1 long leg (`rawBasis = 100000`,
`capital = 995000`, `totalLockedMm = totalMm = 5000`, `totalIm = 10000`, `legCount = 1`). -/
def ammTakerPflData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 2 ++ wWord 5000 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleUser2Key ++
    wWord 995000 ++ wWord 5000 ++ wWord 10000 ++ wZeros 32 ++
    ammLegData 1 ++ wZeros 728

/-- 464-byte active `Market` (`marketId = 1`, `markPrice = 1000000`, `lastOracleSlot = 10`,
`imBps = 1000`, `mmBps = 500`, `tradeFeeBps = 0`, `oiLong = oiShort = rawBasisLong = rawBasisShort = 100000`,
`adlLong = adlShort = ADL_ONE`, `kLong = kShort = K_ZERO`, `activeLegs = 2`, `minMm = 100`). -/
def ammMktData : ByteArray :=
  wWord MAGIC_MARKET.toUInt64 ++ wWord 1 ++
    wPub concreteTypedWorld.dexKey ++ wPub samplePayerKey ++
    wWord 1000000 ++ wWord 10 ++ wWord 0 ++ wWord 100 ++ wWord 60 ++ wWord 0 ++
    wWord 1000 ++ wWord 500 ++ wWord 50 ++ wWord 0 ++ wWord 500 ++ wWord 1000000000 ++
    wZeros 32 ++ wWord 100000 ++ wWord 100000 ++ wWord 100000 ++ wWord 100000 ++
    wWord ADL_ONE ++ wWord ADL_ONE ++ wWord Percolator.K_ZERO ++ wWord Percolator.K_ZERO ++
    wZeros 16 ++ wWord 2 ++ wWord 100 ++ wZeros 160

/-- 136-byte official Pyth Pull `PriceUpdateV2` (`FEED_PYTH_V2 = 1`, `verLevel = 1`,
`rawPrice = 1`, `rawConf = 0`, `rawExpo = 0` -> `1000000`, `pubTime = 1000`, `postSlot = 10`). -/
def ammFeedData : ByteArray :=
  wWord DISC_PYTH_V2 ++ wZeros 32 ++ wWord 1 ++ wZeros 24 ++
    wWord ((1 : UInt64) <<< 8) ++ wZeros 8 ++ wWord ((1000 : UInt64) <<< 40) ++
    wZeros 24 ++ wWord ((10 : UInt64) <<< 40) ++ wZeros 8

/-- 1856-byte live `OracleAmmMatcher` context pinned to `sampleLpPflKey`, `sampleFeedKey`, and
`sampleFeedOwnerKey` matching `PercolatorVault.handleSetVaultMatcher` (`allowedCount = 1`,
`allowedMarkets = [1]`, `feedType = FEED_PYTH_V2 = 1`, `baseSpreadBps = 10 > 0`,
`reduceSpreadBps = maxSkewBps = tradeFeeBps = 0`, `imBps = 1000`, `minMm = 100`). -/
def ammWitnessCtxData : ByteArray :=
  wWord MAGIC_MRET.toUInt64 ++ wZeros 72 ++
    wPub sampleLpPflKey ++ wPub concreteTypedWorld.dexKey ++
    wWord 10 ++ wWord 0 ++ wWord 0 ++ wWord ((1 : UInt64) <<< 8) ++
    wWord 1 ++ wZeros 56 ++ wWord 0 ++ wWord 10000 ++ wWord 10000 ++ wZeros 8 ++
    wPub concreteTypedWorld.progId ++ wZeros 80 ++
    wWord ((1 : UInt64) ||| ((1000 : UInt64) <<< 48)) ++
    wWord 1000000 ++ wWord 1000000 ++ wWord 60 ++ wWord 100 ++
    wPub sampleFeedKey ++ wPub sampleFeedOwnerKey ++
    wZeros 72 ++ wWord 100 ++ wZeros 1288

def ammLpPflAcct : ChainAcct := wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 ammLpPflData
def ammTakerPflAcct : ChainAcct := wAcct sampleTakerPflKey concreteTypedWorld.progId 1000000 ammTakerPflData
def ammMatcherProgAcct : ChainAcct := ⟨sampleMatcherProgId, systemProgId, 1000000, .empty, true⟩
def ammCtxWitnessAcct : ChainAcct := wAcct sampleAmmCtxKey sampleMatcherProgId 1000000 ammWitnessCtxData
def ammMktAcct : ChainAcct := wAcct sampleMktKey concreteTypedWorld.progId 1000000 ammMktData
def ammFeedAcct : ChainAcct := wAcct sampleFeedKey sampleFeedOwnerKey 1000000 ammFeedData

def ammAccts : List ChainAcct :=
  [ammLpPflAcct, sampleVaultAcct, sampleOtherRecAcct, sampleDexAcct, ammTakerPflAcct,
    sampleUser2Acct, ammMatcherProgAcct, ammCtxWitnessAcct, ammMktAcct, ammFeedAcct]

def sampleDbAmm : AccountDb where
  slot := 10
  unixTimestamp := 1000
  accts := fun k => ammAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

private theorem ammAccts_stride_all :
    ammAccts.all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDbAmm_stride_bound (k : Pubkey) :
    (sampleDbAmm.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbAmm
  dsimp only
  cases h : ammAccts.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp ammAccts_stride_all a (List.mem_of_find?_eq_some h))

def ammMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleTakerPflKey, true⟩, ⟨sampleUser2Key, false⟩,
   ⟨sampleLpPflKey, true⟩, ⟨sampleMatcherProgId, false⟩, ⟨sampleAmmCtxKey, true⟩,
   ⟨sampleMktKey, true⟩, ⟨sampleFeedKey, false⟩]
def ammSigners : List Pubkey := [sampleUser2Key]
/-- Core Op 23 (`k = 1`, `mode = 1` reduce-only, `takerIsLong = 1`, `maxQty = 100000`,
`limitPrice = 990000`, closing taker's long leg against LP's short leg at `execPrice = 1000000`). -/
def ammIx : ByteArray :=
  ByteArray.mk #[23, 1, 1, 1] ++ wWord 100000 ++ wWord 990000

theorem amm_bounds : AgaveTxBounds sampleDbAmm ammMetas ammSigners ammIx :=
  ⟨by decide, fun m _ => sampleDbAmm_stride_bound m.key, by decide +kernel⟩

theorem amm_nonDup_all :
    (txAccSpecs sampleDbAmm ammMetas ammSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

theorem amm_pfl_lk : sampleDbAmm.accts sampleLpPflKey = some ammLpPflAcct := by
  change ammAccts.find? (fun a => a.key == sampleLpPflKey) = some ammLpPflAcct
  unfold ammAccts
  apply List.find?_cons_of_pos
  decide +kernel

theorem amm_vault_lk : sampleDbAmm.accts sampleVaultKey = some sampleVaultAcct := by
  change ammAccts.find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
  unfold ammAccts
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem amm_otherRec_lk : sampleDbAmm.accts sampleOtherRecKey = some sampleOtherRecAcct := by
  change ammAccts.find? (fun a => a.key == sampleOtherRecKey) = some sampleOtherRecAcct
  unfold ammAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

/-- Initial serialized Agave `SvmState` for the Core Op 23 + `oracleAmmCpiHandler` witness,
pinned to `sampleVaultLpConfig.allowedMatcherProg` and `(sampleDbAmm.slot, sampleDbAmm.unixTimestamp)`. -/
def ammS0 : SvmState :=
  serializeTxWithCpi sampleDbAmm ammMetas ammSigners ammIx
    sampleVaultLpConfig.w.progId
    (oracleAmmCpiHandler sampleVaultLpConfig.allowedMatcherProg
      sampleDbAmm.slot sampleDbAmm.unixTimestamp)

/-- O(1) evaluator for `marshalCpiCalleeMem` given pre-resolved `pairs`, `specsLen`, `totalAccs`. -/
def fastCalleeMem (calleeProgId : Pubkey) (mem : Ptr → UInt8) (dataPtr dataLen : UInt64)
    (pairs : List (CpiAccountInfo × SerializedAccSpec)) (specsLen totalAccs ixLen : Nat) :
    Ptr → UInt8 :=
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then u64Byte (UInt64.ofNat specsLen) r
      else if r < 8 + totalAccs then readCpiAccsMem mem (r - 8) pairs
      else if r < 8 + totalAccs + 8 then u64Byte dataLen (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ixLen then mem (dataPtr + UInt64.ofNat (r - (8 + totalAccs + 8)))
      else if r < 8 + totalAccs + 8 + ixLen + 32 then
        pubkeyByte calleeProgId (r - (8 + totalAccs + 8 + ixLen))
      else 0

theorem marshalCpiCalleeMem_eq_fast (calleeProgId : Pubkey) (mem : Ptr → UInt8)
    (inv : CpiInvocation) (resolved : List CpiAccountInfo) (specs : List SerializedAccSpec)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hSpecs : cpiCalleeAccSpecs mem inv = specs) :
    marshalCpiCalleeMem calleeProgId mem inv =
      fastCalleeMem calleeProgId mem inv.dataPtr inv.dataLen
        (resolved.zip specs) specs.length (totalAccsBytes specs) inv.dataLen.toNat := by
  unfold marshalCpiCalleeMem fastCalleeMem
  rw [hRes, hSpecs]
  rfl

/-- O(1) evaluator for `commitOneCpiAccount` when `cpiMetaAllowsWrite = true` and `newLam` is known. -/
def fastCommitOneAccount (newLam : UInt64) (csMem : Ptr → UInt8) (slotPtr : Ptr)
    (info : CpiAccountInfo) (curMem : Ptr → UInt8) : Ptr → UInt8 :=
  let mOwner := memPatchRange curMem csMem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32
  let mLen1 := memPatchRange mOwner csMem (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8
  let mLen2 := memPatchRange mLen1 csMem (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8
  let mData := memPatchRange mLen2 csMem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
  if decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
    memWriteU64 mData info.lamportsPtr newLam
  else mData

theorem commitOneCpiAccount_eq_fast (origMem : Ptr → UInt8) (inv : CpiInvocation) (cs' : SvmState)
    (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : Ptr → UInt8) (newLam : UInt64)
    (hW : cpiMetaAllowsWrite origMem inv info = true)
    (hLam : cs'.readU64 (slotPtr + ABI.accLamportsOffset) = newLam) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem =
      fastCommitOneAccount newLam cs'.mem slotPtr info curMem := by
  unfold commitOneCpiAccount fastCommitOneAccount
  rw [hW, hLam]
  rfl

theorem commitOneCpiAccount_noop (origMem : Ptr → UInt8) (inv : CpiInvocation) (cs' : SvmState)
    (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : Ptr → UInt8)
    (hW : cpiMetaAllowsWrite origMem inv info = false) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem = curMem := by
  unfold commitOneCpiAccount
  rw [hW]
  rfl

def ammInfo0 : CpiAccountInfo :=
  ⟨12884901144, 17179922968, 17179923032, 1856, 17179923048, 17179923000, false, true⟩
def ammInfo1 : CpiAccountInfo :=
  ⟨12884901200, 17179945960, 17179946024, 136, 17179946040, 17179945992, false, false⟩
def ammInfo2 : CpiAccountInfo :=
  ⟨12884901256, 17179901320, 17179901384, 976, 17179901400, 17179901352, false, true⟩
def ammResolved : List CpiAccountInfo := [ammInfo0, ammInfo1, ammInfo2]

def ammSpecs : List SerializedAccSpec :=
  [⟨false, 255, 0, 1, 0, sampleAmmCtxKey, sampleMatcherProgId, 1000000, 1856⟩,
   ⟨false, 255, 0, 0, 0, sampleFeedKey, sampleFeedOwnerKey, 1000000, 136⟩,
   ⟨false, 255, 0, 0, 0, sampleLpPflKey, concreteTypedWorld.progId, 1000000, 976⟩]

def ammWin0 : CpiWriteWindow :=
  ⟨17179923032, true, 17179923000, 12884901144, 17179923048, 1856, true⟩

def cpiInfoEq (a b : CpiAccountInfo) : Bool :=
  a.infoPtr == b.infoPtr && a.keyPtr == b.keyPtr && a.lamportsPtr == b.lamportsPtr &&
  a.dataLen == b.dataLen && a.dataPtr == b.dataPtr && a.ownerPtr == b.ownerPtr &&
  a.isSigner == b.isSigner && a.isWritable == b.isWritable

theorem cpiInfoEq_eq {a b : CpiAccountInfo} (h : cpiInfoEq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  unfold cpiInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def cpiInfoListEq : List CpiAccountInfo → List CpiAccountInfo → Bool
  | [], [] => true
  | x :: xs, y :: ys => cpiInfoEq x y && cpiInfoListEq xs ys
  | _, _ => false

theorem cpiInfoListEq_eq : ∀ {xs ys : List CpiAccountInfo}, cpiInfoListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold cpiInfoListEq at h
    rw [Bool.and_eq_true] at h
    rw [cpiInfoEq_eq h.1, cpiInfoListEq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def cpiWinEq (a b : CpiWriteWindow) : Bool :=
  a.lamportsPtr == b.lamportsPtr && a.lamportsAllowed == b.lamportsAllowed &&
  a.ownerPtr == b.ownerPtr && a.infoPtr == b.infoPtr &&
  a.dataPtr == b.dataPtr && a.maxLen == b.maxLen && a.isOwned == b.isOwned

theorem cpiWinEq_eq {a b : CpiWriteWindow} (h : cpiWinEq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
  unfold cpiWinEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

#print axioms amm_bounds
#print axioms amm_nonDup_all
#print axioms marshalCpiCalleeMem_eq_fast
#print axioms commitOneCpiAccount_eq_fast
#print axioms commitOneCpiAccount_noop
#print axioms cpiInfoListEq_eq
#print axioms cpiWinEq_eq

end Percolator.Verify.TypedVaultLpOracleAmmFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmFixture."
