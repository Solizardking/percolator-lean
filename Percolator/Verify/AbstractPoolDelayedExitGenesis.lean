import Percolator.Verify.AbstractBufDelayedEndToEnd
import Percolator.Verify.TypedGenesisViewBacking
import LeanSVM.Verify.Hygiene

/-!
# Genesis-Backed Insurance & Buffer Delayed Exits Across Other-Users Traces (Issues #148, #167)

Unified zero-`InsCrossTxSync` genesis leaves discharging `CorePoolBacking` from clean `InitDex`
genesis + `VaultScopedTrace` and `DelayedReady` + exact SPL payout bounds from `#134`'s
`CompiledInsBufQueueTrace`:
- `ins_delayed_exit_from_genesis_other_users`: `poolKind = 0` (Insurance, Issue #148)
- `buf_delayed_exit_from_genesis_other_users`: `poolKind = 1` (Buffer, Issue #167)
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractPoolDelayedExitGenesis

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.AbstractCorePoolHistory Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractInsRequestCloseExists
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.TypedGenesisNonFlatBacking Percolator.Verify.TypedGenesisViewBacking
open Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.AbstractInsDelayedEndToEnd
open Percolator.Verify.AbstractBufDelayedEndToEnd

/-- Shared request, trace, and withdrawal setup hypotheses for genesis-backed delayed exit. -/
abbrev PoolGenesisHyps (kind : UInt8) (w : TypedWorld) {t : Tracking w} (cPre : Chain)
    (metasR metasW : List TxAccMeta) (sgR sgW : List Pubkey) (ixR ixW : ByteArray) (hCpiR : VerifyCpiHandler)
    (poolKey rInsKey rBufKey recKey ownerKey : Pubkey) (a b : Snapshot t) (log : List (Snapshot t × Snapshot t))
    (nR nW : UInt64) (poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView)
    (ixSliceR ixSliceW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (d vlt : ChainAcct) (cash : UInt64) : Prop :=
  let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
  let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
  let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
  let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
  AgaveTxBounds cPre metasR sgR ixR ∧ ReqHyps sR kind ACC_MEM_LO poolR recR ownerR mktR ixSliceR progIdR ∧
  reqLive sR poolR mktR = true ∧ peekPoolKind ACC_MEM_LO sR = .ok kind sR ∧
  Input.parseIxOnly ACC_MEM_LO sR = .ok (nR, poolR, ixSliceR, progIdR) sR ∧
  decide (ixSliceR.len ≥ 1) = true ∧ sR.readU8 (ixSliceR.ptr + 0) = 4 ∧
  (metasR[0]?).map TxAccMeta.key = some poolKey ∧ (metasR[1]?).map TxAccMeta.key = some recKey ∧
  (metasR[2]?).map TxAccMeta.key = some ownerKey ∧ (metasR[3]?).map TxAccMeta.key = some t.key ∧
  (∀ s1, InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 → a.chain = commitTx cPre metasR sgR s1) ∧
  CompiledInsBufQueueTrace t rInsKey rBufKey a log b ∧ a.nav.Good ∧ AgaveTxBounds b.chain metasW sgW ixW ∧
  ∃ hLenW10 : 10 ≤ metasW.length,
    (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = poolKey ∧
    (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = recKey ∧
    ((txAccSpecs b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false ∧
    ((txAccSpecs b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false ∧
    (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat ∧
    (sW.readU64 (ixSliceW.ptr + 1)).toNat ≤ (sR.readU64 (ixSliceR.ptr + 1)).toNat ∧
    sW.readU8 (ixSliceW.ptr + 0) = 2 ∧
    AcctViewSync b.chain sW dexW w.dexKey d ∧ AcctViewSync b.chain sW mktW t.key b.nav.market ∧
    AcctViewSync b.chain sW vaultW w.vaultKey vlt ∧ (mktOf b.nav.market).dex = w.dexKey ∧
    WdGuards sW poolW recW ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW ∧
    sW.readU64 (mktW.dataPtr + poolCashOff kind) = cash ∧
    (DelayedReady sW poolW recW ixSliceW →
      (∀ payout : UInt64, payout.toNat = wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr cash →
        CorePoolBacking kind sW dexW mktW vaultW payout) →
      EndToEndPoolHyps kind sW ACC_MEM_LO nW poolW recW ownerW dexW mktW destW mintW vaultW tokW percW
        progIdW ixSliceW cash) ∧
    sW.readU8 (AccountView.dataPtr poolW + InsPoolOff.poolKind) = kind

/-- Shared SPL & market cash postcondition tail (right-associated into `PoolGenesisPost`). -/
abbrev PoolGenesisSplTail (sW sPost : SvmState) (mktW destW vaultW : AccountView)
    (cashOff : UInt64) (pay : Nat) : Prop :=
  0 < pay → ∃ payout : UInt64, payout.toNat = pay ∧
    splBalance sPost destW = splBalance sW destW + payout ∧ splBalance sPost vaultW = splBalance sW vaultW - payout ∧
    sPost.readU64 (mktW.dataPtr + cashOff) = sW.readU64 (mktW.dataPtr + cashOff) - payout

/-- Shared pre-request, receipt protection, share-burn, and SPL/market postcondition across kinds. -/
abbrev PoolGenesisPost {w : TypedWorld} (t : Tracking w) (cPre : Chain) (metasR metasW : List TxAccMeta)
    (sgR sgW : List Pubkey) (ixR ixW : ByteArray) (hCpiR : VerifyCpiHandler)
    (poolKey recKey ownerKey : Pubkey) (a b : Snapshot t) (poolR recR mktW destW vaultW : AccountView)
    (ixSliceR ixSliceW : LeanSVM.ByteSlice) (cashOff cashAmt : UInt64) (xCap : Nat)
    (tail : Nat → Prop → Prop) : Prop :=
  let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
  let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
  let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
  let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
  let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
  let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr cashAmt
  ∃ s1 sPost,
    InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧ a.chain = commitTx cPre metasR sgR s1 ∧
    b.chain.accts recKey = a.chain.accts recKey ∧
    ProtectedInsReceipt b.chain t.moduleId poolKey recKey ownerKey
      (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
      (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
      xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
    InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
    sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
      sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
    sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
      sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
    tail pay (PoolGenesisSplTail sW sPost mktW destW vaultW cashOff pay)

section GenesisPoolExits
variable (w : TypedWorld) {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
  (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
  (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
  {t : Tracking w} {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey}
  {ixR ixW : ByteArray} {hCpiR : VerifyCpiHandler} {rInsKey rBufKey ownerKey : Pubkey}
  {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)} {genTrace : w.AgaveTrace c1 b.chain}
  (scope : VaultScopedTrace w genTrace) {nR nW : UInt64}
  {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
  {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {d vlt : ChainAcct}
include genesis step scope

/-- **Headline 1B (`ins_delayed_exit_from_genesis_other_users`, ZERO `InsCrossTxSync`):**
    Discharges both `CorePoolBacking 0` from clean `InitDex` genesis and `DelayedReady` + exact
    SPL `payout ≥ exitCap` across arbitrary other-users `CompiledInsBufQueueTrace`. -/
theorem ins_delayed_exit_from_genesis_other_users
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED) (actB : acctMktStatus b.nav.market ≠ STATUS_RESOLVED)
    (hyps : PoolGenesisHyps 0 w cPre metasR metasW sgR sgW ixR ixW hCpiR t.insPool rInsKey rBufKey
      rInsKey ownerKey a b log nR nW poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW
      ixSliceR ixSliceW progIdR progIdW d vlt (acctMktInsurance b.nav.market)) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let i0 := (acctMktInsurance a.nav.market).toNat
    let f0 := (acctMktInsFronted a.nav.market).toNat
    let s0Sh := a.nav.insuranceShares
    let i1 := (acctMktInsurance b.nav.market).toNat
    let f1 := (acctMktInsFronted b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let xCap := req * (i0 + f0) / s0Sh
    PoolGenesisPost t cPre metasR metasW sgR sgW ixR ixW hCpiR t.insPool rInsKey ownerKey a b
      poolR recR mktW destW vaultW ixSliceR ixSliceW MktOff.insurance (acctMktInsurance b.nav.market) xCap
      (fun pay splTail =>
        proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
          pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
        (f1 = 0 → burn * xCap / req ≤ pay ∧
          (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = burn * xCap / req) ∧
          (burn = req → xCap ≤ pay ∧
            (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap))) ∧
        (NonIncreasingFronting log → proratedClaimPayout burn i0 s0Sh xCap req ≤ pay) ∧
        (t.cap ≤ 10000 → f1 * 10000 ≤ (i1 + f1) * t.cap →
          proratedClaimPayout burn ((10000 - t.cap) * (i0 + f0)) (10000 * s0Sh) xCap req ≤ pay) ∧ splTail) := by
  rcases hyps with ⟨boundsR, Hreq, hLiveReq, hpeekR, hIxR, hLenR, hopR, hPoolAt0R, hRecAt1R,
    hOwnAt2R, hMktAt3R, hCommitA, trace, goodA, boundsW, hLenW10, hPoolAt0W, hRecAt1W, hNd0W,
    hNd1W, hMatured, hBurnLeReq, hopW, sDex, sMkt, sVlt, hMktDex, g, mktCash, Hw, kindByteW⟩
  exact ins_delayed_exit_end_to_end boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R hRecAt1R
    hOwnAt2R hMktAt3R hCommitA trace goodA actA actB boundsW hLenW10 hPoolAt0W hRecAt1W
    hNd0W hNd1W hMatured hBurnLeReq hopW
    (fun hDel => Hw hDel fun _ hPay =>
      corePoolBacking_from_genesis w genesis step scope sDex sMkt sVlt ⟨b.bound.live, hMktDex⟩ g mktCash hPay)
    kindByteW

/-- **Headline (`buf_delayed_exit_from_genesis_other_users`, ZERO `InsCrossTxSync`):**
    Discharges both `CorePoolBacking 1` from clean `InitDex` genesis and `DelayedReady` + exact
    SPL `payout ≥ floor(burn * exitCap / req)` across arbitrary other-users
    `CompiledInsBufQueueTrace` when `b.nav.buffer.cumCharged = a.nav.buffer.cumCharged`. -/
theorem buf_delayed_exit_from_genesis_other_users
    (hyps : PoolGenesisHyps 1 w cPre metasR metasW sgR sgW ixR ixW hCpiR t.bufPool rInsKey rBufKey
      rBufKey ownerKey a b log nR nW poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW
      ixSliceR ixSliceW progIdR progIdW d vlt (acctMktBuffer b.nav.market)) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let b0 := a.nav.buffer.cash
    let s0Sh := a.nav.buffer.totalShares
    let b1 := b.nav.buffer.cash
    let s1Sh := b.nav.buffer.totalShares
    let xCap := req * b0 / s0Sh
    PoolGenesisPost t cPre metasR metasW sgR sgW ixR ixW hCpiR t.bufPool rBufKey ownerKey a b
      poolR recR mktW destW vaultW ixSliceR ixSliceW MktOff.buffer (acctMktBuffer b.nav.market) xCap
      (fun pay splTail =>
        proratedClaimPayout burn b1 s1Sh xCap req ≤ pay ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
          pay = proratedClaimPayout burn b1 s1Sh xCap req) ∧
        (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged → burn * xCap / req ≤ pay ∧
          (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = burn * xCap / req) ∧
          (burn = req → xCap ≤ pay ∧
            (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap))) ∧ splTail) := by
  rcases hyps with ⟨boundsR, Hreq, hLiveReq, hpeekR, hIxR, hLenR, hopR, hPoolAt0R, hRecAt1R,
    hOwnAt2R, hMktAt3R, hCommitA, trace, goodA, boundsW, hLenW10, hPoolAt0W, hRecAt1W, hNd0W,
    hNd1W, hMatured, hBurnLeReq, hopW, sDex, sMkt, sVlt, hMktDex, g, mktCash, Hw, kindByteW⟩
  exact buf_delayed_exit_end_to_end boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R hRecAt1R
    hOwnAt2R hMktAt3R hCommitA trace goodA boundsW hLenW10 hPoolAt0W hRecAt1W
    hNd0W hNd1W hMatured hBurnLeReq hopW
    (fun hDel => Hw hDel fun _ hPay =>
      corePoolBacking_from_genesis w genesis step scope sDex sMkt sVlt ⟨b.bound.live, hMktDex⟩ g mktCash hPay)
    kindByteW

end GenesisPoolExits

#print axioms ins_delayed_exit_from_genesis_other_users
#print axioms buf_delayed_exit_from_genesis_other_users

end Percolator.Verify.AbstractPoolDelayedExitGenesis

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPoolDelayedExitGenesis."
