import Percolator.Verify.TypedInsResolvedExitEndToEnd
import Percolator.Verify.TypedGenesisViewBacking
import LeanSVM.Verify.Hygiene

/-!
# Post-Resolve Insurance Delayed Exit Across Other-Users Trace (Issue #174)

Proves end-to-end delayed withdrawal when an LP requests withdrawal on a market that is ALREADY
`STATUS_RESOLVED`:
1. Compiled `InsuranceModule.dispatch` Op 4 (`RequestWithdraw`) on an already-`STATUS_RESOLVED`
   market,
2. Arbitrary `CompiledInsBufQueueTrace` over the delay with other LPs withdrawing in between
   (NO `InsCrossTxSync`, NO `ResolveMarket`, NO `DebtChainTrace`),
3. Compiled `InsuranceModule.dispatch` Op 2 (`Withdraw`) -> Core Op 9 -> SPL `TransferChecked` via
   `calleeLinkedProgramCpiHandler` / `commitTx`,
4. Proves SPL token account credit `≥ burn * exitCap / req` (exact `proratedClaimPayout` floor,
   with zero post-request debt loss since `STATUS_RESOLVED` and `insFronted = 0` hold throughout),
5. Genesis-backed counterpart `ins_post_resolve_delayed_exit_from_genesis`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractInsPostResolveExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.AbstractCorePoolNav Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
  Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractInsRequestCloseExists
  Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
  Percolator.Verify.AbstractGenesisReachable Percolator.Verify.TypedGenesisNonFlatBacking
  Percolator.Verify.TypedGenesisViewBacking Percolator.Verify.AbstractInsDelayedMath
  Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.TypedInsResolvedExitMath
  Percolator.Verify.TypedInsResolvedExitBridge Percolator.Verify.TypedInsResolvedExitCommitReadback

local notation "rTx" => serializeTxWithCpi
local notation "wTx" => serializeLinkedInsTx
local notation "wAcc" => accPtr ACC_MEM_LO
local notation "wSp" => txAccSpecs
local notation "insM" => acctMktInsurance
local notation "frM" => acctMktInsFronted

/-- Shared postcondition for `ins_post_resolve_delayed_exit_end_to_end` and
    `ins_post_resolve_delayed_exit_from_genesis`. -/
abbrev PostResolveExitPost {w : TypedWorld} (t : Tracking w) (cPre : Chain)
    (metasR metasW : List TxAccMeta) (sgR sgW : List Pubkey) (ixR ixW : ByteArray)
    (hCpiR : VerifyCpiHandler) (rInsKey ownerKey : Pubkey) (a b : Snapshot t)
    (poolR recR mktW destW vaultW : AccountView) (ixSliceR ixSliceW : LeanSVM.ByteSlice)
    (hLenW10 : 10 ≤ metasW.length) : Prop :=
  let sR := rTx cPre metasR sgR ixR t.moduleId hCpiR
  let sW := wTx b.chain metasW sgW ixW t.moduleId w.progId
  let poolW : AccountView := wAcc (wSp b.chain metasW sgW) 0
  let recW : AccountView := wAcc (wSp b.chain metasW sgW) 1
  let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
  let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
  let i0 := (insM a.nav.market).toNat
  let s0Sh := a.nav.insuranceShares
  let i1 := (insM b.nav.market).toNat
  let s1Sh := b.nav.insuranceShares
  let xCap := req * i0 / s0Sh
  let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (insM b.nav.market)
  ∃ s1 sPost,
    InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧ a.chain = commitTx cPre metasR sgR s1 ∧
    b.chain.accts rInsKey = a.chain.accts rInsKey ∧
    ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey ownerKey
      (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
      (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
      xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
    acctMktStatus b.nav.market = STATUS_RESOLVED ∧ frM a.nav.market = 0 ∧ frM b.nav.market = 0 ∧
    InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
    sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
      sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
    sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
      sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
    proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
    (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
      pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
    burn * xCap / req ≤ pay ∧
    (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = burn * xCap / req) ∧
    (burn = req → xCap ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap)) ∧
    (0 < pay → ∃ payout : UInt64,
      payout.toNat = pay ∧ burn * xCap / req ≤ payout.toNat ∧
      splBalance sPost destW = splBalance sW destW + payout ∧
      splBalance sPost vaultW = splBalance sW vaultW - payout ∧
      sPost.readU64 (mktW.dataPtr + MktOff.insurance) = sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout ∧
      (∃ destAcct, (commitTx b.chain metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = splBalance sW destW + payout)) ∧
      (∃ vaultAcct, (commitTx b.chain metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = splBalance sW vaultW - payout)))

/-- **Headline 1 (`ins_post_resolve_delayed_exit_end_to_end`, ZERO `InsCrossTxSync`):**
    Compiled `InsuranceModule.dispatch` Op 4 (`RequestWithdraw`) on an ALREADY `STATUS_RESOLVED`
    market -> arbitrary `CompiledInsBufQueueTrace` across the delay with other LPs withdrawing ->
    compiled `InsuranceModule.dispatch` Op 2 (`Withdraw`) -> Core Op 9 -> SPL `TransferChecked`
    via `calleeLinkedProgramCpiHandler` / `commitTx`, proving SPL token account credit
    `≥ burn * exitCap / req` with zero post-request debt loss. -/
theorem ins_post_resolve_delayed_exit_end_to_end {w : TypedWorld} {t : Tracking w}
    {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey} {ixR ixW : ByteArray}
    {hCpiR : VerifyCpiHandler} {rInsKey rBufKey ownerKey : Pubkey} {a b : Snapshot t}
    {log : List (Snapshot t × Snapshot t)} {nR nW : UInt64}
    {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (rTx cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (rTx cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok 0
      (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok (nR, poolR, ixSliceR, progIdR)
      (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey) (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (goodA : a.nav.Good) (resA : acctMktStatus a.nav.market = STATUS_RESOLVED)
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.insPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rInsKey)
    (hNd0W : ((wSp b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((wSp b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (cPre.slot + (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((wTx b.chain metasW sgW ixW t.moduleId w.progId).readU64 (ixSliceW.ptr + 1)).toNat ≤
      ((rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8 (ixSliceW.ptr + 0) = 2)
    (Hw : DelayedReady (wTx b.chain metasW sgW ixW t.moduleId w.progId)
      (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1) ixSliceW →
      EndToEndPoolHyps 0 (wTx b.chain metasW sgW ixW t.moduleId w.progId) ACC_MEM_LO nW
        (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1) ownerW dexW mktW
        destW mintW vaultW tokW percW progIdW ixSliceW (insM b.nav.market))
    (kindByteW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (wAcc (wSp b.chain metasW sgW) 0) + InsPoolOff.poolKind) = 0) :
    PostResolveExitPost t cPre metasR metasW sgR sgW ixR ixW hCpiR rInsKey ownerKey a b
      poolR recR mktW destW vaultW ixSliceR ixSliceW hLenW10 := by
  unfold PostResolveExitPost
  intro sR sW poolW recW req burn i0 s0Sh i1 s1Sh xCap pay
  have hFrA0 : frM a.nav.market = 0 := goodA.1 resA
  have hFrA0Nat : (frM a.nav.market).toNat = 0 := congrArg UInt64.toNat hFrA0
  obtain ⟨s1, hReqK, hPostR⟩ := handleRequestWithdrawK_exists Hreq
  have hDispR : InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 := by
    unfold InsuranceModule.dispatch
    rw [bind_run hIxR]
    refine bind_step (AbstractInsWithdrawExists.guard hLenR)
      (bind_step ((loadU8_ok_iff ixSliceR.ptr 0 4 sR sR).mpr ⟨hopR.symm, rfl⟩) ?_)
    unfold handleRequestWithdraw
    exact bind_step hpeekR hReqK
  have hACh : a.chain = commitTx cPre metasR sgR s1 := hCommitA s1 hDispR
  obtain ⟨hProtA, hFrA⟩ := commit_request_protected_receipt boundsR Hreq hReqK hPostR hPoolAt0R hRecAt1R hOwnAt2R
  rw [← hACh] at hProtA hFrA
  have ⟨ra, hRaGet, _, hRaSz, _⟩ := hProtA
  obtain ⟨hS0Eq, hI0Eq, hF0Eq⟩ := preReq_ins_mkt_reads boundsR Hreq hFrA hPoolAt0R hMktAt3R ⟨ra, hRaGet, hRaSz⟩
  have hCapEq : (reqCap sR 0 poolR mktR ixSliceR).toNat = xCap := by
    have hNavEq : (reqNav sR 0 poolR mktR).toNat = i0 := by
      unfold reqNav
      rw [hLiveReq]
      simp only [↓reduceIte, beq_self_eq_true]
      rw [u64_add_toNat_noWrap (Hreq.fitNav hLiveReq rfl), hI0Eq, hF0Eq, hFrA0Nat, Nat.add_zero]
    unfold reqCap
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt Hreq.fitCap, hNavEq, hS0Eq]
  rw [hCapEq] at hProtA
  obtain ⟨goodB, hRecEq, _, _, insTr, _, _⟩ := compiled_ins_buf_queue_summary trace goodA
  have hProtB := protectedInsReceipt_of_acct_eq hProtA hRecEq
  have hReqPos : 0 < req := UInt64.lt_iff_toNat_lt.mp (by simpa using Hreq.reqPos : (0 : UInt64) < _)
  obtain ⟨hPendW, _, hCapW, hReadyW⟩ := withdraw_receipt_reads_and_ready (coreId := w.progId)
    (poolW := poolW) (ixSlice := ixSliceW) boundsW hProtB (by omega) hRecAt1W hNd1W
    hReqPos (UInt64.toNat_lt _) (UInt64.toNat_lt _) (hCapEq ▸ UInt64.toNat_lt _) hMatured hBurnLeReq
  obtain ⟨sPost, hDispW, _, hTotW, hShW, hPayW⟩ := ins_withdraw_dispatch_end_to_end (Hw hReadyW) kindByteW hopW
  have hPoolTotW : (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat = s1Sh := by
    obtain ⟨pB, hpB, _, hpSz, _, _, _, _, hpSh⟩ := b.bound.insurancePool
    rw [serializeLinkedInsTx_readU64]
    exact (congrArg UInt64.toNat (ChainLiveness.serializeTx_slot_readU64_at b.chain metasW sgW ixW t.moduleId
      boundsW (by omega) hNd0W (hPoolAt0W.symm ▸ hpB) InsPoolOff.totalShares
      (Nat.le_trans (by decide) hpSz))).trans hpSh
  have hPendPosW : 0 < (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hReqPos
  have hBurnLeW : (sW.readU64 (ixSliceW.ptr + 1)).toNat ≤
      (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hBurnLeReq
  obtain ⟨hProLe, hProEq⟩ := wdPayNat_prorated_bounds (s := sW) (ix := ixSliceW)
    (pData := poolW.dataPtr) (rData := recW.dataPtr) (ins := insM b.nav.market) hPendPosW hBurnLeW
  rw [hPoolTotW, hCapW, hPendW] at hProLe hProEq
  have insT : InsPoolTrace t.cap (i0, 0, s0Sh, true) b.nav.insurance := by
    simpa only [PoolNavState.insurance, hFrA0Nat, decide_eq_true resA] using insTr
  obtain ⟨hFrBNat, hStBDec, hS1Pos, hPostRatio⟩ := insPoolTrace_resolved_cash_ratio goodA.2.2.1 insT
  have hS1PosW : 0 < (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat := by
    rw [hPoolTotW]
    exact hS1Pos
  have hRatW : i0 * (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat ≤ i1 * s0Sh := by
    rw [hPoolTotW]
    exact hPostRatio
  obtain ⟨hCapGe, hCapEqDelay, hFull⟩ := wdPayNat_ge_cap_of_ratio (s := sW) (ix := ixSliceW)
    (pData := poolW.dataPtr) (rData := recW.dataPtr) (ins := insM b.nav.market)
    (nav0 := i0) (S0 := s0Sh) hPendPosW hBurnLeW goodA.2.2.1 hS1PosW hRatW (by rw [hCapW, hPendW])
  rw [hCapW, hPendW] at hCapGe hCapEqDelay hFull
  refine ⟨s1, sPost, hDispR, hACh, hRecEq, hProtB, of_decide_eq_true hStBDec, hFrA0,
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hFrBNat), hDispW, hTotW, hShW,
    hProLe, hProEq, hCapGe, hCapEqDelay, hFull, fun hPos => ?_⟩
  obtain ⟨payout, hPOut, hSplD, hSplV, hMktI, hCmtD, hCmtV⟩ :=
    commitTx_withdraw_spl_pay_lift boundsW hLenW10 (Hw hReadyW) hPayW hPos
  exact ⟨payout, hPOut, hPOut.symm ▸ hCapGe, hSplD, hSplV, hMktI, hCmtD, hCmtV⟩

/-- **Headline 2 (`ins_post_resolve_delayed_exit_from_genesis`, ZERO `InsCrossTxSync`):**
    Genesis-backed counterpart of `ins_resolved_delayed_exit_from_genesis` when the request is
    already made on a `STATUS_RESOLVED` market: discharges `CorePoolBacking 0` from clean `InitDex`
    genesis + `VaultScopedTrace`, and proves SPL credit `≥ burn * exitCap / req`. -/
theorem ins_post_resolve_delayed_exit_from_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey} {t : Tracking w}
    {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey} {ixR ixW : ByteArray}
    {hCpiR : VerifyCpiHandler} {rInsKey rBufKey ownerKey : Pubkey} {a b : Snapshot t}
    {log : List (Snapshot t × Snapshot t)} {genTrace : w.AgaveTrace c1 b.chain}
    (scope : VaultScopedTrace w genTrace) {nR nW : UInt64}
    {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {d vlt : ChainAcct}
    (genesis : CleanGenesis w c0 mintKey payer) (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (rTx cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (rTx cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok 0
      (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok (nR, poolR, ixSliceR, progIdR)
      (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey) (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (goodA : a.nav.Good) (resA : acctMktStatus a.nav.market = STATUS_RESOLVED)
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.insPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rInsKey)
    (hNd0W : ((wSp b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((wSp b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (cPre.slot + (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((wTx b.chain metasW sgW ixW t.moduleId w.progId).readU64 (ixSliceW.ptr + 1)).toNat ≤
      ((rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8 (ixSliceW.ptr + 0) = 2)
    (sDex : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) dexW w.dexKey d)
    (sMkt : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) mktW t.key b.nav.market)
    (sVlt : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) vaultW w.vaultKey vlt)
    (hMktDex : (mktOf b.nav.market).dex = w.dexKey)
    (g : WdGuards (wTx b.chain metasW sgW ixW t.moduleId w.progId)
      (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1)
      ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW)
    (mktCash : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (mktW.dataPtr + MktOff.insurance) = insM b.nav.market)
    (Hw : DelayedReady (wTx b.chain metasW sgW ixW t.moduleId w.progId)
      (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1) ixSliceW →
      (∀ payout : UInt64, payout.toNat = wdPayNat (wTx b.chain metasW sgW ixW t.moduleId w.progId) ixSliceW
          (AccountView.dataPtr (wAcc (wSp b.chain metasW sgW) 0))
          (AccountView.dataPtr (wAcc (wSp b.chain metasW sgW) 1)) (insM b.nav.market) →
        CorePoolBacking 0 (wTx b.chain metasW sgW ixW t.moduleId w.progId) dexW mktW vaultW payout) →
      EndToEndPoolHyps 0 (wTx b.chain metasW sgW ixW t.moduleId w.progId) ACC_MEM_LO nW
        (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1)
        ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW (insM b.nav.market))
    (kindByteW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (wAcc (wSp b.chain metasW sgW) 0) + InsPoolOff.poolKind) = 0) :
    PostResolveExitPost t cPre metasR metasW sgR sgW ixR ixW hCpiR rInsKey ownerKey a b
      poolR recR mktW destW vaultW ixSliceR ixSliceW hLenW10 :=
  let h := fun (hDel : DelayedReady _ _ _ _) => Hw hDel fun _ hPay =>
    corePoolBacking_from_genesis w genesis initStep scope sDex sMkt sVlt ⟨b.bound.live, hMktDex⟩ g mktCash hPay
  ins_post_resolve_delayed_exit_end_to_end boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R
    hRecAt1R hOwnAt2R hMktAt3R hCommitA goodA resA trace boundsW hLenW10 hPoolAt0W hRecAt1W
    hNd0W hNd1W hMatured hBurnLeReq hopW h kindByteW

#print axioms ins_post_resolve_delayed_exit_end_to_end
#print axioms ins_post_resolve_delayed_exit_from_genesis

end Percolator.Verify.AbstractInsPostResolveExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveExit."
