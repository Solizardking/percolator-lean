import Percolator.Verify.AbstractInsDelayedEndToEnd
import LeanSVM.Verify.Hygiene

/-!
# End-to-End Buffer Delayed Exit Across Arbitrary Other-Users Trace (Issues #167, #171)

Closes Issue #167 with ZERO `InsCrossTxSync`: composes compiled Op 4 (`RequestWithdraw`,
`kind = 1`), arbitrary compiled other-users `CompiledInsBufQueueTrace` (`#134`, including other
LPs depositing/withdrawing and traders acting during the delay), and compiled Op 2 (`Withdraw`,
`kind = 1`) -> Core Op 25 (`withdrawBuffer`) -> SPL `TransferChecked`.

Proves unconditional `proratedClaimPayout` bounds and exact SPL payout floor
`payout ≥ floor(burn * exitCapPayout / pending)` (and `payout = floor(burn * exitCapPayout /
pending)` on delayed pools, `payout = exitCapPayout` on full burn) whenever no bankruptcy charges
hit the buffer during the delay (`b.nav.buffer.cumCharged = a.nav.buffer.cumCharged`).
Buffer charges during the delay are intentionally excluded from the payout floor because buffer
LPs absorb market bankruptcy shortfalls.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractBufDelayedEndToEnd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.AbstractCorePoolNav Percolator.Verify.AbstractCorePoolHistory
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractInsRequestCloseExists
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractInsDelayedMath Percolator.Verify.AbstractInsDelayedBridge
open Percolator.Verify.AbstractInsDelayedEndToEnd

private theorem step_cumCharged_mono {w : TypedWorld} {t : Tracking w} {rInsKey rBufKey : Pubkey}
    {a b : Snapshot t} (step : CompiledInsBufQueueStep t rInsKey rBufKey a b) :
    a.nav.buffer.cumCharged ≤ b.nav.buffer.cumCharged := by
  cases step with
  | coreLive _ _ _ _ _ _ ghostCounters _ =>
    rw [ghostCounters.2.2]
    exact Nat.le_add_right _ _
  | insLiquidity _ _ _ _ _ counters _ => exact Nat.le_of_eq counters.2.2.symm
  | insLiquidityLinked _ counters _ => exact Nat.le_of_eq counters.2.2.symm
  | bufLiquidity _ _ _ execution _ _ =>
    generalize b.nav.buffer = bBuf at execution ⊢
    cases execution
    · exact Nat.le_refl _
    · exact Nat.le_refl _
  | bufLiquidityLinked exec _ => exact Nat.le_of_eq exec.hChg.symm
  | insQueueOp _ _ _ counters _ => exact Nat.le_of_eq counters.2.2.symm
  | slotTick _ _ counters => exact Nat.le_of_eq counters.2.2.symm

/-- Endpoint equality `b.nav.buffer.cumCharged = a.nav.buffer.cumCharged` implies zero buffer
    charges on every edge of `CompiledInsBufQueueTrace`, because `cumCharged` is monotone. -/
theorem compiled_ins_buf_queue_cumCharged_eq_of_end {w : TypedWorld} {t : Tracking w}
    {rInsKey rBufKey : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b) :
    a.nav.buffer.cumCharged ≤ b.nav.buffer.cumCharged ∧
    (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
      ∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) := by
  induction trace with
  | refl => exact ⟨Nat.le_refl _, fun _ _ h => nomatch h⟩
  | @snoc mid last log tr step ih =>
    have hStep := step_cumCharged_mono step
    refine ⟨Nat.le_trans ih.1 hStep, fun hEq e he => ?_⟩
    have hMidEq : mid.nav.buffer.cumCharged = a.nav.buffer.cumCharged := by omega
    rcases List.mem_append.mp he with hL | hR
    · exact ih.2 hMidEq e hL
    · cases List.mem_singleton.mp hR
      dsimp only
      omega

/-- **Headline (`buf_delayed_exit_end_to_end`, ZERO `InsCrossTxSync`):**
    End-to-end Buffer (`kind = 1`) delayed exit across ANY compiled other-users trace
    (`CompiledInsBufQueueTrace`): Op 4 `RequestWithdraw` -> arbitrary other-users trace & delay
    -> Op 2 `Withdraw` (PDA-signed Core Op 25 -> SPL `TransferChecked`), discharging `DelayedReady`
    without `InsCrossTxSync` and proving exact SPL payout bounds (`payout ≥ floor(burn * exitCap /
    req)` and `payout = exitCap` on full burn whenever `b.nav.buffer.cumCharged =
    a.nav.buffer.cumCharged`, i.e., no bankruptcy charges hit the buffer during the delay). -/
theorem buf_delayed_exit_end_to_end {w : TypedWorld} {t : Tracking w}
    {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey}
    {ixR ixW : ByteArray} {hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {nR nW : UInt64} {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) 1 ACC_MEM_LO
      poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok 1 (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR) (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.bufPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rBufKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey)
    (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
    (goodA : a.nav.Good)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.bufPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rBufKey)
    (hNd0W : ((txAccSpecs b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((txAccSpecs b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (cPre.slot + (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (ixSliceW.ptr + 1)).toNat ≤
      ((serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (ixSliceW.ptr + 0) = 2)
    (Hw : DelayedReady (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ixSliceW →
      EndToEndPoolHyps 1 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
        ACC_MEM_LO nW (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
        (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixSliceW (acctMktBuffer b.nav.market))
    (kindByteW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0) +
        InsPoolOff.poolKind) = 1) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let b0 := a.nav.buffer.cash
    let s0Sh := a.nav.buffer.totalShares
    let b1 := b.nav.buffer.cash
    let s1Sh := b.nav.buffer.totalShares
    let xCap := req * b0 / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktBuffer b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx cPre metasR sgR s1 ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.bufPool rBufKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn b1 s1Sh xCap req ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
        pay = proratedClaimPayout burn b1 s1Sh xCap req) ∧
      (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
        burn * xCap / req ≤ pay ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
          pay = burn * xCap / req) ∧
        (burn = req → xCap ≤ pay ∧
          (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap))) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.buffer) =
          sW.readU64 (mktW.dataPtr + MktOff.buffer) - payout) := by
  intro sR sW poolW recW req burn b0 s0Sh b1 s1Sh xCap pay
  obtain ⟨s1, hReqK, hPostR⟩ := handleRequestWithdrawK_exists Hreq
  have hDispR : InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 := by
    unfold InsuranceModule.dispatch
    rw [bind_run hIxR]
    refine bind_step (AbstractInsWithdrawExists.guard hLenR) ?_
    refine bind_step ((loadU8_ok_iff ixSliceR.ptr 0 4 sR sR).mpr ⟨hopR.symm, rfl⟩) ?_
    unfold handleRequestWithdraw
    exact bind_step hpeekR hReqK
  have hACh : a.chain = commitTx cPre metasR sgR s1 := hCommitA s1 hDispR
  obtain ⟨hProtA, hFrA⟩ := commit_request_protected_receipt boundsR Hreq hReqK hPostR
    hPoolAt0R hRecAt1R hOwnAt2R
  rw [← hACh] at hProtA hFrA
  have ⟨ra, hRaGet, _, hRaSz, _⟩ := hProtA
  obtain ⟨hS0Eq, _, _, hB0Eq⟩ := preReq_pool_mkt_reads boundsR Hreq hFrA
    (by simpa only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      using hPoolAt0R) hMktAt3R ⟨ra, hRaGet, hRaSz⟩
  simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hS0Eq
  have hCapEq : (reqCap sR 1 poolR mktR ixSliceR).toNat = xCap := by
    have hNavEq : (reqNav sR 1 poolR mktR).toNat = b0 := by
      rw [reqNav_buffer hLiveReq, hB0Eq]
    unfold reqCap
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt Hreq.fitCap, hNavEq, hS0Eq]
  rw [hCapEq] at hProtA
  obtain ⟨goodB, _, hRecEq, _, _, _, hBufRatio⟩ := compiled_ins_buf_queue_summary trace goodA
  have hProtB := protectedInsReceipt_of_acct_eq hProtA hRecEq
  have hReqPos : 0 < req := UInt64.lt_iff_toNat_lt.mp (by simpa using Hreq.reqPos : (0 : UInt64) < _)
  obtain ⟨hPendW, _, hCapW, hReadyW⟩ := withdraw_receipt_reads_and_ready (coreId := w.progId)
    (poolW := poolW) (ixSlice := ixSliceW) boundsW hProtB (by omega) hRecAt1W hNd1W
    hReqPos (UInt64.toNat_lt _) (UInt64.toNat_lt _) (hCapEq ▸ UInt64.toNat_lt _) hMatured hBurnLeReq
  obtain ⟨sPost, hDispW, _, hTotW, hShW, hPayW⟩ :=
    ins_withdraw_dispatch_end_to_end (Hw hReadyW) kindByteW hopW
  have hPoolTotW : (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat = s1Sh := by
    obtain ⟨pB, hpB, _, hpSz, _, _, _, _, hpSh⟩ := b.bound.bufferPool
    rw [serializeLinkedInsTx_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at b.chain metasW sgW ixW t.moduleId
      boundsW (by omega) hNd0W (hPoolAt0W.symm ▸ hpB) InsPoolOff.totalShares (by
        change 168 ≤ pB.data.size at hpSz
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        omega)
    exact (congrArg UInt64.toNat h).trans hpSh
  have hPendPosW : 0 < (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hReqPos
  have hBurnLeW : (sW.readU64 (ixSliceW.ptr + 1)).toNat ≤
      (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hBurnLeReq
  obtain ⟨hProLe, hProEq⟩ := wdPayNat_prorated_bounds (s := sW) (ix := ixSliceW)
    (pData := poolW.dataPtr) (rData := recW.dataPtr) (ins := acctMktBuffer b.nav.market)
    hPendPosW hBurnLeW
  rw [hPoolTotW, hCapW, hPendW, ← b.bound.cash] at hProLe hProEq
  refine ⟨s1, sPost, hDispR, hACh, hRecEq, hProtB, hDispW, hTotW, hShW, hProLe, hProEq, ?_, hPayW⟩
  intro hNoChg
  have hEdgeChg := (compiled_ins_buf_queue_cumCharged_eq_of_end trace).2 hNoChg
  have hRatio : b0 * s1Sh ≤ b1 * s0Sh := hBufRatio hEdgeChg
  have hS1PosW : 0 < (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat := by
    rw [hPoolTotW]
    exact goodB.2.2.2
  have hRatW : b0 * (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat ≤
      (acctMktBuffer b.nav.market).toNat * s0Sh := by
    rw [hPoolTotW, ← b.bound.cash]
    exact hRatio
  have hGc := wdPayNat_ge_cap_of_ratio (s := sW) (ix := ixSliceW) (pData := poolW.dataPtr)
    (rData := recW.dataPtr) (ins := acctMktBuffer b.nav.market) (nav0 := b0) (S0 := s0Sh)
    hPendPosW hBurnLeW goodA.2.2.2 hS1PosW hRatW (by rw [hCapW, hPendW])
  dsimp only at hGc
  rw [hCapW, hPendW] at hGc
  exact hGc

#print axioms buf_delayed_exit_end_to_end

end Percolator.Verify.AbstractBufDelayedEndToEnd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedEndToEnd."
