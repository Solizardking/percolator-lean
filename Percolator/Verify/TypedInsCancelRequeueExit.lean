import Percolator.Verify.AbstractInsDelayedEndToEnd
import Percolator.Verify.TypedCancelRequeue
import LeanSVM.Verify.Hygiene

/-!
# End-to-End Insurance Cancel -> Requeue -> Other-Users Trace -> Withdraw (Issue #148)

Closes Issue #148 Part 2 with ZERO `InsCrossTxSync` and ZERO `InsRequeueSync`:
1. `commit_cancel_pending_zero`: committed Op 5 (`CancelWithdraw`) zeroes `pendingWithdrawShares`
   on the real `Chain` account without any cross-tx sync hypothesis.
2. `ins_cancel_requeue_delayed_exit_end_to_end`: composes compiled Op 5 (`CancelWithdraw`) ->
   optional intervening `CompiledInsBufQueueTrace` -> compiled Op 4 (`RequestWithdraw`, proving
   weak and strict cap growth `oldCap < newCap`) -> arbitrary other-users `CompiledInsBufQueueTrace`
   across the delay -> compiled Op 2 (`Withdraw` -> Core Op 9 -> SPL `TransferChecked`), proving
   final SPL payout satisfies `oldCap ≤ newCap ≤ payout` (and `oldCap < newCap = payout` under
   strict growth and full repayment).
3. `ins_delayed_exit_from_genesis_other_users`: genesis-backed delayed exit discharging both
   `CorePoolBacking` from clean `InitDex` genesis and `DelayedReady` + `payout ≥ exitCap` from
   `CompiledInsBufQueueTrace` (zero `InsCrossTxSync`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsCancelRequeueExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractCorePoolHistory
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractInsQueueNiTrace
open Percolator.Verify.AbstractInsRequestCloseExists Percolator.Verify.TypedInsCancelExists
open Percolator.Verify.TypedCancelRequeue Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractInsDelayedMath
open Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.AbstractInsDelayedEndToEnd

/-- Committed Op 5 (`CancelWithdraw`) zeroes `pendingWithdrawShares` on the real `Chain`
    receipt account without any `InsRequeueSync` assumption. -/
theorem commit_cancel_pending_zero {c0 : Chain} {metasC : List TxAccMeta} {sgC : List Pubkey}
    {ixC : ByteArray} {modId rKey : Pubkey} {hCpiC : VerifyCpiHandler}
    {recC ownC : AccountView} {ixSliceC : LeanSVM.ByteSlice} {pidC : Ptr} {sC : SvmState}
    (boundsC : AgaveTxBounds c0 metasC sgC ixC)
    (hRunC : handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c0 metasC sgC ixC modId hCpiC) = .ok () sC)
    (hRecAt0C : (metasC[0]?).map TxAccMeta.key = some rKey) :
    let _ := (recC, ownC, ixSliceC, pidC)
    ∃ a1, (commitTx c0 metasC sgC sC).accts rKey = some a1 ∧
      a1.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU64 a1.data InsRecOff.pendingWithdrawShares.toNat = 0 ∧
      AgaveAuto.AccountFrame c0 (commitTx c0 metasC sgC sC) (fun k => k = rKey) := by
  obtain ⟨rec, _, a1, _, hGet1, _, hSz0, _, _, hSz1, _, _, _, hPend0, hFr, hKey0⟩ :=
    ins_cancel_commit_effect boundsC hRunC
  have hEq : rec = rKey := Option.some.inj (hKey0.symm.trans hRecAt0C)
  subst hEq
  exact ⟨a1, hGet1, hSz1.trans hSz0, hPend0, hFr⟩

/-- **Headline 2 (`ins_cancel_requeue_delayed_exit_end_to_end`, ZERO `InsCrossTxSync`,
    ZERO `InsRequeueSync`):**
    Full 4-stage compiled Insurance cancel -> requeue -> other-users delay trace -> withdraw:
    connects old stored `exitCapPayout` before cancel (expressed via `hOldCap` as the historical
    floor-division cap `req * navOld / a.nav.insuranceShares` at `navOld ≤ i0 + f0`) to requeued
    `newCap` (proving `oldCap ≤ newCap` and strict growth `oldCap < newCap`) and to the final SPL
    Token `TransferChecked` payout paid to `destW` after arbitrary other users mutate the pool and
    market during the delay. -/
theorem ins_cancel_requeue_delayed_exit_end_to_end {w : TypedWorld} {t : Tracking w}
    {c0 : Chain} {metasC metasR metasW : List TxAccMeta} {sgC sgR sgW : List Pubkey}
    {ixC ixR ixW : ByteArray} {hCpiC hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {snap1 snap1' a b : Snapshot t}
    {logCR logRW : List (Snapshot t × Snapshot t)} {nC nR nW : UInt64} {navOld : Nat}
    {recC ownC poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceC ixSliceR ixSliceW : LeanSVM.ByteSlice} {pidC progIdR progIdW : Ptr}
    (boundsC : AgaveTxBounds c0 metasC sgC ixC)
    (Hc : InsCancelHyps (serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC) ACC_MEM_LO
      recC ownC ixSliceC pidC)
    (hIxC : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC) =
      .ok (nC, recC, ixSliceC, pidC) (serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC))
    (hLenC : decide (ixSliceC.len ≥ 1) = true)
    (hopC : (serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC).readU8 (ixSliceC.ptr + 0) = 5)
    (hRecAt0C : (metasC[0]?).map TxAccMeta.key = some rInsKey)
    (hCommit1 : ∀ sC, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC) = .ok () sC →
      snap1.chain = commitTx c0 metasC sgC sC)
    (traceCR : CompiledInsBufQueueTrace t rInsKey rBufKey snap1 logCR snap1')
    (good1 : snap1.nav.Good)
    (boundsR : AgaveTxBounds snap1'.chain metasR sgR ixR)
    (Hr : InsReqPrep (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO
      poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR)
      poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO
      (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR) =
      .ok 0 (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO
      (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR)
        (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR).readU8
      (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey)
    (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx snap1'.chain metasR sgR s1)
    (hOldCap : ((serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC).readU64
      (recC.dataPtr + InsRecOff.exitCapPayout)).toNat =
      ((serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR).readU64
        (ixSliceR.ptr + 1)).toNat * navOld / a.nav.insuranceShares)
    (hNavLe : navOld ≤ (acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat)
    (traceRW : CompiledInsBufQueueTrace t rInsKey rBufKey a logRW b)
    (goodA : a.nav.Good)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (actB : acctMktStatus b.nav.market ≠ STATUS_RESOLVED)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW)
    (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.insPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rInsKey)
    (hNd0W : ((txAccSpecs b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((txAccSpecs b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (snap1'.chain.slot +
      (serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR).readU64
        (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (ixSliceW.ptr + 1)).toNat ≤
      ((serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR).readU64
        (ixSliceR.ptr + 1)).toNat)
    (hopW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (ixSliceW.ptr + 0) = 2)
    (Hw : DelayedReady (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ixSliceW →
      EndToEndPoolHyps 0 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
        ACC_MEM_LO nW (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
        (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixSliceW (acctMktInsurance b.nav.market))
    (kindByteW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0) +
        InsPoolOff.poolKind) = 0) :
    let sC0 := serializeTxWithCpi c0 metasC sgC ixC t.moduleId hCpiC
    let sR := serializeTxWithCpi snap1'.chain metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let oldCap := (sC0.readU64 (recC.dataPtr + InsRecOff.exitCapPayout)).toNat
    let i0 := (acctMktInsurance a.nav.market).toNat
    let f0 := (acctMktInsFronted a.nav.market).toNat
    let s0Sh := a.nav.insuranceShares
    let i1 := (acctMktInsurance b.nav.market).toNat
    let f1 := (acctMktInsFronted b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let newCap := req * (i0 + f0) / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktInsurance b.nav.market)
    ∃ sC s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sC0 = .ok () sC ∧
      snap1.chain = commitTx c0 metasC sgC sC ∧
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx snap1'.chain metasR sgR s1 ∧
      b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      oldCap ≤ newCap ∧
      (req * navOld + s0Sh ≤ req * (i0 + f0) → oldCap < newCap) ∧
      proratedClaimPayout burn i1 s1Sh newCap req ≤ pay ∧
      (f1 = 0 → burn = req →
        oldCap ≤ newCap ∧ newCap ≤ pay ∧
        (req * navOld + s0Sh ≤ req * (i0 + f0) → oldCap < newCap) ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = newCap)) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
          sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout) := by
  intro sC0 sR sW poolW recW req burn oldCap i0 f0 s0Sh i1 f1 s1Sh newCap pay
  obtain ⟨sC, hRunC, _⟩ := handleCancelWithdraw_exists Hc
  have hDispC : InsuranceModule.dispatch ACC_MEM_LO sC0 = .ok () sC := by
    unfold InsuranceModule.dispatch
    rw [bind_run hIxC]
    refine bind_step (AbstractInsWithdrawExists.guard hLenC) ?_
    refine bind_step ((loadU8_ok_iff ixSliceC.ptr 0 5 sC0 sC0).mpr ⟨hopC.symm, rfl⟩) ?_
    exact hRunC
  have hCh1 : snap1.chain = commitTx c0 metasC sgC sC := hCommit1 sC hDispC
  obtain ⟨a1, hGet1, hSz1, hPend1, _⟩ := commit_cancel_pending_zero (recC := recC) (ownC := ownC)
    (ixSliceC := ixSliceC) (pidC := pidC) boundsC hRunC hRecAt0C
  rw [← hCh1] at hGet1
  obtain ⟨_, hRecCR, _, _, _, _, _⟩ := compiled_ins_buf_queue_summary traceCR good1
  have hGet1' : snap1'.chain.accts rInsKey = some a1 := hRecCR.trans hGet1
  have hPendZeroR : sR.readU64 (recR.dataPtr + InsRecOff.pendingWithdrawShares) = 0 := by
    have validR := serializeTxWithCpi_valid_input_of_bounds snap1'.chain metasR sgR ixR
      t.moduleId hCpiR boundsR
    obtain ⟨_, count, _, rfl, _, _, _, _, _, nd1, _, _⟩ := validR.parseStrict4_ok Hr.parsed
    have hLen4 : 4 ≤ metasR.length := by simpa only [txAccSpecs_length] using count
    have h1 : 1 < metasR.length := by omega
    have hK1 : (metasR[1]'h1).key = rInsKey := by
      simpa only [List.getElem?_eq_getElem h1, Option.map_some, Option.some.injEq] using hRecAt1R
    have hRd := ChainLiveness.serializeTx_slot_readU64_at snap1'.chain metasR sgR ixR t.moduleId
      boundsR h1 nd1 (hK1.symm ▸ hGet1') InsRecOff.pendingWithdrawShares (by
        rw [hSz1]
        decide)
    rw [serializeTxWithCpi_readU64]
    exact hRd.trans hPend1
  have Hreq := Hr.toReqHyps hPendZeroR
  obtain ⟨s1, sPost, hDispR, hACh, hRecRW, _, hDispW, _, _, hProLe, _, hRepaid, _, _, hPayW⟩ :=
    ins_delayed_exit_end_to_end boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R hRecAt1R
      hOwnAt2R hMktAt3R hCommitA traceRW goodA actA actB boundsW hLenW10 hPoolAt0W hRecAt1W
      hNd0W hNd1W hMatured hBurnLeReq hopW Hw kindByteW
  have hGrow := requeue_cap_growth (shares := req) (total := s0Sh) hNavLe
  have hOldLeNew : oldCap ≤ newCap := by
    dsimp only [oldCap, newCap, i0, f0, s0Sh, req]
    rw [hOldCap]
    exact hGrow.1
  have hStrict : req * navOld + s0Sh ≤ req * (i0 + f0) → oldCap < newCap := fun hstep => by
    dsimp only [oldCap, newCap, i0, f0, s0Sh, req]
    rw [hOldCap]
    exact hGrow.2.2 goodA.2.2.1 hstep
  refine ⟨sC, s1, sPost, hDispC, hCh1, hDispR, hACh, hRecRW, hDispW, hOldLeNew, hStrict,
    hProLe, ?_, hPayW⟩
  intro hF10 hFull
  obtain ⟨hCapLe, hCapEq⟩ := (hRepaid hF10).2.2 hFull
  exact ⟨hOldLeNew, hCapLe, hStrict, hCapEq⟩

#print axioms commit_cancel_pending_zero
#print axioms ins_cancel_requeue_delayed_exit_end_to_end

end Percolator.Verify.TypedInsCancelRequeueExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsCancelRequeueExit."
