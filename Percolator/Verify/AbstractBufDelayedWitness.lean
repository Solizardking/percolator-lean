import Percolator.Verify.AbstractBufDelayedStepB
import Percolator.Verify.AbstractBufDelayedWdHyps
import LeanSVM.Verify.Hygiene

/-!
# Closed Compiled Concrete Multi-User Buffer Delayed Exit Witness (Issues #167, #171)

Instantiates `buf_delayed_exit_end_to_end` (ZERO `InsCrossTxSync`) on `concreteTypedWorld` with RFC 8032 Ed25519
LP signer keys (`fOwnerA`, `fOwnerB`), the canonical `tryFindPda` buffer pool PDA (`fBufPool`, `kind = 1`,
`withdrawDelaySlots = 2800`, `bump = 254`) and committed-CPI SPL vault settlement.  Its hypotheses come from the
kernel-checked leaves `AbstractBufDelayedReq` (Op 4), `AbstractBufDelayedStepB` (LP B's linked Op 2 and the tick,
closed snapshots `bSnap2` / `bSnap3`) and `AbstractBufDelayedWdHyps` (Bob's final Op 2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractBufDelayedWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
  Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedBufferNavAndBounty
  Percolator.Verify.TypedWithdrawQueueNiAgave
  Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractInsDelayedBridge
  Percolator.Verify.AbstractInsDelayedFixture Percolator.Verify.AbstractBufDelayedEndToEnd
  Percolator.Verify.AbstractBufDelayedFixture Percolator.Verify.AbstractBufDelayedReq
  Percolator.Verify.AbstractBufDelayedStepB Percolator.Verify.AbstractBufDelayedWdHyps
  Percolator.Verify.AbstractInsDelayedReqHyps

/-- **Closed Compiled Multi-User Buffer Witness (`buf_delayed_exit_multi_user_witness`):**
    Executes compiled Op 4 `RequestWithdraw(400)` on `fBufPool` (`kind = 1`, `withdrawDelaySlots =
    2800`) at slot `2900` (`exitCap = 800`, `unlock = 5700`) -> LP B compiled committed-CPI Op 2
    `Withdraw(100)` on `fBufPool` -> Core Op 25 -> SPL `TransferChecked(200)` (`totalShares : 2000
    -> 1900`, `mkt.buffer : 4000 -> 3800`, `splVault : 10000 -> 9800`, `cumCharged = 0`, ZERO
    `InsCrossTxSync`) -> 2,800-slot tick `2900 -> 5700` -> Bob compiled Op 2 `Withdraw(400)` ->
    Core Op 25 -> SPL `TransferChecked(800)` debiting `mkt.buffer : 3800 -> 3000` and `splVault :
    9800 -> 9000` with exact payout `800 = exitCap`. -/
theorem buf_delayed_exit_multi_user_witness :
    let sR := serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler
    ∃ (snap2 snap3 : Snapshot fTrack) (s1 sPost : SvmState),
      let sW := serializeLinkedInsTx snap3.chain bMetasW bSgW bIxW fModProg fCoreProg
      let vW := accPtr ACC_MEM_LO (txAccSpecs snap3.chain bMetasW bSgW)
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      bSnap1.chain = commitTx bChain0 bMetasR bSgR s1 ∧
      CompiledInsBufQueueTrace fTrack bProtInsRec fRecA bSnap1
        [(bSnap1, snap2), (snap2, snap3)] snap3 ∧
      snap3.nav.buffer.cumCharged = bSnap1.nav.buffer.cumCharged ∧
      fieldNat (bSnap1.chain.acctOrEmpty fBufPool) InsPoolOff.totalShares = 2000 ∧
      fieldNat (snap3.chain.acctOrEmpty fBufPool) InsPoolOff.totalShares = 1900 ∧
      fieldNat (bSnap1.chain.acctOrEmpty fMktKey) MktOff.buffer = 4000 ∧
      fieldNat (snap3.chain.acctOrEmpty fMktKey) MktOff.buffer = 3800 ∧
      fieldNat (bSnap1.chain.acctOrEmpty fVaultKey) 64 = 10000 ∧
      fieldNat (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 ∧
      snap3.chain.accts fRecA = bSnap1.chain.accts fRecA ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      splBalance sPost (vW 5) = splBalance sW (vW 5) + 800 ∧
      splBalance sW (vW 7) = 9800 ∧
      splBalance sPost (vW 7) = 9000 ∧
      sPost.readU64 (AccountView.dataPtr (vW 4) + MktOff.buffer) =
        sW.readU64 (AccountView.dataPtr (vW 4) + MktOff.buffer) - 800 := by
  have hReq := bChain0_reqPrep
  have hW := bob_endToEndHyps
  dsimp only at hReq hW
  have hMat : (bChain0.slot + (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg
      defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs bChain0 bMetasR bSgR) 0) + InsPoolOff.withdrawDelaySlots)).toNat ≤
      bSnap3.chain.slot.toNat := by
    rw [hReq.2.2.2.2.2.2.2]
    decide
  have hBurnLe : ((serializeLinkedInsTx bSnap3.chain bMetasW bSgW bIxW fModProg fCoreProg).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs bSnap3.chain bMetasW bSgW) + 8 + 1)).toNat ≤
      ((serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8 + 1)).toNat := by
    rw [show bSnap3.chain = bChain3 from rfl, hW.2.2.2.1, hReq.2.2.2.2.2.2.1]
    decide
  have hBuf : acctMktBuffer bSnap3.nav.market = 3800 := by decide +kernel
  have hPay800 := hBuf.symm ▸ hW.2.2.2.2.2
  obtain ⟨s1, sPost, hDispR, hComA, hRecEq, _, hDispW, _, _, _, _, _, hPayW⟩ :=
    buf_delayed_exit_end_to_end (w := concreteTypedWorld) (t := fTrack) (cPre := bChain0) (metasR := bMetasR)
      (sgR := bSgR) (ixR := bIxR) (hCpiR := defaultCpiHandler) (metasW := bMetasW) (sgW := bSgW) (ixW := bIxW)
      (a := bSnap1) (b := bSnap3) (rInsKey := bProtInsRec) (rBufKey := fRecA) (ownerKey := fOwnerA)
      (ixSliceW := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs bSnap3.chain bMetasW bSgW) + 8, 9⟩)
      bBoundsR0 hReq.1 hReq.2.1 hReq.2.2.1 hReq.2.2.2.1 hReq.2.2.2.2.1 hReq.2.2.2.2.2.1
      rfl rfl rfl rfl bReq_commit_eq bLpB_tick_trace bNav0_good bBoundsW3 (by decide) rfl rfl
      (txAccSpecs_nd_of_nodup (metas := bMetasW) (by decide +kernel) 0 (by decide))
      (txAccSpecs_nd_of_nodup (metas := bMetasW) (by decide +kernel) 1 (by decide)) hMat hBurnLe hW.2.1
      (fun _ => hBuf.symm ▸ hW.1) hW.2.2.1
  obtain ⟨payout, hPOutNat, hDestB, hVltB, hMktB⟩ := hPayW (Nat.lt_of_lt_of_eq (by decide : 0 < 800) hPay800.symm)
  have hPOutEq : payout = 800 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOutNat.trans hPay800))
  subst hPOutEq
  exact ⟨bSnap2, bSnap3, s1, sPost, hDispR, hComA, bLpB_tick_trace, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hRecEq, hDispW, hDestB,
    hW.2.2.2.2.1, hVltB.trans (congrArg (· - 800) hW.2.2.2.2.1), hMktB⟩

#print axioms buf_delayed_exit_multi_user_witness

end Percolator.Verify.AbstractBufDelayedWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedWitness."
