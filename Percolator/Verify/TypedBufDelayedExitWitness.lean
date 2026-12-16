import Percolator.Verify.TypedBufDelayedExitWitnessReq
import Percolator.Verify.TypedBufDelayedExitWitnessStepB
import LeanSVM.Verify.Hygiene

/-!
# Closed Compiled Concrete Multi-User Buffer Delayed Exit Witness (Issue #167)

Instantiates `buf_delayed_exit_end_to_end` (ZERO `InsCrossTxSync`) on `concreteTypedWorld` with
RFC 8032 Ed25519 LP signer keys (`fOwnerA`, `fOwnerB`), canonical `tryFindPda` buffer pool PDA
(`fBufPool`, `kind = 1`, `withdrawDelaySlots = 2800`, `bump = 254`), and committed-CPI SPL vault
settlement:
1. Bob (`fOwnerA`) executes compiled Op 4 `RequestWithdraw(400)` on `fBufPool` (`kind = 1`) at
   slot `2900` (`exitCap = 800`, `unlock = 5700`), committing to `bSnap1`.
2. During the delay, LP B (`fOwnerB`) executes compiled committed-CPI Op 2 `Withdraw(100)` on
   `fBufPool` (`kind = 1`) -> Core Op 25 (`withdrawBuffer`) -> SPL `TransferChecked(200)` via
   `CompiledInsBufQueueStep.bufLiquidityLinked`, mutating `fBufPool.totalShares : 2000 -> 1900`,
   `mkt.buffer : 4000 -> 3800`, and `splVault : 10000 -> 9800` with `cumCharged = 0`.
3. `CompiledInsBufQueueStep.slotTick` advances clock `2900 -> 5700`, unlocking Bob's request.
4. Bob executes compiled Op 2 `Withdraw(400)` (`kind = 1`) -> Core Op 25 -> SPL
   `TransferChecked(800)` debiting `mkt.buffer : 3800 -> 3000` and `splVault : 9800 -> 9000` with
   exact payout `800 = exitCap`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
  Percolator.Verify.TypedBufferNavAndBounty
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
  Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedBufDelayedExitEndToEnd
  Percolator.Verify.TypedBufDelayedExitFixture Percolator.Verify.TypedBufDelayedExitWitnessReq
  Percolator.Verify.TypedBufDelayedExitWdSlots Percolator.Verify.TypedBufDelayedExitWdEnd
  Percolator.Verify.TypedBufDelayedExitWitnessStepB

private theorem fTrack_mod : fTrack.moduleId = fModProg := rfl
private theorem fWorld_prog : concreteTypedWorld.progId = fCoreProg := rfl

private theorem u64_eq_800 {x : UInt64} (h : x.toNat = 800) : x = 800 :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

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
  obtain ⟨snap2, snap3, hTr, hSl3, hChgEq, hSh0, hSh1, hBuf0, hBuf1, hVlt0, hVlt1, ⟨hWIn⟩⟩ :=
    lpB_step_and_tick
  have hReq := bChain0_reqPrep
  dsimp only at hReq
  have hW := bufWd_endToEnd hWIn
  dsimp only at hW
  have hBuf3800 : acctMktBuffer snap3.nav.market = 3800 := by
    have hEq : snap3.nav.market = hWIn.p4 := Option.some.inj (snap3.bound.market.symm.trans hWIn.a4)
    rw [hEq]
    exact hWIn.p4Buf
  have hMat : (bChain0.slot + (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg
      defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs bChain0 bMetasR bSgR) 0) + InsPoolOff.withdrawDelaySlots)).toNat ≤
      snap3.chain.slot.toNat := by
    rw [hReq.2.2.2.2.2.2.2, hSl3]
    decide
  have hBurnLe : ((serializeLinkedInsTx snap3.chain bMetasW bSgW bIxW fModProg fCoreProg).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain bMetasW bSgW) + 8 + 1)).toNat ≤
      ((serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8 + 1)).toNat := by
    rw [hW.2.2.2.1, hReq.2.2.2.2.2.2.1]
    decide
  have hReqCom := bReq_commit_eq
  have hEndHyps := hBuf3800.symm ▸ hW.1
  have hPay800 := hBuf3800.symm ▸ hW.2.2.2.2.1
  have hHopW := hW.2.1
  have hKindW := hW.2.2.1
  have hVlt9800 := hW.2.2.2.2.2
  rw [← fTrack_mod] at hReq hReqCom hMat hBurnLe hHopW hKindW hEndHyps
  rw [← fWorld_prog] at hBurnLe hHopW hKindW hEndHyps
  obtain ⟨s1, sPost, hDispR, hComA, hRecEq, _, hDispW, _, _, _, _, _, hPayW⟩ :=
    buf_delayed_exit_end_to_end (a := bSnap1) (b := snap3) (rInsKey := bProtInsRec)
      (rBufKey := fRecA) (ownerKey := fOwnerA)
      (ixSliceW := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain bMetasW bSgW) + 8, 9⟩)
      bBoundsR0 hReq.1 hReq.2.1 hReq.2.2.1 hReq.2.2.2.1 hReq.2.2.2.2.1 hReq.2.2.2.2.2.1
      rfl rfl rfl rfl hReqCom hTr bNav0_good hWIn.bounds (by decide) rfl rfl
      (bwd_nd hWIn 0 (by decide)) (bwd_nd hWIn 1 (by decide)) hMat hBurnLe hHopW
      (fun _ => hEndHyps) hKindW
  rw [fTrack_mod] at hDispR hDispW hPayW
  rw [fWorld_prog] at hDispW hPayW
  obtain ⟨payout, hPOutNat, hDestB, hVltB, hMktB⟩ := hPayW (hPay800.symm ▸ by decide)
  have hPOutEq : payout = 800 := u64_eq_800 (hPOutNat.trans hPay800)
  subst hPOutEq
  have hVlt9000 : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs snap3.chain bMetasW bSgW) 7) =
      9000 := hVltB.trans (congrArg (· - 800) hVlt9800)
  exact ⟨snap2, snap3, s1, sPost, hDispR, hComA, hTr, hChgEq, hSh0, hSh1, hBuf0, hBuf1,
    hVlt0, hVlt1, hRecEq, hDispW, hDestB, hVlt9800, hVlt9000, hMktB⟩

#print axioms buf_delayed_exit_multi_user_witness

end Percolator.Verify.TypedBufDelayedExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWitness."
