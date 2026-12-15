import Percolator.Verify.TypedInsDelayedExitStepsB
import Percolator.Verify.TypedInsDelayedExitWitnessReq
import LeanSVM.Verify.Hygiene

/-!
# Closed Compiled Multi-User Insurance Delayed-Exit Witnesses (Issue #148)

Instantiates both end-to-end theorems (zero `InsCrossTxSync` / `InsRequeueSync`) on a concrete
`concreteTypedWorld` multi-user trace:
1. `ins_delayed_exit_multi_user_witness`: LP A Request(400) -> LP B Withdraw(100) -> tick -> LP A Withdraw(400).
2. `ins_cancel_requeue_exit_multi_user_witness`: LP A Cancel(400) -> Request(800) -> LP B -> tick -> Withdraw(400).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractInsDelayedExitWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedInsQueueNiTrace Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsDelayedExitEndToEnd Percolator.Verify.TypedInsCancelRequeueExit
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
open Percolator.Verify.TypedInsDelayedExitStepsB Percolator.Verify.TypedInsDelayedExitWitnessHyps
open Percolator.Verify.TypedInsDelayedExitWitnessCancel Percolator.Verify.TypedInsDelayedExitWitnessReq

/-- Shared postcondition for LP B's mutation + clock tick + LP A's delayed withdrawal (`payout = 800`). -/
abbrev InsLpBExitPost (stSl : UInt64) (snap2 snap3 : Snapshot fTrack) (sPost : SvmState) : Prop :=
  let sW := serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg
  let vW := accPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW)
  CompiledInsBufQueueTrace fTrack fRecA fProtBufRec (fSnap1 stSl) [(fSnap1 stSl, snap2), (snap2, snap3)] snap3 ∧
  snap3.chain.acctOrEmpty fInsPool ≠ (fSnap1 stSl).chain.acctOrEmpty fInsPool ∧
  fieldNat ((fSnap1 stSl).chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 ∧
  fieldNat (snap3.chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 1900 ∧
  fieldNat ((fSnap1 stSl).chain.acctOrEmpty fVaultKey) 64 = 10000 ∧
  fieldNat (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 ∧
  fieldNat ((fSnap1 stSl).chain.acctOrEmpty fSrcB) 64 = 5000 ∧
  fieldNat (snap3.chain.acctOrEmpty fSrcB) 64 = 5200 ∧
  InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
  splBalance sPost (vW 5) = splBalance sW (vW 5) + 800 ∧ splBalance sW (vW 7) = 9800 ∧
  splBalance sPost (vW 7) = 9000 ∧
  sPost.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) =
    sW.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) - 800

private theorem fNav0_good : fNav0.Good := ⟨fun _ => by decide +kernel, by decide +kernel, by decide, by decide⟩
private theorem fNav0_act : acctMktStatus fNav0.market ≠ STATUS_RESOLVED := by decide +kernel
private theorem fNav1_act : acctMktStatus fNav1.market ≠ STATUS_RESOLVED := by decide +kernel
private theorem fNav1_ins : acctMktInsurance fNav1.market = 3800 := by decide +kernel
private theorem fChain0_eq : fChain0 = fChainOf 2900 fRecA0Data fRecB0Data 4000 2000 4000 6000 5000 10000 := rfl
private theorem fSnapAfterCancel_chain_eq :
    fSnapAfterCancel.chain = fChainOf 2900 fRecACancData fRecB0Data 4000 2000 4000 6000 5000 10000 := rfl
private theorem fTrack_mod : fTrack.moduleId = fModProg := rfl
private theorem fWorld_prog : concreteTypedWorld.progId = fCoreProg := rfl
private theorem fCancel_ch : fSnapAfterCancel.chain = fChainAfterCancel := rfl

private theorem snap3_wd_bundle {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900)
    {snap3 : Snapshot fTrack} (hNav3 : snap3.nav = fNav1)
    (hSp3 : txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs (fChain3 stSl) fMetasW fSgW)
    (hTx3 : serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
      serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg) :
    let sW := serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg
    let specs := txAccSpecs snap3.chain fMetasW fSgW
    let v := accPtr ACC_MEM_LO specs
    let ixW : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    acctMktStatus snap3.nav.market ≠ STATUS_RESOLVED ∧
    ((specs[0]'(by rw [txAccSpecs_length]
                   decide)).isDup = false) ∧
    ((specs[1]'(by rw [txAccSpecs_length]
                   decide)).isDup = false) ∧
    sW.readU64 (ixW.ptr + 1) = 400 ∧ sW.readU8 (ixW.ptr + 0) = 2 ∧
    sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 0 ∧
    EndToEndPoolHyps 0 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ixW (acctMktInsurance snap3.nav.market) ∧
    wdPayNat sW ixW (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1))
      (acctMktInsurance snap3.nav.market) = 800 ∧ splBalance sW (v 7) = 9800 := by
  have hW := lpA_endToEndHyps hSt
  dsimp only at hW
  have hIns3 : acctMktInsurance snap3.nav.market = 3800 := hNav3.symm ▸ fNav1_ins
  exact ⟨hNav3.symm ▸ fNav1_act, txAccSpecs_nd_of_nodup (metas := fMetasW) (by decide +kernel) 0 (by decide),
    txAccSpecs_nd_of_nodup (metas := fMetasW) (by decide +kernel) 1 (by decide),
    hSp3.symm ▸ hTx3.symm ▸ hW.2.2.2.1, hSp3.symm ▸ hTx3.symm ▸ hW.2.1, hSp3.symm ▸ hTx3.symm ▸ hW.2.2.1,
    hIns3.symm ▸ hSp3.symm ▸ hTx3.symm ▸ hW.1, hIns3.symm ▸ hSp3.symm ▸ hTx3.symm ▸ hW.2.2.2.2.2.2.1,
    hSp3.symm ▸ hTx3.symm ▸ hW.2.2.2.2.2.2.2⟩

/-- Closed compiled multi-user witness 1: LP A Request(400) -> LP B Withdraw(100) -> tick -> LP A Withdraw(400). -/
theorem ins_delayed_exit_multi_user_witness :
    let sR := serializeTxWithCpi fChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler
    ∃ (snap2 snap3 : Snapshot fTrack) (s1 sPost : SvmState),
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧ (fSnap1 0).chain = commitTx fChain0 fMetasR fSgR s1 ∧
      snap3.chain.accts fRecA = (fSnap1 0).chain.accts fRecA ∧ InsLpBExitPost 0 snap2 snap3 sPost := by
  obtain ⟨snap2, snap3, hTr, hSl3, hNav3, hSp3, hTx3, hBnd3, hMutNe, hSh0, hSh1,
      hVlt0, hVlt1, hSrc0, hSrc1⟩ := lpB_and_tick_trace 0
  have hReq := fChain_reqPrep (Or.inl rfl)
  dsimp only at hReq
  rw [← fChain0_eq] at hReq
  have hReqHyps := hReq.1.toReqHyps hReq.2.1
  obtain ⟨hActB, hNd0W, hNd1W, hBurn400, hHopW, hKindW, hEndHyps, hPay800, hVlt9800⟩ :=
    snap3_wd_bundle (Or.inl rfl) hNav3 hSp3 hTx3
  have hMat : (fChain0.slot + (serializeTxWithCpi fChain0 fMetasR fSgR fIxR fModProg
      defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs fChain0 fMetasR fSgR) 0) + InsPoolOff.withdrawDelaySlots)).toNat ≤ snap3.chain.slot.toNat := by
    rw [hReq.2.2.2.2.2.2.2.2, hSl3]
    decide
  have hBurnLe : ((serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8 + 1)).toNat ≤
      ((serializeTxWithCpi fChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0 fMetasR fSgR) + 8 + 1)).toNat := by
    rw [hBurn400, hReq.2.2.2.2.2.2.2.1]
    decide
  have hReqCom := req0_commit_eq
  rw [← fTrack_mod] at hReq hReqHyps hReqCom hMat hBurnLe hHopW hKindW hEndHyps
  rw [← fWorld_prog] at hBurnLe hHopW hKindW hEndHyps
  obtain ⟨s1, sPost, hDispR, hComA, hRecEq, _, hDispW, _, _, _, _, _, _, _, hPayW⟩ :=
    ins_delayed_exit_end_to_end (a := fSnap1 0) (b := snap3) (rInsKey := fRecA)
      (rBufKey := fProtBufRec) (ownerKey := fOwnerA)
      (ixSliceW := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8, 9⟩)
      boundsR0 hReqHyps hReq.2.2.1 hReq.2.2.2.1 hReq.2.2.2.2.1 hReq.2.2.2.2.2.1
      hReq.2.2.2.2.2.2.1 rfl rfl rfl rfl hReqCom hTr fNav0_good fNav0_act hActB (hBnd3 boundsW0)
      (by decide) rfl rfl hNd0W hNd1W hMat hBurnLe hHopW (fun _ => hEndHyps) hKindW
  rw [fTrack_mod] at hDispR hDispW hPayW
  rw [fWorld_prog] at hDispW hPayW
  obtain ⟨payout, hPOutNat, hDestB, hVltB, hMktB⟩ := hPayW (hPay800.symm ▸ by decide)
  have hPOutEq : payout = 800 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOutNat.trans hPay800))
  subst hPOutEq
  exact ⟨snap2, snap3, s1, sPost, hDispR, hComA, hRecEq, hTr, hMutNe, hSh0, hSh1, hVlt0, hVlt1, hSrc0, hSrc1,
    hDispW, hDestB, hVlt9800, hVltB.trans (congrArg (· - 800) hVlt9800), hMktB⟩

/-- Closed compiled multi-user witness 2: Cancel(oldCap=400) -> Request(newCap=800) -> LP B -> tick -> Withdraw(400). -/
theorem ins_cancel_requeue_exit_multi_user_witness :
    let sC0 := serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg defaultCpiHandler
    let sR := serializeTxWithCpi fSnapAfterCancel.chain fMetasR fSgR fIxR fModProg defaultCpiHandler
    ∃ (snap2 snap3 : Snapshot fTrack) (sC s1 sPost : SvmState),
      let oldCap := (sC0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs fChain0Cancel fMetasC fSgC) 0) + InsRecOff.exitCapPayout)).toNat
      let newCap := (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) 1) + InsRecOff.exitCapPayout)).toNat
      InsuranceModule.dispatch ACC_MEM_LO sC0 = .ok () sC ∧
      fSnapAfterCancel.chain = commitTx fChain0Cancel fMetasC fSgC sC ∧
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      (fSnap1 2900).chain = commitTx fSnapAfterCancel.chain fMetasR fSgR s1 ∧
      oldCap = 400 ∧ newCap = 800 ∧ oldCap < newCap ∧ InsLpBExitPost 2900 snap2 snap3 sPost := by
  obtain ⟨snap2, snap3, hTr, hSl3, hNav3, hSp3, hTx3, hBnd3, hMutNe, hSh0, hSh1,
      hVlt0, hVlt1, hSrc0, hSrc1⟩ := lpB_and_tick_trace 2900
  have hCanc := fChain0Cancel_cancelHyps
  have hReq := fChain_reqPrep (Or.inr rfl)
  dsimp only at hCanc hReq
  rw [← fSnapAfterCancel_chain_eq] at hReq
  obtain ⟨hActB, hNd0W, hNd1W, hBurn400, hHopW, hKindW, hEndHyps, hPay800, hVlt9800⟩ :=
    snap3_wd_bundle (Or.inr rfl) hNav3 hSp3 hTx3
  let ixSR : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) + 8, 9⟩
  have hOldCapEq : ((serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg
      defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs fChain0Cancel fMetasC fSgC) 0) + InsRecOff.exitCapPayout)).toNat =
      ((serializeTxWithCpi fSnapAfterCancel.chain fMetasR fSgR fIxR fModProg
        defaultCpiHandler).readU64 (ixSR.ptr + 1)).toNat * 2000 / (fSnap1 2900).nav.insuranceShares := by
    change _ = ((serializeTxWithCpi fSnapAfterCancel.chain fMetasR fSgR fIxR fModProg
      defaultCpiHandler).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) + 8 + 1)).toNat * 2000 / _
    rw [hCanc.2.2.2.2, hReq.2.2.2.2.2.2.2.1]
    decide
  have hNavLe : 2000 ≤ (acctMktInsurance (fSnap1 2900).nav.market).toNat +
      (acctMktInsFronted (fSnap1 2900).nav.market).toNat := by decide +kernel
  have hMat : (fSnapAfterCancel.chain.slot + (serializeTxWithCpi fSnapAfterCancel.chain fMetasR
      fSgR fIxR fModProg defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) 0) + InsPoolOff.withdrawDelaySlots)).toNat ≤
      snap3.chain.slot.toNat := by
    rw [hReq.2.2.2.2.2.2.2.2, hSl3]
    decide
  have hBurnLe : ((serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8 + 1)).toNat ≤
      ((serializeTxWithCpi fSnapAfterCancel.chain fMetasR fSgR fIxR fModProg
        defaultCpiHandler).readU64 (afterAccsPtr ACC_MEM_LO
        (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) + 8 + 1)).toNat := by
    rw [hBurn400, hReq.2.2.2.2.2.2.2.1]
    decide
  have hCancCom := cancel_commit_eq
  have hReqCom := reqC_commit_eq
  have hBndRC := boundsRC
  rw [← fCancel_ch] at hReqCom hBndRC
  rw [← fTrack_mod] at hCanc hCancCom hReq hReqCom hOldCapEq hMat hBurnLe hHopW hKindW hEndHyps
  rw [← fWorld_prog] at hBurnLe hHopW hKindW hEndHyps
  obtain ⟨sC, s1, sPost, hDispC, hComC, hDispR, hComA, _, hDispW, _, _, _, _, hPayW⟩ :=
    ins_cancel_requeue_delayed_exit_end_to_end (snap1 := fSnapAfterCancel)
      (snap1' := fSnapAfterCancel) (a := fSnap1 2900) (b := snap3) (rInsKey := fRecA)
      (rBufKey := fProtBufRec) (ownerKey := fOwnerA) (navOld := 2000)
      (ixSliceC := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) + 8, 1⟩)
      (ixSliceR := ixSR) (ixSliceW := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8, 9⟩)
      boundsC hCanc.1 hCanc.2.1 hCanc.2.2.1 hCanc.2.2.2.1 rfl hCancCom (.refl _)
      fNav0_good hBndRC hReq.1 hReq.2.2.1 hReq.2.2.2.1 hReq.2.2.2.2.1 hReq.2.2.2.2.2.1
      hReq.2.2.2.2.2.2.1 rfl rfl rfl rfl hReqCom hOldCapEq hNavLe hTr fNav0_good fNav0_act hActB
      (hBnd3 boundsW2900) (by decide) rfl rfl hNd0W hNd1W hMat hBurnLe hHopW (fun _ => hEndHyps) hKindW
  rw [fTrack_mod] at hCanc hDispC hDispR hDispW hPayW
  rw [fWorld_prog] at hDispW hPayW
  have hNew800 : (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs fSnapAfterCancel.chain fMetasR fSgR) 1) + InsRecOff.exitCapPayout)).toNat = 800 := by
    have hAc1 : (commitTx fSnapAfterCancel.chain fMetasR fSgR s1).accts fRecA =
        some (wAcct fRecA fModProg (fRecAReqData 2900)) := by
      rw [← hComA]
      unfold fSnap1 fChain1 fChainOf fAcctsOf
      simp only [List.find?_cons, wAcct, show (fMktKey == fRecA) = false by decide +kernel,
        show (fInsPool == fRecA) = false by decide +kernel, show (fBufPool == fRecA) = false by decide +kernel,
        show (fDexKey == fRecA) = false by decide +kernel, beq_self_eq_true]
    have hOff : InsRecOff.exitCapPayout.toNat = 120 := by decide
    have hRd := commitTx_slot_readU64 fSnapAfterCancel.chain fMetasR fSgR s1 (j := 1) (by decide) rfl
      (txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) 1 (by decide)) (by decide +kernel) hAc1
      InsRecOff.exitCapPayout.toNat
      (by have hSz : (fRecAReqData 2900).size = 136 := (fRecAReq_fields (Or.inr rfl)).1
          dsimp only [wAcct]
          omega)
      (by have h2 := hReq.1.layRec.2
          have hSz : InsRecOff.size.toNat = 136 := by decide
          omega)
    exact congrArg UInt64.toNat (hRd.symm.trans (fRecAReq_fields (Or.inr rfl)).2.2.2.2.2.2.2)
  obtain ⟨payout, hPOutNat, hDestB, hVltB, hMktB⟩ := hPayW (hPay800.symm ▸ by decide)
  have hPOutEq : payout = 800 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOutNat.trans hPay800))
  subst hPOutEq
  have hOld400 : ((serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg
      defaultCpiHandler).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs fChain0Cancel fMetasC fSgC) 0) + InsRecOff.exitCapPayout)).toNat = 400 :=
    congrArg UInt64.toNat hCanc.2.2.2.2
  exact ⟨snap2, snap3, sC, s1, sPost, hDispC, hComC, hDispR, hComA, hOld400, hNew800, by omega, hTr,
    hMutNe, hSh0, hSh1, hVlt0, hVlt1, hSrc0, hSrc1, hDispW, hDestB, hVlt9800,
    hVltB.trans (congrArg (· - 800) hVlt9800), hMktB⟩

end Percolator.Verify.AbstractInsDelayedExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedExitWitness."
