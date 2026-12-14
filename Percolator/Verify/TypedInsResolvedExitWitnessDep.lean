import Percolator.Verify.TypedInsResolvedExitWitnessDepPost
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2: Linked LP B `InsuranceModule.dispatch` Op 1 (`Deposit(1000)`, Issue #163)

Completes ONE linked `InsuranceModule.dispatch` Op 1 (`Deposit(1000)`) execution on
`serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg` via
`calleeLinkedCpiHandler_callee_succeeds`, `sysInvokeSignedC`, and `commitTx = rChain2`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Input
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepSetup
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongr
open Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun
open Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost
open Percolator.Verify.TypedInsResolvedExitWitnessDepPost
open Percolator.Verify.TypedAuthenticModuleDepositStage

private def s2ValidSlotBool (s : SvmState) (p : Ptr) (sc : SerializedAccSpec) : Bool :=
  (s.readU8 p == ABI.nonDupMarker) &&
  (s.readU8 (p + ABI.accIsSignerOffset) == sc.isSigner) &&
  (s.readU8 (p + ABI.accIsWritableOffset) == sc.isWritable) &&
  (s.readU8 (p + ABI.accIsExecutableOffset) == sc.isExecutable) &&
  (readPubkey s (AccountView.keyPtr p) == sc.key) &&
  (readPubkey s (AccountView.ownerPtr p) == sc.owner) &&
  (s.readU64 (p + ABI.accLamportsOffset) == sc.lamports) &&
  (s.readU64 (p + ABI.accDataLenOffset) == sc.dataLen) &&
  decide (sc.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)

private theorem dispatch_eq_depositK0 {s : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hP : parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s)
    (hL1 : ix.len ≥ 1) (hOp1 : s.readU8 (ix.ptr + 0) = 1) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (AccountView.dataPtr acc0 + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleDeposit peekPoolKind
  have hNe0 : ((1 : UInt8) == 0) = false := rfl
  have hEq1 : ((1 : UInt8) == 1) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp1, hNe0, hEq1, Bool.false_eq_true, AccountView.dataLen,
    rawLoadU64, decide_eq_true hGe1, decide_eq_true hSz0, Bool.and_self, hK0]

private theorem s2_dispatch_to_depositK :
    InsuranceModule.dispatch ACC_MEM_LO s2Fast = handleDepositK 0 ACC_MEM_LO s2Fast := by
  have hAllSlots : (List.finRange 10).all (fun j : Fin 10 =>
      s2ValidSlotBool s2Fast (accPtr ACC_MEM_LO s2Specs j.val)
        (s2Specs[j.val]'(by
          have : s2Specs.length = 10 := rfl
          omega))) = true := by decide +kernel
  have hVal : ValidSerializedInput s2Fast ACC_MEM_LO s2Specs 17 := by
    refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
    intro k hk
    have hL : s2Specs.length = 10 := rfl
    have hk10 : k < 10 := hL ▸ hk
    have hB := List.all_eq_true.mp hAllSlots ⟨k, hk10⟩ (List.mem_finRange _)
    unfold s2ValidSlotBool at hB
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
    have hNd : (s2Specs[k]'hk).isDup = false := by
      have hAllNd : s2Specs.all (fun x => !x.isDup) = true := by decide
      have hMem := List.all_eq_true.mp hAllNd (s2Specs[k]'hk) (List.getElem_mem hk)
      simpa using hMem
    unfold ValidAccSlot
    simp only [hNd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hB.1.1.1.1.1.1.1.1, hB.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.2,
      hB.1.1.1.1.1.2, hB.1.1.1.1.2, hB.1.1.1.2, hB.1.1.2, hB.1.2, hB.2⟩
  have hF : s2Fast.readU8 (afterAccsPtr ACC_MEM_LO s2Specs + 8 + 0) = 1 ∧
      s2Fast.readU64 (accPtr ACC_MEM_LO s2Specs 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      s2Fast.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO s2Specs 0) + InsPoolOff.poolKind) = 0 := by
    decide +kernel
  exact dispatch_eq_depositK0 hVal.parseIxOnly_valid (by decide) hF.1 (by decide) hF.2.1 hF.2.2

private theorem and2 {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem s2_sysInvoke_ok :
    ∃ sPre sAfter,
      s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre ∧
      sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sAfter ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sAfter.mem a = s2AfterFast a) := by
  obtain ⟨sPre, hPre, hDec, hMetas, hIx, hAcc, hBl, hTx, hHnd, hLnk, _, _⟩ := s2_preProg_spec
  obtain ⟨u, hCore, hV, hT, hI, hS, hD, hM, hDiff⟩ := s2Core_dispatch_ok
  have hUAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = s2CorePostCs.mem a :=
    s2Core_post_mem_eq hV hT hI hS hD hM
  have hChk := s2_post_check
  unfold s2PostCheck at hChk
  dsimp only at hChk
  have ⟨h13, _⟩ := and2 hChk
  have ⟨h12, _⟩ := and2 h13
  have ⟨h11, hL5b⟩ := and2 h12
  have ⟨h10, hL3b⟩ := and2 h11
  have ⟨h9, hL1b⟩ := and2 h10
  have ⟨h8, hL0b⟩ := and2 h9
  have ⟨h7, hLen⟩ := and2 h8
  have ⟨h6, hIncb⟩ := and2 h7
  have ⟨h5, hWbk⟩ := and2 h6
  have ⟨h4, hLnkF⟩ := and2 h5
  have ⟨h3, hInfosOk⟩ := and2 h4
  have ⟨h2, hPrivF⟩ := and2 h3
  have ⟨hBadB, hProgB⟩ := and2 h2
  have hBad : (s2Buf == 0 || ((7 : UInt64) != 0 && s2Infos == 0) || (7 : UInt64) > 255) = false := by
    decide
  have hInc := beq_iff_eq.mp hIncb
  have ⟨hCgProg, hCgBytes, hCgPriv, hCgMar, hCgPropAcc, hCgWbk, hCgInc, hCgLen, hCgWin⟩ :=
    s2_cpi_mem_congr hMetas hIx hAcc u
  have hPf := s2_prop_eq_fast u hUAcc
  have hWin := s2_windows_eq_fixed (beq_iff_eq.mp hL0b) (beq_iff_eq.mp hL1b)
    (beq_iff_eq.mp hL3b) (beq_iff_eq.mp hL5b)
  have hHandler : sPre.cpiHandler sPre.mem s2InvLit =
      (0, commitCpiCalleeWritable sPre.mem s2InvLit u) := by
    rw [hHnd]
    exact calleeLinkedCpiHandler_callee_succeeds fCoreProg (calleeEntryOfProgram Core.dispatch)
      defaultCpiHandler sPre.mem s2InvLit s2CoreCs u
      (hCgProg.mpr ((isProgInvBool_eq_true_iff _ _ _).mp hProgB))
      (hCgPriv.trans hPrivF) (hCgMar.trans s2_marshal_flat)
      ((calleeEntryOfProgram_ok0_iff Core.dispatch s2CoreCs u).mpr hCore) hDiff
  have hMode : cpiModeOf sPre s2InvLit = .committed := by
    unfold cpiModeOf
    rw [hLnk, hCgBytes, hLnkF]
    rfl
  have hSys : ∃ sAfter, sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sAfter ∧
      ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sAfter.mem a = s2AfterFast a := by
    unfold sysInvokeSignedC
    simp only [hBad, Bool.false_eq_true, ↓reduceIte]
    rw [hDec]
    have hBlF : sPre.cpiBaselineMem.isSome = false := by simp [hBl]
    have hH : sPre.14 sPre.mem s2InvLit = (0, commitCpiCalleeWritable sPre.mem s2InvLit u) := hHandler
    have hMax : ((0 : UInt64) + 0 < 0 || (0 : UInt64) + 0 > MAX_TX_DATA_ALLOC) = false := by decide
    simp only [hH, hCgPriv, hPrivF, hInfosOk, hBlF, hMode, hCgWbk, hPf, hWbk,
      hCgInc, hInc, hCgLen, hLen, hTx, Bool.not_true, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, bne_self_eq_false, hMax, ↓reduceIte]
    refine ⟨_, rfl, fun a ha => ?_⟩
    dsimp only [s2AfterFast]
    rw [hCgWin, hPf, hWin]
    split
    · rw [hCgPropAcc a ha, hPf]
    · exact hAcc a ha
  obtain ⟨sAfter, hSysEq, hAfterAcc⟩ := hSys
  exact ⟨sPre, sAfter, hPre, hSysEq, hAfterAcc⟩

private theorem s2_ro_eq (k : Pubkey) (hw : metaIsWritable rMetasDep k = false) :
    rChain1.accts k = rChain2.accts k :=
  rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inl rfl)
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inl rfl)
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
    (Or.inl rfl) (Or.inl rfl)

private theorem s2_handleDepositK_eq :
    handleDepositK 0 ACC_MEM_LO =
      (s2PreProg >>= fun x =>
        sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc =>
        SolanaM.require (rc == 0) rc >>= fun _ =>
        log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  funext s
  rw [handleDepositK_eq_stages]
  simp only [s2PreProg, s2_cpiDep_eq_setup, bind_assoc, pure_bind]

private theorem dispatch_from_pre_gen {s sPre sAfter : SvmState}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s)
    (hPre : s2PreProg s = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre)
    (hSys : sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sAfter) :
    InsuranceModule.dispatch ACC_MEM_LO s =
      sysLog64 EVT_INS_DEPOSIT 1000 1000 4000 3000 sAfter := by
  rw [hOp, congrFun s2_handleDepositK_eq s]
  simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true,
    ↓reduceIte, SolanaM.pure, log64]

private theorem s2_dispatch_fast :
    ∃ s2, InsuranceModule.dispatch ACC_MEM_LO s2Fast = .ok () s2 ∧
      ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → s2.mem a = s2AfterFast a := by
  obtain ⟨sPre, sAfter, hPre, hSysEq, hAfterAcc⟩ := s2_sysInvoke_ok
  have hD := dispatch_from_pre_gen s2_dispatch_to_depositK hPre hSysEq
  unfold sysLog64 at hD
  exact ⟨_, hD, hAfterAcc⟩

/-- Stage 2: ONE complete linked LP B `InsuranceModule.dispatch` Op 1 (`Deposit(1000)`) execution
    with committed Core Op 8 -> SPL `TransferChecked(1000)` writeback and full `commitTx = rChain2`. -/
theorem stage2_lpB_deposit :
    ∃ s2,
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
      commitTx rChain1 rMetasDep rSgDep s2 = rChain2 := by
  obtain ⟨s2, hD2, hM2⟩ := s2_dispatch_fast
  have hChk := s2_post_check
  unfold s2PostCheck at hChk
  dsimp only at hChk
  have ⟨h13, hCmt⟩ := and2 hChk
  have ⟨_, hSpAll⟩ := and2 h13
  refine ⟨s2, s2_fast_eq.symm ▸ hD2, commitTx_eq_target rfl ?_ s2_ro_eq⟩
  intro k hw
  have hMemK : k ∈ s2Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
  have hCmtEq : commitTx rChain1 rMetasDep rSgDep s2 =
      commitTx rChain1 rMetasDep rSgDep { s2Fast with mem := s2AfterFast } :=
    commitTx_eq_of_acc hM2 fun i hi =>
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp hSpAll i (List.mem_range.mpr hi))
  rw [hCmtEq]
  exact optAcctEqb_eq (List.all_eq_true.mp hCmt k hMemK)

#print axioms stage2_lpB_deposit

end Percolator.Verify.TypedInsResolvedExitWitnessDep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDep."
