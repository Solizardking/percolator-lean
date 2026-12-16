import Percolator.Core.Dispatch
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto
/-!
Slot-1 market preservation across SPL transfer CPIs (`tokenTransferChecked` and
`tokenTransferCheckedSigned`) on any `ValidSerializedInput` state (including marshaled CPI callees).
-/
namespace Percolator.Verify.AbstractAuthenticCorePoolFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.FrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
/-- Key geometric bounds of a non-duplicate serialized account slot. -/
theorem nonDup_slot_bounds {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    let a := accPtr ACC_MEM_LO specs k
    let dl := cs.readU64 (a + ABI.accDataLenOffset)
    STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
    dl = (specs[k]'hk).dataLen ∧ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    a.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + (specs[k]'hk).stride.toNat ∧
    a.toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNoW := hv.noWrap
  have hSl := hv.slotsValid k hk
  simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hStr := accStride_bounds (specs[k]'hk).dataLen hSl.2.2.2.2.2.2.2.2
  have hStrEq : (specs[k]'hk).stride = ((specs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have hDlEq := hSl.2.2.2.2.2.2.2.1
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  dsimp only
  rw [← hStrEq] at hStr
  rw [hDlEq]
  exact ⟨by decide, by omega, rfl, by omega, by omega, by omega⟩
/-- Distinct slots in `ValidSerializedInput` have disjoint stride spans. -/
theorem slot_disj_other {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {i j : Nat}
    (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j) :
    (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'hi).stride.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
    (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat ≤ (accPtr ACC_MEM_LO specs i).toNat :=
  hv.slots_disjoint hi hj hne
private theorem info_slot_avoids {cs s s0 s1 sF : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    {j : Fin 7} (hj : j.val ≠ 1) {p : Ptr} (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hW : CPI.writeAccountInfo p (accPtr ACC_MEM_LO specs j.val) s0 = .ok () s1)
    (hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = s.mem x)
    (hDl : s.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) = (specs[j.val]'(by omega)).dataLen)
    (hKeep : ∀ y : Ptr, p.toNat ≤ y.toNat → y.toNat < p.toNat + 40 → sF.mem y = s1.mem y)
    {x : Ptr} (hx : inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x) {P : Prop} :
    let info : CpiAccountInfo := ⟨p, memReadU64 sF.mem p, memReadU64 sF.mem (p + 8),
      memReadU64 sF.mem (p + 16), memReadU64 sF.mem (p + 24), memReadU64 sF.mem (p + 32),
      sF.mem (p + 48) != 0, sF.mem (p + 49) != 0⟩
    ¬ (x - info.lamportsPtr < 8) ∧ (P ∨
    (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
     ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧
     ¬ (x - (info.lamportsPtr + 8) < 8) ∧
     ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE))) := by
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hjb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
  have hD := slot_disj_other hv (i := 1) (j := j.val) (by omega) (by omega) hj.symm
  have sp := writeAccountInfo_ok_spec p (accPtr ACC_MEM_LO specs j.val) s0 s1 (by omega) hW
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 40) : memReadU64 sF.mem (p + c) = s1.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun y ⟨hy1, hy2⟩ => hKeep y (by omega) (by omega)
  have hA80 : (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO specs j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hDl0 := (readU64_eq_of_memEqRange (by omega) fun y hy =>
    hAbv y (Nat.le_trans (by omega) hy.1)).trans (hDl.trans hjb.2.2.1.symm)
  unfold inSpanNat at hx
  rw [(eqW 8 (by decide)).trans sp.2.2.2.2.2.1, (eqW 32 (by decide)).trans sp.2.2.2.2.2.2.2.2.1,
    (eqW 24 (by decide)).trans sp.2.2.2.2.2.2.2.1, (eqW 16 (by decide)).trans (sp.2.2.2.2.2.2.1.trans hDl0)]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add,
    AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset, ABI.accOwnerOffset, ABI.accDataOffset,
    UInt64.reduceToNat]
  omega
private theorem mirrorTransfer_slot1 {cs s sMid s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDlS : ∀ k : Fin 7, k.val ≠ 1 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hFMid : MemStackOr s sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {tok accs4 amount signersPtr : UInt64} {dec : UInt8}
    {j0 j1 j2 j3 : Fin 7} (hj0 : j0.val ≠ 1) (hj1 : j1.val ≠ 1) (hj2 : j2.val ≠ 1) (hj3 : j3.val ≠ 1)
    (hE0 : sMid.readU64 (accs4 + 0) = accPtr ACC_MEM_LO specs j0.val)
    (hE1 : sMid.readU64 (accs4 + 8) = accPtr ACC_MEM_LO specs j1.val)
    (hE2 : sMid.readU64 (accs4 + 16) = accPtr ACC_MEM_LO specs j2.val)
    (hE3 : sMid.readU64 (accs4 + 24) = accPtr ACC_MEM_LO specs j3.val)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount dec signersPtr sMid = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = s.mem x := by
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hAbv (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) :
      ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
    (hF x fun h => h.elim (fun hlo => by omega) id).trans (hFMid x fun h => h.elim (fun hlo => by omega) id)
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_1 hwriteAccountInfo_2 hwriteAccountInfo_3
  have hEq1 : buf + 104 + 56 = buf + 160 := by simp only [u64_add_assoc, UInt64.reduceAdd]
  have hEq2 : buf + 104 + 56 + 56 = buf + 216 := by simp only [u64_add_assoc, UInt64.reduceAdd]
  have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 272 := by simp only [u64_add_assoc, UInt64.reduceAdd]
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 160).toNat = buf.toNat + 160 := hNoW 160 (by decide)
  have hP2 : (buf + 216).toNat = buf.toNat + 216 := hNoW 216 (by decide)
  have hP3 : (buf + 272).toNat = buf.toNat + 272 := hNoW 272 (by decide)
  have k13 := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction).2.2.2.2.2.2.2.2.2
  have k12 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).2.2.2.2.2.2.2.2.2.2.2
  have k11 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2).2.2.2.2.2.2.2.2.2.2.2
  have k10 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).2.2.2.2.2.2.2.2.2.2.2
  unfold inSpanNat at k13 k12 k11 k10
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hreq
  intro x hx
  have hSys := sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ sMid₁₃ s' rc hcpi x (by
    dsimp only
    intro info hMem _
    simp only [decodeCpiInvocation, UInt64.reduceToNat, decodeCpiInfos, List.mem_cons, List.not_mem_nil,
      or_false] at hMem
    rw [hEq3, hEq2, hEq1] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact info_slot_avoids hv hLen hNd hj0 (by omega) (hE0 ▸ hwriteAccountInfo)
        (hAbv sMid₈ (by svm_frame_close)) (hDlS j0 hj0) (fun y _ _ =>
        (k13 y (by omega)).trans ((k12 y (by omega)).trans ((k11 y (by omega)).trans (k10 y (by omega))))) hx
    · exact info_slot_avoids hv hLen hNd hj1 (by omega) (hE1 ▸ hwriteAccountInfo_1)
        (hAbv sMid₉ (by svm_frame_close)) (hDlS j1 hj1) (fun y _ _ =>
        (k13 y (by omega)).trans ((k12 y (by omega)).trans (k11 y (by omega)))) hx
    · exact info_slot_avoids hv hLen hNd hj2 (by omega) (hE2 ▸ hwriteAccountInfo_2)
        (hAbv sMid₁₀ (by svm_frame_close)) (hDlS j2 hj2) (fun y _ _ => (k13 y (by omega)).trans (k12 y (by omega))) hx
    · exact info_slot_avoids hv hLen hNd hj3 (by omega) (hE3 ▸ hwriteAccountInfo_3)
        (hAbv sMid₁₁ (by svm_frame_close)) (hDlS j3 hj3) (fun y _ _ => k13 y (by omega)) hx)
  exact hSys.trans (hAbv sMid₁₃ (by svm_frame_close) x (Nat.le_trans h1.2.1 hx.1))
/-- Unsigned `CPI.tokenTransferChecked` on non-market slots preserves every byte of slot 1. -/
theorem tokenTransferChecked_preserves_slot1 {cs s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    {jSrc jMint jDst jAuth : Fin 7} (hS : jSrc.val ≠ 1) (hM : jMint.val ≠ 1)
    (hD : jDst.val ≠ 1) (hA : jAuth.val ≠ 1) {tok amount : UInt64} {dec : UInt8}
    (hSp : 376 ≤ cs.stackSp.toNat ∧ cs.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferChecked tok (accPtr ACC_MEM_LO specs jSrc.val)
      (accPtr ACC_MEM_LO specs jMint.val) (accPtr ACC_MEM_LO specs jDst.val)
      (accPtr ACC_MEM_LO specs jAuth.val) amount dec cs = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = cs.mem x := by
  unfold CPI.tokenTransferChecked at hRun
  svm_symexec hRun 5
  obtain ⟨hS1, hS2⟩ := hstack
  exact mirrorTransfer_slot1 hv hLen hNd
    (fun k _ => (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1) (by svm_frame_close)
    ⟨by omega, by omega⟩ hS hM hD hA (by svm_frame_close) (by svm_frame_close)
    (by svm_frame_close) (by svm_frame_close) hRun
/-- PDA-signed `CPI.tokenTransferCheckedSigned` on non-market slots preserves every byte of slot 1. -/
theorem tokenTransferCheckedSigned_preserves_slot1 {cs s s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDlS : ∀ k : Fin 7, k.val ≠ 1 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    {jSrc jMint jDst jAuth : Fin 7} (hS : jSrc.val ≠ 1) (hM : jMint.val ≠ 1)
    (hD : jDst.val ≠ 1) (hA : jAuth.val ≠ 1) {tok amount keySeedPtr : UInt64} {dec bump : UInt8} {tagU32 : UInt32}
    (hSp : 448 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferCheckedSigned tok (accPtr ACC_MEM_LO specs jSrc.val)
      (accPtr ACC_MEM_LO specs jMint.val) (accPtr ACC_MEM_LO specs jDst.val)
      (accPtr ACC_MEM_LO specs jAuth.val) amount dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = s.mem x := by
  unfold CPI.tokenTransferCheckedSigned at hRun
  svm_symexec hRun 15
  obtain ⟨hS1, hS2⟩ := hstack
  exact mirrorTransfer_slot1 hv hLen hNd hDlS (by svm_frame_close)
    ⟨by omega, by omega⟩ hS hM hD hA (by svm_frame_close) (by svm_frame_close)
    (by svm_frame_close) (by svm_frame_close) hRun
end Percolator.Verify.AbstractAuthenticCorePoolFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCorePoolFrame."
