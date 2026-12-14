import Percolator.Verify.TypedVaultQueueCpiWdVm
import Percolator.Verify.TypedVaultQueueCpiWdTrail
import Percolator.Verify.TypedVaultLpMode1Pres
import Percolator.Verify.TypedLiqId
import LeanSVM.Verify.Hygiene

/-!
Slot-7 keeper portfolio VM postcondition for compiled Core Op 12 (`handleLiquidate`, `mode = 1`,
quantity at byte offset 2) on any `ValidSerializedInput cs ACC_MEM_LO specs 10` state with
`cs.stackSp = STACK_MEM_HI`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedVaultLpMode1Pres

private theorem sub_not_lt_of_disj {x p w : UInt64} (hp : p.toNat + w.toNat < 2 ^ 64)
    (hd : p.toNat + w.toNat ≤ x.toNat ∨ x.toNat < p.toNat) : ¬ (x - p < w) := by
  intro hlt
  have hx := x.toNat_lt
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  by_cases hle : p.toNat ≤ x.toNat
  · have hs := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hle)
    omega
  · have hs : (x - p).toNat = 2 ^ 64 - p.toNat + x.toNat := by
      rw [UInt64.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    omega

private theorem info_slot_below6 {cs s0 s1 sF : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    {j : Fin 7} (hj : j.val < 6) {p : Ptr} (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hW : CPI.writeAccountInfo p (accPtr ACC_MEM_LO specs j.val) s0 = .ok () s1)
    (hDl0 : s0.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
      (specs[j.val]'(by omega)).dataLen)
    (hKeep : ∀ y, inSpanNat p 40 y → sF.mem y = s1.mem y)
    {x : Ptr} (hx : (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat) :
    let info : CpiAccountInfo :=
      ⟨p, memReadU64 sF.mem p, memReadU64 sF.mem (p + 8), memReadU64 sF.mem (p + 16),
       memReadU64 sF.mem (p + 24), memReadU64 sF.mem (p + 32),
       sF.mem (p + 48) != 0, sF.mem (p + 49) != 0⟩
    ¬ (x - info.lamportsPtr < 8) ∧
    (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
     ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧
     ¬ (x - (info.lamportsPtr + 8) < 8) ∧
     ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)) := by
  have hjb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
  have h6b := nonDup_slot_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
  dsimp only at hjb h6b
  have hLt6 : (accPtr ACC_MEM_LO specs j.val).toNat + (specs[j.val]'(by omega)).stride.toNat ≤
      (accPtr ACC_MEM_LO specs 6).toNat := by
    have hDisj := slot_disj_other hv (i := j.val) (j := 6) (by omega) (by omega) (by omega)
    have hMono := TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by omega : j.val < 6) (by omega)
    omega
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpInfo := writeAccountInfo_ok_spec p (accPtr ACC_MEM_LO specs j.val) s0 s1 (by omega) hW
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 40) : memReadU64 sF.mem (p + c) = s1.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    refine (memReadU64_eq_readU64 sF (p + c)).trans (readU64_eq_of_memEqRange (by omega) fun y hy => ?_)
    unfold inSpan at hy
    exact hKeep y ⟨by omega, by omega⟩
  have hLPN : (memReadU64 sF.mem (p + 8)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 72 := by
    rw [(eqW 8 (by decide)).trans hSpInfo.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h72]
  have hOPN : (memReadU64 sF.mem (p + 32)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 40 := by
    rw [(eqW 32 (by decide)).trans hSpInfo.2.2.2.2.2.2.2.2.1, AccountView.ownerPtr,
      u64_add_toNat_noWrap (by omega), h40]
  have hL8N : (memReadU64 sF.mem (p + 8) + 8).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLPN, h8]
  have hDPN : (memReadU64 sF.mem (p + 24)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 88 := by
    rw [(eqW 24 (by decide)).trans hSpInfo.2.2.2.2.2.2.2.1, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hI16N : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hDLN : (memReadU64 sF.mem (p + 16)).toNat =
      (cs.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset)).toNat := by
    rw [(eqW 16 (by decide)).trans (hSpInfo.2.2.2.2.2.2.1.trans hDl0), hjb.2.2.1]
  have hSum : (memReadU64 sF.mem (p + 16) + MAX_PERMITTED_DATA_INCREASE).toNat =
      (memReadU64 sF.mem (p + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by omega)
  dsimp only
  refine ⟨sub_not_lt_of_disj (by omega) (by omega), UInt64.le_iff_toNat_le.mpr (by omega),
    sub_not_lt_of_disj (by omega) (by omega), sub_not_lt_of_disj (by omega) (by omega),
    sub_not_lt_of_disj (by omega) (by omega), sub_not_lt_of_disj (by omega) (by omega)⟩

private theorem read_slot_dataLen {cs s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) (j : Fin 7) :
    u.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
      s.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) := by
  have hb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hnw' : (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
    omega
  exact readU64_eq_of_mem_eq_outside (W := fun y => y.toNat < ACC_MEM_LO.toNat) hnw'
    (fun y hy => hAbv y (Nat.le_of_not_lt hy)) (fun y hy => by
      have h1 := hy.1
      rw [u64_add_toNat_noWrap (by omega), h80] at h1
      omega)

private theorem sysInvokeSignedC_sp_eq {a b c d e rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC a b c d e s = .ok rc t) : t.stackSp = s.stackSp := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                rfl

private theorem writeMeta_sp_eq {p : Ptr} {a : AccountView} {w sg : UInt8} {s t : SvmState}
    (h : CPI.writeMeta p a w sg s = .ok () t) : t.stackSp = s.stackSp := by
  unfold CPI.writeMeta at h
  svm_symexec h
  exact UInt64.toNat_inj.mp (by have := hstack.1
                                have := hstack.2
                                omega)

private theorem mirrorTransfer_above6 {cs s sMid s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDlS : ∀ k : Fin 7, k.val < 6 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hFMid : MemStackOr s sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {tok accs4 amount signersPtr : UInt64} {dec : UInt8}
    (hE0 : sMid.readU64 (accs4 + 0) = accPtr ACC_MEM_LO specs 5)
    (hE1 : sMid.readU64 (accs4 + 8) = accPtr ACC_MEM_LO specs 4)
    (hE2 : sMid.readU64 (accs4 + 16) = accPtr ACC_MEM_LO specs 3)
    (hE3 : sMid.readU64 (accs4 + 24) = accPtr ACC_MEM_LO specs 5)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount dec signersPtr sMid = .ok () s') :
    (∀ x : Ptr, (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    StackStep sMid s' 344 := by
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  have hB6 := nonDup_slot_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := hB6.1
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlloc : buf.toNat + 344 ≤ sMid.stackSp.toNat := by
    have := hstack.1
    have := hstack.2
    omega
  have hAbv (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) :
      ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
    (hF x fun h => h.elim (fun hlo => by omega) id).trans (hFMid x fun h => h.elim (fun hlo => by omega) id)
  have hDl (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) (j : Fin 7) (hj : j.val < 6) :=
    (read_slot_dataLen hv hLen hNd (hAbv u hF) j).trans (hDlS j hj)
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 104 + 56).toNat = buf.toNat + 160 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 160 (by decide))
  have hEq2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
    rw [hEq2, u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hP2 : (buf + 104 + 112).toNat = buf.toNat + 216 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 216 (by decide))
  have hP3 : (buf + 104 + 168).toNat = buf.toNat + 272 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 272 (by decide))
  have hS10 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).2.2.2.2.2.2.2.2.2.2.2
  have hS11 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2).2.2.2.2.2.2.2.2.2.2.2
  have hS12 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).2.2.2.2.2.2.2.2.2.2.2
  have hS13 := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction).2.2.2.2.2.2.2.2.2
  have hD (a b n m : Nat) (p q : Ptr) (hp : p.toNat = buf.toNat + a) (hq : q.toNat = buf.toNat + b)
      (hsep : a + n ≤ b ∨ b + m ≤ a) {y : Ptr} (hy : inSpanNat p n y) : ¬ inSpanNat q m y := by
    unfold inSpanNat at hy ⊢
    omega
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hreq
  refine ⟨fun x hx => ?_, ?_⟩
  · have hSys := sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ sMid₁₃ s' rc hcpi x (by
      dsimp only
      intro info hMem _
      dsimp only [decodeCpiInvocation] at hMem
      rw [show (4 : UInt64).toNat = 4 from rfl] at hMem
      simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · have h := info_slot_below6 hv hLen hNd (j := ⟨5, by decide⟩) (by decide) (by omega)
          (hE0 ▸ hwriteAccountInfo) (hDl sMid₈ (by svm_frame_close) ⟨5, by decide⟩ (by decide))
          (fun y hy =>
          (hS13 y (hD 104 0 40 40 _ _ hP0 (by omega) (Or.inr (by omega)) hy)).trans
          ((hS12 y (hD 104 272 40 51 _ _ hP0 hP3 (Or.inl (by omega)) hy)).trans
          ((hS11 y (hD 104 216 40 51 _ _ hP0 hP2 (Or.inl (by omega)) hy)).trans
          (hS10 y (hD 104 160 40 51 _ _ hP0 hP1 (Or.inl (by omega)) hy))))) hx
        exact ⟨h.1, Or.inr h.2⟩
      · have h := info_slot_below6 hv hLen hNd (j := ⟨4, by decide⟩) (by decide) (by omega)
          (hE1 ▸ hwriteAccountInfo_1) (hDl sMid₉ (by svm_frame_close) ⟨4, by decide⟩ (by decide))
          (fun y hy =>
          (hS13 y (hD 160 0 40 40 _ _ hP1 (by omega) (Or.inr (by omega)) hy)).trans
          ((hS12 y (hD 160 272 40 51 _ _ hP1 hP3 (Or.inl (by omega)) hy)).trans
          (hS11 y (hD 160 216 40 51 _ _ hP1 hP2 (Or.inl (by omega)) hy)))) hx
        exact ⟨h.1, Or.inr h.2⟩
      · rw [hEq2]
        have h := info_slot_below6 hv hLen hNd (j := ⟨3, by decide⟩) (by decide) (by omega)
          (hE2 ▸ hwriteAccountInfo_2) (hDl sMid₁₀ (by svm_frame_close) ⟨3, by decide⟩ (by decide))
          (fun y hy =>
          (hS13 y (hD 216 0 40 40 _ _ hP2 (by omega) (Or.inr (by omega)) hy)).trans
          (hS12 y (hD 216 272 40 51 _ _ hP2 hP3 (Or.inl (by omega)) hy))) hx
        exact ⟨h.1, Or.inr h.2⟩
      · rw [hEq3]
        have h := info_slot_below6 hv hLen hNd (j := ⟨5, by decide⟩) (by decide) (by omega)
          (hE3 ▸ hwriteAccountInfo_3) (hDl sMid₁₁ (by svm_frame_close) ⟨5, by decide⟩ (by decide))
          (fun y hy =>
          hS13 y (hD 272 0 40 40 _ _ hP3 (by omega) (Or.inr (by omega)) hy)) hx
        exact ⟨h.1, Or.inr h.2⟩)
    exact hSys.trans (hAbv sMid₁₃ (by svm_frame_close) x (by omega))
  · have hCpiSp : s'.stackSp = sMid₁₃.stackSp := sysInvokeSignedC_sp_eq hcpi
    have hSp13 : sMid₁₃.stackSp = sMid₄.stackSp := by
      calc sMid₁₃.stackSp = sMid₁₂.stackSp := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction).1
        _ = sMid₁₁.stackSp := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).1
        _ = sMid₁₀.stackSp := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2).1
        _ = sMid₉.stackSp := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).1
        _ = sMid₈.stackSp := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo).1
        _ = sMid₇.stackSp := writeMeta_sp_eq hwriteMeta_3
        _ = sMid₆.stackSp := writeMeta_sp_eq hwriteMeta_2
        _ = sMid₅.stackSp := writeMeta_sp_eq hwriteMeta_1
        _ = sMid₄.stackSp := writeMeta_sp_eq hwriteMeta
    unfold StackStep
    rw [hCpiSp, hSp13]
    exact ⟨by have := hstack.1
              omega, hstack.2⟩

theorem tokenTransferSigned_preserves_above6 {cs s s' : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDl : ∀ k : Fin 7, k.val < 6 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    {tok amount keySeedPtr : UInt64} {dec bump : UInt8} {tagU32 : UInt32}
    (hSp : 448 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferCheckedSigned tok (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3)
      (accPtr ACC_MEM_LO specs 5) amount dec tagU32 keySeedPtr bump s = .ok () s') :
    (∀ x : Ptr, (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    StackStep s s' 448 := by
  unfold CPI.tokenTransferCheckedSigned at hRun
  svm_symexec hRun 15
  have hS1 := hstack.1
  have hS2 := hstack.2
  have hM := mirrorTransfer_above6 hv hLen hNd hDl (by svm_frame_close) ⟨by omega, by omega⟩
    (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) hRun
  exact ⟨hM.1, (hstack.trans hM.2).mono (by omega)⟩

#print axioms tokenTransferSigned_preserves_above6

end Percolator.Verify.TypedVaultQueueCpiLiqVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqVm."
