import Percolator.Verify.TypedInsResolvedExitWitnessDepCongrA
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 CPI Memory Congruence Part B (Writeback & Master Bundle, Issue #163)

Transports `commitCpiCalleeWritable`, `cpiCommittedWritebackOk`, `cpiTotalDataIncrease`,
`cpiDataLensValid`, and `cpiWriteWindowOf` between `m` and `s2FlatMem` for `s2InvLit`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCongr

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrA

private theorem commitOne_preserves_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    (u : SvmState) (slotPtr : Ptr) {info : CpiAccountInfo} (hI : info ∈ s2InvLit.infos)
    {c1 c2 : Ptr → UInt8} {a : Ptr} (hEq : c1 a = c2 a) :
    commitOneCpiAccount m s2InvLit u slotPtr info c1 a =
      commitOneCpiAccount s2FlatMem s2InvLit u slotPtr info c2 a := by
  unfold commitOneCpiAccount
  rw [metaAllowsWrite_eq hMetas hAcc hI]
  split
  · exact hEq
  · dsimp only
    split
    · exact memWriteU64_preserves (memPatchRange_preserves (memPatchRange_preserves
        (memPatchRange_preserves (memPatchRange_preserves hEq))))
    · exact memPatchRange_preserves (memPatchRange_preserves
        (memPatchRange_preserves (memPatchRange_preserves hEq)))

private theorem commitOne_infoLen_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    (u : SvmState) (slotPtr : Ptr) {info : CpiAccountInfo} (hI : info ∈ s2InvLit.infos)
    (hW : cpiMetaAllowsWrite s2FlatMem s2InvLit info = true)
    (c1 c2 : Ptr → UInt8) {k : Nat} (hk : k < 8) :
    commitOneCpiAccount m s2InvLit u slotPtr info c1 (info.infoPtr + 16 + UInt64.ofNat k) =
      commitOneCpiAccount s2FlatMem s2InvLit u slotPtr info c2
        (info.infoPtr + 16 + UInt64.ofNat k) := by
  have ⟨_, _, _, hL, _, hD, hInf⟩ := infoInAcc_elim (info_in_acc hI)
  have ⟨hLLo, hLHi⟩ := of_decide_eq_true hL
  have ⟨hDLo, _⟩ := of_decide_eq_true hD
  have h16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
    u64_add_toNat_lt (by
      have h16n : (16 : UInt64).toNat = 16 := rfl
      have hAc : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
      omega)
  have hAk : (info.infoPtr + 16 + UInt64.ofNat k).toNat = info.infoPtr.toNat + 16 + k := by
    have hAc : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    rw [u64_add_ofNat_toNat_noWrap (by omega), h16]
  have hIn : inSpanNat (info.infoPtr + 16) 8 (info.infoPtr + 16 + UInt64.ofNat k) := by
    unfold inSpanNat
    omega
  have hOutL : ¬ inSpan info.lamportsPtr 8 (info.infoPtr + 16 + UInt64.ofNat k) := by
    unfold inSpan
    omega
  have hOutL8 : ¬ inSpanNat (info.lamportsPtr + 8) 8 (info.infoPtr + 16 + UInt64.ofNat k) := by
    unfold inSpanNat
    have h8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 :=
      u64_add_toNat_lt (by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        omega)
    omega
  have hOutD : ¬ inSpanNat info.dataPtr info.dataLen.toNat (info.infoPtr + 16 + UInt64.ofNat k) := by
    unfold inSpanNat
    omega
  unfold commitOneCpiAccount
  rw [metaAllowsWrite_eq hMetas hAcc hI, hW]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hNW
    rw [memWriteU64_outside _ _ _ _ (of_decide_eq_true hNW) hOutL,
      memWriteU64_outside _ _ _ _ (of_decide_eq_true hNW) hOutL,
      memPatchRange_outside _ _ _ _ _ _ hOutD, memPatchRange_outside _ _ _ _ _ _ hOutD,
      memPatchRange_outside _ _ _ _ _ _ hOutL8, memPatchRange_outside _ _ _ _ _ _ hOutL8]
    exact memPatchRange_eq_inside hIn
  · rw [memPatchRange_outside _ _ _ _ _ _ hOutD, memPatchRange_outside _ _ _ _ _ _ hOutD,
      memPatchRange_outside _ _ _ _ _ _ hOutL8, memPatchRange_outside _ _ _ _ _ _ hOutL8]
    exact memPatchRange_eq_inside hIn

private theorem commitGo_preserves_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    (u : SvmState) (allSpecs : List SerializedAccSpec) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec)
      (c1 c2 : Ptr → UInt8) (a : Ptr),
      (∀ info ∈ infos, info ∈ s2InvLit.infos) → c1 a = c2 a →
      commitCpiCalleeWritableGo m s2InvLit allSpecs u idx infos specs c1 a =
        commitCpiCalleeWritableGo s2FlatMem s2InvLit allSpecs u idx infos specs c2 a
  | _, [], _, _, _, _, _, hEq => hEq
  | _, _ :: _, [], _, _, _, _, hEq => hEq
  | idx, info :: rI, sc :: rS, c1, c2, a, hSub, hEq => by
    unfold commitCpiCalleeWritableGo
    apply commitGo_preserves_eq hMetas hAcc u allSpecs (idx + 1) rI rS _ _ a
      (fun x hx => hSub x (List.mem_cons_of_mem info hx))
    split
    · exact hEq
    · exact commitOne_preserves_eq hMetas hAcc u _ (hSub info List.mem_cons_self) hEq

private theorem commitGo_infoLen_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    (u : SvmState) (allSpecs : List SerializedAccSpec) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec)
      (c1 c2 : Ptr → UInt8) (target : CpiAccountInfo) (k : Nat),
      infos.length = specs.length →
      (∀ info ∈ infos, info ∈ s2InvLit.infos) →
      specs.all (fun sc => !sc.isDup) = true →
      target ∈ infos →
      cpiMetaAllowsWrite s2FlatMem s2InvLit target = true → k < 8 →
      commitCpiCalleeWritableGo m s2InvLit allSpecs u idx infos specs c1
        (target.infoPtr + 16 + UInt64.ofNat k) =
      commitCpiCalleeWritableGo s2FlatMem s2InvLit allSpecs u idx infos specs c2
        (target.infoPtr + 16 + UInt64.ofNat k)
  | _, [], _, _, _, _, _, _, _, _, hT, _, _ => nomatch hT
  | _, _ :: _, [], _, _, _, _, hLen, _, _, _, _, _ => by simp at hLen
  | idx, info :: rI, sc :: rS, c1, c2, target, k, hLen, hSub, hNd, hT, hW, hk => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hNd
    unfold commitCpiCalleeWritableGo
    simp only [hNd.1, Bool.false_eq_true, ↓reduceIte]
    rcases List.mem_cons.mp hT with rfl | hRest
    · exact commitGo_preserves_eq hMetas hAcc u allSpecs (idx + 1) rI rS _ _ _
        (fun x hx => hSub x (List.mem_cons_of_mem target hx))
        (commitOne_infoLen_eq hMetas hAcc u _ (hSub target List.mem_cons_self) hW c1 c2 hk)
    · exact commitGo_infoLen_eq hMetas hAcc u allSpecs (idx + 1) rI rS _ _ target k
        (by simpa using hLen) (fun x hx => hSub x (List.mem_cons_of_mem info hx)) hNd.2 hRest hW hk

private theorem commit_eq_acc_and_infoLen {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) (u : SvmState) :
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat →
      commitCpiCalleeWritable m s2InvLit u a = commitCpiCalleeWritable s2FlatMem s2InvLit u a) ∧
    (∀ info ∈ s2InvLit.infos, cpiMetaAllowsWrite s2FlatMem s2InvLit info = true →
      ∀ k < 8, commitCpiCalleeWritable m s2InvLit u (info.infoPtr + 16 + UInt64.ofNat k) =
        commitCpiCalleeWritable s2FlatMem s2InvLit u (info.infoPtr + 16 + UInt64.ofNat k)) := by
  have hSp : cpiCalleeAccSpecsOf m s2InvLit s2InvLit.infos =
      cpiCalleeAccSpecsOf s2FlatMem s2InvLit s2InvLit.infos :=
    specsAux_eq hMetas hAcc [] s2InvLit.infos (fun _ h => h)
  constructor
  · intro a ha
    unfold commitCpiCalleeWritable
    rw [resolve_eq hMetas hAcc, s2_resolve_flat]
    dsimp only
    rw [hSp]
    exact commitGo_preserves_eq hMetas hAcc u _ 0 s2InvLit.infos _ m s2FlatMem a
      (fun _ h => h) (hAcc a ha)
  · intro info hI hW k hk
    unfold commitCpiCalleeWritable
    rw [resolve_eq hMetas hAcc, s2_resolve_flat]
    dsimp only
    rw [hSp]
    have hLen : s2InvLit.infos.length =
        (cpiCalleeAccSpecsOf s2FlatMem s2InvLit s2InvLit.infos).length := by decide +kernel
    exact commitGo_infoLen_eq hMetas hAcc u _ 0 s2InvLit.infos _ m s2FlatMem info k
      hLen (fun _ h => h) s2_inv_ptrs_ok.2.2.2 hI hW hk

/-- Master congruence bundle transporting every CPI predicate from `s2FlatMem` to `m`. -/
theorem s2_cpi_mem_congr {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hIx : ∀ k < 9, m (s2Buf + 544 + UInt64.ofNat k) = s2FlatMem (s2Buf + 544 + UInt64.ofNat k))
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) (u : SvmState) :
    (isProgInv fCoreProg m s2InvLit ↔ isProgInv fCoreProg s2FlatMem s2InvLit) ∧
    memReadBytes m s2InvLit.progKeyPtr 32 = memReadBytes s2FlatMem s2InvLit.progKeyPtr 32 ∧
    cpiPrivilegesValid m s2InvLit = cpiPrivilegesValid s2FlatMem s2InvLit ∧
    marshalCpiCalleeState fCoreProg m s2InvLit =
      marshalCpiCalleeState fCoreProg s2FlatMem s2InvLit ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat →
      commitCpiCalleeWritable m s2InvLit u a = commitCpiCalleeWritable s2FlatMem s2InvLit u a) ∧
    cpiCommittedWritebackOk m (commitCpiCalleeWritable m s2InvLit u) s2InvLit =
      cpiCommittedWritebackOk s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u) s2InvLit ∧
    cpiTotalDataIncrease m (commitCpiCalleeWritable m s2InvLit u) s2InvLit s2InvLit.infos =
      cpiTotalDataIncrease s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u)
        s2InvLit s2InvLit.infos ∧
    cpiDataLensValid m (commitCpiCalleeWritable m s2InvLit u) s2InvLit s2InvLit.infos =
      cpiDataLensValid s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u)
        s2InvLit s2InvLit.infos ∧
    s2InvLit.infos.filterMap
        (cpiWriteWindowOf m (commitCpiCalleeWritable m s2InvLit u) s2InvLit · .committed) =
      s2InvLit.infos.filterMap
        (cpiWriteWindowOf s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u)
          s2InvLit · .committed) := by
  have ⟨hPAcc, hPInf⟩ := commit_eq_acc_and_infoLen hMetas hAcc u
  have hP0 := s2_inv_ptrs_ok.1
  have hProg : isProgInv fCoreProg m s2InvLit ↔ isProgInv fCoreProg s2FlatMem s2InvLit := by
    rw [← isProgInvBool_eq_true_iff, ← isProgInvBool_eq_true_iff]
    unfold isProgInvBool
    rw [memReadU64_acc hAcc hP0 (by decide),
      memReadU64_acc_off hAcc hP0 (c := 8) (by decide),
      memReadU64_acc_off hAcc hP0 (c := 16) (by decide),
      memReadU64_acc_off hAcc hP0 (c := 24) (by decide)]
  have hLamSum : ∀ (f1 f2 : Ptr → UInt8), (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → f1 a = f2 a) →
      ∀ (l : List CpiAccountInfo), (∀ i ∈ l, i ∈ s2InvLit.infos) →
        cpiLamportsSumDedup m (commitCpiCalleeWritable m s2InvLit u) s2InvLit f1 l =
          cpiLamportsSumDedup s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u)
            s2InvLit f2 l := by
    intro f1 f2 hF l
    induction l with
    | nil =>
      intro _
      rfl
    | cons info rest ih =>
      intro hSub
      have hI := hSub info List.mem_cons_self
      unfold cpiLamportsSumDedup
      rw [metaAllowsWrite_eq hMetas hAcc hI]
      have hAny : rest.any (fun j => cpiMetaAllowsWrite m s2InvLit j &&
            j.lamportsPtr == info.lamportsPtr) =
          rest.any (fun j => cpiMetaAllowsWrite s2FlatMem s2InvLit j &&
            j.lamportsPtr == info.lamportsPtr) :=
        list_any_congr fun j hj => by
          rw [metaAllowsWrite_eq hMetas hAcc (hSub j (List.mem_cons_of_mem info hj))]
      rw [hAny, ih (fun x hx => hSub x (List.mem_cons_of_mem info hx)),
        memReadU64_acc hF (infoInAcc_elim (info_in_acc hI)).2.2.2.1 (by decide)]
  refine ⟨hProg, memReadBytes_acc hAcc 32 s2InvLit.progKeyPtr hP0, privValid_eq hMetas hAcc,
    marshal_eq hMetas hIx hAcc, hPAcc, ?_, ?_, ?_, ?_⟩
  · unfold cpiCommittedWritebackOk
    rw [hLamSum m s2FlatMem hAcc s2InvLit.infos (fun _ h => h),
      hLamSum _ _ hPAcc s2InvLit.infos (fun _ h => h)]
    refine congrArg (fun b =>
      (cpiLamportsSumDedup s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u) s2InvLit
          s2FlatMem s2InvLit.infos ==
        cpiLamportsSumDedup s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u) s2InvLit
          (commitCpiCalleeWritable s2FlatMem s2InvLit u) s2InvLit.infos) && b) ?_
    apply list_all_congr
    intro info hI
    have hO := (infoInAcc_elim (info_in_acc hI)).2.2.1
    rw [metaAllowsWrite_eq hMetas hAcc hI, memEq32_acc hAcc hO hP0,
      memEq32_acc hPAcc hO hP0, memEq32Across_acc hPAcc hAcc hO]
  · have hGo : ∀ (l : List CpiAccountInfo), (∀ i ∈ l, i ∈ s2InvLit.infos) →
        cpiTotalDataIncrease m (commitCpiCalleeWritable m s2InvLit u) s2InvLit l =
          cpiTotalDataIncrease s2FlatMem (commitCpiCalleeWritable s2FlatMem s2InvLit u) s2InvLit l := by
      intro l
      induction l with
      | nil =>
        intro _
        rfl
      | cons info rest ih =>
        intro hSub
        have hI := hSub info List.mem_cons_self
        have hO := (infoInAcc_elim (info_in_acc hI)).2.2.1
        unfold cpiTotalDataIncrease
        rw [metaAllowsWrite_eq hMetas hAcc hI, memEq32_acc hAcc hO hP0,
          ih (fun x hx => hSub x (List.mem_cons_of_mem info hx))]
        cases hW : cpiMetaAllowsWrite s2FlatMem s2InvLit info with
        | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        | true => rw [memReadU64_eq_of_span (hPInf info hI hW)]
    exact hGo s2InvLit.infos (fun _ h => h)
  · unfold cpiDataLensValid
    apply list_all_congr
    intro info hI
    have ⟨_, _, hO, hL, _, _, _⟩ := infoInAcc_elim (info_in_acc hI)
    rw [metaAllowsWrite_eq hMetas hAcc hI, memEq32_acc hAcc hO hP0]
    cases hW : cpiMetaAllowsWrite s2FlatMem s2InvLit info with
    | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
    | true =>
      rw [memReadU64_eq_of_span (hPInf info hI hW),
        memReadU64_acc_off hPAcc hL (c := 8) (by decide),
        memReadU64_acc_off hAcc hL (c := 8) (by decide)]
  · apply list_filterMap_congr
    intro info hI
    have ⟨_, _, hO, hL, _, _, _⟩ := infoInAcc_elim (info_in_acc hI)
    unfold cpiWriteWindowOf
    rw [metaAllowsWrite_eq hMetas hAcc hI]
    cases hW : cpiMetaAllowsWrite s2FlatMem s2InvLit info with
    | false => simp only [Bool.not_false, ↓reduceIte]
    | true =>
      dsimp only
      rw [memEq32_acc hAcc hO hP0, memReadU64_eq_of_span (hPInf info hI hW),
        memReadU64_acc hPAcc hL (by decide), memReadU64_acc hAcc hL (by decide)]

#print axioms s2_cpi_mem_congr

end Percolator.Verify.TypedInsResolvedExitWitnessDepCongr

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCongr."
