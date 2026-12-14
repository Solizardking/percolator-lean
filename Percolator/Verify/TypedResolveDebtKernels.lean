import Percolator.Verify.TypedResolveDebtKernels0
import Percolator.Verify.TypedResolveDebtKernelsA
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtKernels` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtKernels
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA
open Percolator.Verify.TypedResolveDebtKernels0
export Percolator.Verify.TypedResolveDebtKernels0 (settleAndRefreshLeg_debt_step)
/-- `findLegLoop` starting at `0` agrees with `findLegIdx` whenever it finds `< 8`. -/
theorem findLegLoop_eq_findLegIdx {p : Ptr} {mid idx : UInt64} {s t : SvmState} {pA : ChainAcct}
    (hFind : findLegLoop p mid 0 s = .ok idx t) (hi : idx.toNat < 8)
    (hRead : ∀ j < 8, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf pA j) :
    findLegIdx pA mid = some idx.toNat := by
  obtain ⟨_, hFirst⟩ := findLegLoop_spec p mid 0 idx s t hFind
  rcases hFirst with ⟨_, _, hHit, hPrev⟩ | ⟨hMax, _⟩
  · unfold findLegIdx
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range idx.toNat, (List.range (8 - idx.toNat - 1)).map (idx.toNat + 1 + ·), ?_, ?_⟩
    · have hE := hRead idx.toNat hi
      have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
      rw [hOf] at hE
      rw [← hE]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact hHit
    · have h8 : MAX_LEGS.toNat = 8 := rfl
      rw [h8]
      apply List.ext_getElem
      · simp
        omega
      · intro n h1 h2
        simp only [List.getElem_range]
        by_cases hlt : n < idx.toNat
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
        · have hge : (List.range idx.toNat).length ≤ n := by
            simp
            omega
          rw [List.getElem_append_right hge]
          simp only [List.length_range]
          by_cases heq : n = idx.toNat
          · simp [heq]
          · obtain ⟨k, hk⟩ : ∃ k, n - idx.toNat = k + 1 := ⟨n - idx.toNat - 1, by omega⟩
            simp only [hk, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    · intro j hj
      have hjLt : j < idx.toNat := List.mem_range.mp hj
      have hj8 : j < 8 := Nat.lt_trans hjLt hi
      have hJNat : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNo := hPrev (UInt64.ofNat j) (by simp) (by omega)
      rw [← hRead j hj8, Bool.not_eq_true', Bool.eq_false_iff]
      intro hT
      have hM : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active ≠ 0 ∧
          (Leg.read s (legPtrAt p (UInt64.ofNat j))).marketId = mid := by
        simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hT
      exact hNo hM
  · subst hMax
    exact absurd hi (by decide)

#print axioms settleAndRefreshLeg_debt_step
#print axioms findLegLoop_eq_findLegIdx

end Percolator.Verify.TypedResolveDebtKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtKernels."
