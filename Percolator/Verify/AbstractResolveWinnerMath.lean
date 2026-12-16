import Percolator.Verify.TypedSequentialShortfall

/-!
# Pure Pro-Rata Winner Haircut Arithmetic (Issue #166)

Exact integer floor-division bounds for single-winner and multi-winner pro-rata payouts
`⌊c * num / den⌋` with `num ≤ den`:
- `single_winner_haircut_le`: `c - c * num / den ≤ den - num` (zero rounding slack), and
  `num = den → c * num / den = c`.
- `sum_div_le_map_div_add_length_sub_one`: sharp floor-rounding dust bound `≤ cs.length - 1`.
- `multi_winner_haircut_sum_bound`: for `cs.sum ≤ den`,
  `∑ (c_i - c_i * num / den) ≤ (den - num) + (cs.length - 1)`, and `= 0` when `num = den`.
-/

namespace Percolator.Verify.AbstractResolveWinnerMath

open Percolator.Verify.TypedSequentialShortfall

/-- Exact single-winner haircut bound (zero rounding slack): for `c ≤ den` and `num ≤ den`,
`c - c * num / den ≤ den - num`, and when `num = den` the payout is exact `c`. -/
theorem single_winner_haircut_le {c num den : Nat} (hc : c ≤ den) (hnd : num ≤ den) :
    c - c * num / den ≤ den - num ∧
    c * num / den ≤ c ∧
    (num = den → c * num / den = c) := by
  rcases Nat.eq_zero_or_pos den with rfl | hPos
  · simp_all
  · have hDiv : c - (den - num) ≤ c * num / den := by
      rw [Nat.le_div_iff_mul_le hPos]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnd
      rcases Nat.le_total c k with h | h
      · simp [Nat.sub_eq_zero_of_le h]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        have := Nat.mul_le_mul_left k (show j ≤ num by omega)
        grind
    refine ⟨by omega, Nat.div_le_of_le_mul (Nat.mul_comm c den ▸ Nat.mul_le_mul_left c hnd), fun hEq => ?_⟩
    subst hEq
    exact Nat.mul_div_cancel c hPos

/-- Sharp floor-rounding dust bound: across `k` terms (`k ≥ 1`), floor rounding loses at most
`k - 1` atoms relative to the aggregate floored share. -/
theorem sum_div_le_map_div_add_length_sub_one (cs : List Nat) (num den : Nat) (hD : 0 < den) :
    cs.sum * num / den ≤ (cs.map (fun c => c * num / den)).sum + (cs.length - 1) := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.sum_cons, List.map_cons, List.length_cons] at ih ⊢
      have h1 := div_add_div_le_add_one (x * num) ((y + ys.sum) * num) den hD
      rw [Nat.add_mul]
      omega

private theorem map_sub_zero_of_all_zero {l : List Nat} {f : Nat → Nat}
    (hz : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  simpa [List.sum_eq_zero_iff_forall_eq_nat] using hz

theorem mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  simp only [List.sum_append, List.sum_cons]
  omega

/-- Exact multi-winner haircut sum bound across any list of winning claims `cs` with `cs.sum ≤ den`
and `num ≤ den`:
- Each winner's haircut is `≤ den - num` (zero slack).
- The sum of winners' haircuts is `≤ (den - num) + (cs.length - 1)` (sharp floor-rounding bound).
- When `num = den`, EVERY winner's haircut is `0` and the sum of haircuts is `0`. -/
theorem multi_winner_haircut_sum_bound (cs : List Nat) {num den : Nat}
    (hSum : cs.sum ≤ den) (hnd : num ≤ den) :
    (cs.map (fun c => c - c * num / den)).sum ≤ (den - num) + (cs.length - 1) ∧
    (∀ c ∈ cs, c - c * num / den ≤ den - num) ∧
    (num = den → (cs.map (fun c => c - c * num / den)).sum = 0) := by
  have hEach : ∀ c ∈ cs, c - c * num / den ≤ den - num := fun c hc =>
    (single_winner_haircut_le (Nat.le_trans (mem_le_sum hc) hSum) hnd).1
  have hSumSub (l : List Nat) : (l.map (fun c => c - c * num / den)).sum +
      (l.map (fun c => c * num / den)).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := Nat.div_le_of_le_mul (Nat.mul_comm x den ▸ Nat.mul_le_mul_left x hnd)
      omega
  refine ⟨?_, hEach, fun hEq => map_sub_zero_of_all_zero fun c hc => ?_⟩
  · have hAgg := (single_winner_haircut_le hSum hnd).1
    have hSub := hSumSub cs
    rcases Nat.eq_zero_or_pos den with rfl | hPos
    · omega
    · have hRound := sum_div_le_map_div_add_length_sub_one cs num den hPos
      omega
  · have := hEach c hc
    omega

end Percolator.Verify.AbstractResolveWinnerMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveWinnerMath."
