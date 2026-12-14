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

namespace Percolator.Verify.TypedResolveWinnerMath

open Percolator.Verify.TypedSequentialShortfall

/-- Exact single-winner haircut bound (zero rounding slack): for `c ≤ den` and `num ≤ den`,
`c - c * num / den ≤ den - num`, and when `num = den` the payout is exact `c`. -/
theorem single_winner_haircut_le {c num den : Nat} (hc : c ≤ den) (hnd : num ≤ den) :
    c - c * num / den ≤ den - num ∧
    c * num / den ≤ c ∧
    (num = den → c * num / den = c) := by
  by_cases hD : den = 0
  · subst hD
    have hc0 : c = 0 := Nat.le_zero.mp hc
    subst hc0
    exact ⟨by simp, by simp, fun _ => by simp⟩
  · have hPos : 0 < den := Nat.pos_of_ne_zero hD
    have hPayLe : c * num / den ≤ c := by
      have h1 : c * num ≤ c * den := Nat.mul_le_mul_left c hnd
      calc c * num / den ≤ c * den / den := Nat.div_le_div_right h1
        _ = c := Nat.mul_div_cancel c hPos
    have hHaircut : c - c * num / den ≤ den - num := by
      by_cases hSmall : c ≤ den - num
      · exact Nat.le_trans (Nat.sub_le _ _) hSmall
      · have hMul : (c - (den - num)) * den ≤ c * num := by
          have h1 : c * (den - num) ≤ den * (den - num) := Nat.mul_le_mul_right (den - num) hc
          rw [Nat.mul_sub, Nat.mul_sub] at h1
          rw [Nat.sub_mul]
          have h2 : c * num ≤ c * den := Nat.mul_le_mul_left c hnd
          have h3 : den * num ≤ den * den := Nat.mul_le_mul_left den hnd
          have h4 : (den - num) * den = den * den - den * num := by
            rw [Nat.mul_comm, Nat.mul_sub]
          omega
        have hDiv : c - (den - num) ≤ c * num / den := (Nat.le_div_iff_mul_le hPos).mpr hMul
        omega
    refine ⟨hHaircut, hPayLe, fun hEq => ?_⟩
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
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hz x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    omega

theorem mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hys
    · omega
    · have := ih hys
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
  have hEach : ∀ c ∈ cs, c - c * num / den ≤ den - num := by
    intro c hc
    have hLe : c ≤ cs.sum := mem_le_sum hc
    exact (single_winner_haircut_le (Nat.le_trans hLe hSum) hnd).1
  have hSumSub : (cs.map (fun c => c - c * num / den)).sum +
      (cs.map (fun c => c * num / den)).sum = cs.sum := by
    have hGen : ∀ (l : List Nat), (∀ c ∈ l, c * num / den ≤ c) →
        (l.map (fun c => c - c * num / den)).sum + (l.map (fun c => c * num / den)).sum = l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hx := hl x (List.mem_cons_self ..)
        have hxs := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        omega
    exact hGen cs (fun c hc =>
      (single_winner_haircut_le (Nat.le_trans (mem_le_sum hc) hSum) hnd).2.1)
  have hBound : (cs.map (fun c => c - c * num / den)).sum ≤ (den - num) + (cs.length - 1) := by
    by_cases hD : den = 0
    · subst hD
      have h0 : cs.sum = 0 := Nat.le_zero.mp hSum
      omega
    · have hPos : 0 < den := Nat.pos_of_ne_zero hD
      have hAgg := (single_winner_haircut_le hSum hnd).1
      have hRound := sum_div_le_map_div_add_length_sub_one cs num den hPos
      omega
  refine ⟨hBound, hEach, fun hEq => ?_⟩
  subst hEq
  refine map_sub_zero_of_all_zero fun c hc => ?_
  have h1 := (single_winner_haircut_le (Nat.le_trans (mem_le_sum hc) hSum) (Nat.le_refl _)).2.2 rfl
  omega

end Percolator.Verify.TypedResolveWinnerMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerMath."
