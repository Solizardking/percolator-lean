import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.Hygiene

/-!
# Incentives Claim Score-Sum & Floor-Division Subadditivity Arithmetic

Pure natural-number sum lemmas over `List Pubkey` and floor-division subadditivity for pro-rata
epoch claims: if `unclaimedScores + claimedScores.sum ≤ totalScore`, then the sum of already-minted
floor payouts plus any unclaimed checkpoint's floor payout never exceeds `epochMintCap`.
-/

namespace Percolator.Verify.TypedIncClaimMath

open LeanSVM LeanSVM.Verify

/-- Sum of `f` over a key list is extensional in `f` on members of `keys`. -/
theorem sumMap_congr {keys : List Pubkey} {f g : Pubkey → Nat}
    (h : ∀ x ∈ keys, g x = f x) : (keys.map g).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a tl ih =>
    have ha : g a = f a := h a List.mem_cons_self
    have hs : (tl.map g).sum = (tl.map f).sum :=
      ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ha, hs]

/-- Pointwise inequality lifts to list sums. -/
theorem sumMap_le_sumMap {keys : List Pubkey} {f g : Pubkey → Nat}
    (h : ∀ x ∈ keys, f x ≤ g x) : (keys.map f).sum ≤ (keys.map g).sum := by
  induction keys with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have hs := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Splitting a pointwise sum `fun x => f x + g x` over a key list. -/
theorem sumMap_add (keys : List Pubkey) (f g : Pubkey → Nat) :
    (keys.map (fun x => f x + g x)).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Updating a single key `k ∈ keys` in a `Nodup` list adjusts the sum by `g k - f k`. -/
theorem sumMap_replace {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    (hnd : keys.Nodup) (hk : k ∈ keys) (h : ∀ x ∈ keys, x ≠ k → g x = f x) :
    (keys.map g).sum + f k = (keys.map f).sum + g k := by
  induction keys with
  | nil => cases hk
  | cons a tl ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      have hs : (tl.map g).sum = (tl.map f).sum :=
        sumMap_congr fun x hx => h x (List.mem_cons_of_mem a hx) (fun eq => hna (eq ▸ hx))
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hmem : k ∈ tl := by
        cases List.mem_cons.mp hk with
        | inl hhead => exact absurd hhead.symm hak
        | inr htail => exact htail
      have hih := ih hnd' hmem fun x hx hxk => h x (List.mem_cons_of_mem a hx) hxk
      have ha : g a = f a := h a List.mem_cons_self hak
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Any single member's value is bounded by the total sum over `keys`. -/
theorem le_sumMap_of_mem {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (hk : k ∈ keys) : f k ≤ (keys.map f).sum := by
  induction keys with
  | nil => cases hk
  | cons a tl ih =>
    cases List.mem_cons.mp hk with
    | inl hhead =>
      subst hhead
      simp only [List.map_cons, List.sum_cons]
      omega
    | inr htail =>
      have hle := ih htail
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Two distinct members of a `Nodup` list have their sum bounded by the list sum. -/
theorem add_le_sumMap_of_mem_ne {keys : List Pubkey} {f : Pubkey → Nat} {k1 k2 : Pubkey}
    (hnd : keys.Nodup) (hk1 : k1 ∈ keys) (hk2 : k2 ∈ keys) (hne : k1 ≠ k2) :
    f k1 + f k2 ≤ (keys.map f).sum := by
  induction keys with
  | nil => cases hk1
  | cons a tl ih =>
    have ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hk1 with
    | inl h1 =>
      subst h1
      have hk2' : k2 ∈ tl := by
        cases List.mem_cons.mp hk2 with
        | inl h2 => exact absurd h2.symm hne
        | inr h2 => exact h2
      have hle := le_sumMap_of_mem (f := f) hk2'
      omega
    | inr h1 =>
      cases List.mem_cons.mp hk2 with
      | inl h2 =>
        subst h2
        have hle := le_sumMap_of_mem (f := f) h1
        omega
      | inr h2 =>
        have hle := ih hnd' h1 h2
        omega

/-- Removing a member `k` from a `Nodup` list subtracts exactly `f k` from the sum. -/
theorem sumMap_erase_add {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (hnd : keys.Nodup) (hk : k ∈ keys) :
    ((keys.erase k).map f).sum + f k = (keys.map f).sum := by
  induction keys with
  | nil => cases hk
  | cons a tl ih =>
    have ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
      omega
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      have hmem : k ∈ tl := by
        cases List.mem_cons.mp hk with
        | inl hhead => exact absurd hhead.symm hak
        | inr htail => exact htail
      have hih := ih hnd' hmem
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

/-- Erasing a key from a `Nodup` list preserves `Nodup`. -/
theorem nodup_erase {keys : List Pubkey} (hnd : keys.Nodup) (k : Pubkey) :
    (keys.erase k).Nodup :=
  hnd.erase k

/-- Membership in `keys.erase k` for a `Nodup` list. -/
theorem mem_erase_iff_of_nodup {keys : List Pubkey} (hnd : keys.Nodup) {k x : Pubkey} :
    x ∈ keys.erase k ↔ x ∈ keys ∧ x ≠ k := by
  induction keys with
  | nil => simp
  | cons a tl ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun hxa => hna (hxa ▸ hx)⟩
      · intro ⟨hx, hne⟩
        exact hx.resolve_left hne
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hnd']
      constructor
      · intro hx
        rcases hx with rfl | ⟨hx, hne⟩
        · exact ⟨Or.inl rfl, hak⟩
        · exact ⟨Or.inr hx, hne⟩
      · intro ⟨hx, hne⟩
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

/-- Exact sum of pro-rata floor payouts over a list of claimed checkpoint scores. -/
def claimedPayoutSum (cap totalScore : Nat) (claimedScores : List Nat) : Nat :=
  (claimedScores.map (fun s => s * cap / totalScore)).sum

/-- Floor-division subadditivity: `(Σ floor(s_i * cap / T)) * T ≤ (Σ s_i) * cap`. -/
theorem claimedPayoutSum_mul_le (cap totalScore : Nat) (claimedScores : List Nat) :
    claimedPayoutSum cap totalScore claimedScores * totalScore ≤ claimedScores.sum * cap := by
  induction claimedScores with
  | nil => simp [claimedPayoutSum]
  | cons s tl ih =>
    simp only [claimedPayoutSum, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    have hDiv : s * cap / totalScore * totalScore ≤ s * cap := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (s * cap) totalScore
    omega

/-- Any pro-rata payout list whose scores sum to `≤ totalScore` mints at most `cap`. -/
theorem claimedPayoutSum_le_cap {cap totalScore : Nat} {claimedScores : List Nat}
    (hSum : claimedScores.sum ≤ totalScore) :
    claimedPayoutSum cap totalScore claimedScores ≤ cap := by
  by_cases hT : totalScore = 0
  · subst hT
    have hZero : ∀ xs : List Nat, claimedPayoutSum cap 0 xs = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons s tl ih =>
        unfold claimedPayoutSum at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        rw [ih, Nat.div_zero]
    rw [hZero claimedScores]
    exact Nat.zero_le cap
  · have hPos : 0 < totalScore := Nat.pos_of_ne_zero hT
    have hMul := claimedPayoutSum_mul_le cap totalScore claimedScores
    have hBound : claimedScores.sum * cap ≤ totalScore * cap := Nat.mul_le_mul_right cap hSum
    have hLe : claimedPayoutSum cap totalScore claimedScores * totalScore ≤ cap * totalScore := by
      rw [Nat.mul_comm cap totalScore]
      exact Nat.le_trans hMul hBound
    exact Nat.le_of_mul_le_mul_right hLe hPos

/-- Single-claimant payout bound: `s ≤ T` implies `floor(s * cap / T) ≤ cap`. -/
theorem payout_le_cap {s cap totalScore : Nat} (hLe : s ≤ totalScore) :
    s * cap / totalScore ≤ cap := by
  have h := claimedPayoutSum_le_cap (cap := cap) (totalScore := totalScore) (claimedScores := [s])
    (by simpa using hLe)
  simpa [claimedPayoutSum] using h

/-- **No-`capExceeded` Arithmetic Core**: if `s + claimedScores.sum ≤ totalScore`, then
    adding `floor(s * cap / totalScore)` to `claimedPayoutSum` NEVER exceeds `cap`. -/
theorem claimedPayoutSum_add_payout_le_cap {s cap totalScore : Nat} {claimedScores : List Nat}
    (hSum : s + claimedScores.sum ≤ totalScore) :
    claimedPayoutSum cap totalScore claimedScores + s * cap / totalScore ≤ cap := by
  have h := claimedPayoutSum_le_cap (cap := cap) (totalScore := totalScore)
    (claimedScores := s :: claimedScores) (by simpa [List.sum_cons] using hSum)
  unfold claimedPayoutSum at h ⊢
  simp only [List.map_cons, List.sum_cons] at h
  omega

/-- **Two-Claimant No-`capExceeded` Arithmetic Core**: if `sA + sB + claimedScores.sum ≤ totalScore`,
    then both LP A's and LP B's pro-rata floor payouts fit jointly within `cap`. -/
theorem claimedPayoutSum_add_two_payouts_le_cap {sA sB cap totalScore : Nat}
    {claimedScores : List Nat} (hSum : sA + sB + claimedScores.sum ≤ totalScore) :
    claimedPayoutSum cap totalScore claimedScores +
      sA * cap / totalScore + sB * cap / totalScore ≤ cap := by
  have h := claimedPayoutSum_le_cap (cap := cap) (totalScore := totalScore)
    (claimedScores := sA :: sB :: claimedScores) (by
      simp only [List.sum_cons]
      omega)
  unfold claimedPayoutSum at h ⊢
  simp only [List.map_cons, List.sum_cons] at h
  omega

end Percolator.Verify.TypedIncClaimMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMath."
