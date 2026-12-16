import Percolator.PercolatorVault
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.Hygiene

/-! # Exact Vault Spec Keystone: Pure Algebra (Issue #171)

State-free facts used by every exact vault spec: the dirty-field calculus behind `Kept`
(`clear`, `InDirty`) and the floor-mint share-pool bounds of a deposit. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAlgebra
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault

/-- Field `[off, off + w)` avoids every dirty field. -/
def clear (dirty : List (Nat × Nat)) (off w : Nat) : Bool :=
  dirty.all fun f => decide (off + w ≤ f.1) || decide (f.1 + f.2 ≤ off)

/-- Byte address `x` lies inside one of the dirty fields of the span at `base`. -/
def InDirty (base : Ptr) (dirty : List (Nat × Nat)) (x : Ptr) : Prop :=
  ∃ f ∈ dirty, base.toNat + f.1 ≤ x.toNat ∧ x.toNat < base.toNat + f.1 + f.2

theorem clear_nil (off w : Nat) : clear [] off w = true := by
  rfl

theorem clear_cons (f : Nat × Nat) (d : List (Nat × Nat)) (off w : Nat) :
    clear (f :: d) off w = ((decide (off + w ≤ f.1) || decide (f.1 + f.2 ≤ off)) && clear d off w) := by
  simp only [clear, List.all_cons]

theorem clear_append (d d' : List (Nat × Nat)) (off w : Nat) :
    clear (d ++ d') off w = (clear d off w && clear d' off w) := by
  simp only [clear, List.all_append]

theorem inDirty_nil (base x : Ptr) : ¬ InDirty base [] x := by
  simp [InDirty]

theorem inDirty_cons (base x : Ptr) (f : Nat × Nat) (d : List (Nat × Nat)) :
    InDirty base (f :: d) x ↔
      (base.toNat + f.1 ≤ x.toNat ∧ x.toNat < base.toNat + f.1 + f.2) ∨ InDirty base d x := by
  simp [InDirty]

theorem inDirty_append (base x : Ptr) (d d' : List (Nat × Nat)) :
    InDirty base (d ++ d') x ↔ InDirty base d x ∨ InDirty base d' x := by
  simp only [InDirty, List.mem_append, or_and_right, exists_or]

theorem inDirty_mono (base x : Ptr) (d d' : List (Nat × Nat)) (sub : ∀ f ∈ d, f ∈ d')
    (h : InDirty base d x) : InDirty base d' x := by
  obtain ⟨f, hf, hin⟩ := h
  exact ⟨f, sub f hf, hin⟩

/-- Two fields that are clear of each other have no common byte. -/
theorem not_inDirty_of_clear (base x : Ptr) (d : List (Nat × Nat)) (off w : Nat)
    (cl : clear d off w = true) (lo : base.toNat + off ≤ x.toNat) (hi : x.toNat < base.toNat + off + w) :
    ¬ InDirty base d x := by
  rintro ⟨f, hf, flo, fhi⟩
  have c := List.all_eq_true.mp cl f hf
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c
  omega

/-- Floor-mint bounds. `navBefore` is the spot-aligned mint NAV (`navDep`).
    `navBefore + amount` is the post-credit pool NAV. -/
theorem deposit_pool_bounds (amount sharesBefore navBefore minted : Nat)
    (hS : 0 < sharesBefore) (hN : 0 < navBefore)
    (hm : minted = amount * sharesBefore / navBefore) :
    minted * navBefore ≤ amount * sharesBefore ∧
    sharesBefore * (navBefore + amount) ≥ (sharesBefore + minted) * navBefore ∧
    minted * (navBefore + amount) ≤ amount * (sharesBefore + minted) ∧
    minted * (navBefore + amount) / (sharesBefore + minted) ≤ amount := by
  have hFloor : minted * navBefore ≤ amount * sharesBefore := hm ▸ Nat.div_mul_le_self _ _
  have hNonDil := (LeanSVM.Verify.SharePoolAuto.deposit_floor_nonDilutive (Nat.le_refl navBefore) hm).2
  refine ⟨hFloor, ?_, ?_, hm ▸ LeanSVM.Verify.SharePoolAuto.floor_mint_postDeposit_redeem_le hS hN⟩
  · rw [Nat.mul_comm sharesBefore, Nat.mul_comm (sharesBefore + minted)]
    exact hNonDil
  · rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm minted amount]
    omega

/-- At share price 1 the swapped product `m * (N + A) ≤ A * S` fails. -/
theorem not_swapped_nav_product :
    ¬ ((1000 : Nat) * (1000 + 1000) ≤ 1000 * 1000) := by
  decide

end Percolator.Verify.AbstractExactVaultSpecAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAlgebra."
