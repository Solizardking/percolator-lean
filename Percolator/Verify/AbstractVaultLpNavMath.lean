import Percolator.Verify.AbstractVaultDepositNoDilution
import Percolator.Verify.AbstractOpenOwnerBase

/-!
Vault LP realized-equity NAV-per-share non-dilution arithmetic and small compiled
`PercolatorVault` gate helpers (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpNavMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition

/-- Realized equity of a Core portfolio account: free `capital` plus `totalLockedMm`. -/
def VaultRealizedEquity (a : ChainAcct) : Nat :=
  (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat

/-- Cross-multiplied exact non-decreasing realized NAV per share (`E / S ≤ E' / S'`). -/
def NavPerShareNonDecreasing (eqBefore eqAfter shBefore shAfter : Nat) : Prop :=
  shAfter * eqBefore ≤ shBefore * eqAfter

theorem navPerShare_nonDecreasing_refl (eq sh : Nat) :
    NavPerShareNonDecreasing eq eq sh sh :=
  Nat.le_refl _

theorem navPerShare_nonDecreasing_trans {e0 e1 e2 s0 s1 s2 : Nat}
    (hs1 : 0 < s1) (h01 : NavPerShareNonDecreasing e0 e1 s0 s1)
    (h12 : NavPerShareNonDecreasing e1 e2 s1 s2) :
    NavPerShareNonDecreasing e0 e2 s0 s2 := by
  unfold NavPerShareNonDecreasing at h01 h12 ⊢
  refine Nat.le_of_mul_le_mul_right ?_ hs1
  calc s2 * e0 * s1
      = s2 * (s1 * e0) := by ac_rfl
    _ ≤ s2 * (s0 * e1) := Nat.mul_le_mul_left s2 h01
    _ = s0 * (s2 * e1) := by ac_rfl
    _ ≤ s0 * (s1 * e2) := Nat.mul_le_mul_left s0 h12
    _ = s0 * e2 * s1 := by ac_rfl

/-- Floor-minted vault deposit never dilutes incumbent realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_deposit {amount shBefore eqBefore minted : Nat}
    (hS : 0 < shBefore) (hE : 0 < eqBefore) (hm : minted = amount * shBefore / eqBefore) :
    NavPerShareNonDecreasing eqBefore (eqBefore + amount) shBefore (shBefore + minted) :=
  (AbstractExactVaultSpecAlgebra.deposit_pool_bounds amount shBefore eqBefore minted hS hE hm).2.1

/-- Floor-minted vault deposit never dilutes incumbent realized NAV per share, including when
`loadFreshPvNav` uses `navDep ≥ eqBefore` (higher mark-inclusive deposit NAV mints fewer shares). -/
theorem navPerShare_nonDecreasing_of_deposit_ge {amount shBefore eqBefore navDep minted : Nat}
    (hLe : eqBefore ≤ navDep) (hm : minted = amount * shBefore / navDep) :
    NavPerShareNonDecreasing eqBefore (eqBefore + amount) shBefore (shBefore + minted) := by
  unfold NavPerShareNonDecreasing
  have hEq : minted * eqBefore ≤ amount * shBefore :=
    Nat.le_trans (Nat.mul_le_mul_left minted hLe) (hm ▸ Nat.div_mul_le_self (amount * shBefore) navDep)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm shBefore amount]
  omega

/-- Pro-rata floor withdrawal never dilutes remaining LPs' realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_withdraw {eqBefore shBefore burn payout : Nat}
    (hBurn : burn ≤ shBefore) (hPay : payout ≤ eqBefore)
    (hProRata : payout * shBefore ≤ burn * eqBefore) :
    NavPerShareNonDecreasing eqBefore (eqBefore - payout) shBefore (shBefore - burn) := by
  unfold NavPerShareNonDecreasing
  have hSubL := Nat.mul_le_mul_right eqBefore hBurn
  have hSubR := Nat.mul_le_mul_left shBefore hPay
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm shBefore payout]
  rw [Nat.mul_comm shBefore payout] at hSubR
  omega

/-- Pro-rata floor withdrawal priced against `cap ≤ eqBefore` (including `payout = 0` or mark-capped
withdrawal NAV) never dilutes remaining LPs' realized NAV per share. -/
theorem navPerShare_nonDecreasing_of_withdraw_le {eqBefore cap shBefore burn payout : Nat}
    (hCapLe : cap ≤ eqBefore) (hBurn : burn ≤ shBefore) (hPay : payout ≤ cap)
    (hProRata : payout * shBefore ≤ burn * cap) :
    NavPerShareNonDecreasing eqBefore (eqBefore - payout) shBefore (shBefore - burn) :=
  navPerShare_nonDecreasing_of_withdraw hBurn (Nat.le_trans hPay hCapLe)
    (Nat.le_trans hProRata (Nat.mul_le_mul_left burn hCapLe))

/-- Compiled `pvRequireExitGate` yields the exact post-withdraw `≤ 20%` IM exit gate. -/
theorem exit_gate_compiled_spec {fData : Ptr} {payout : UInt64} {s t : SvmState}
    (run : pvRequireExitGate fData payout s = .ok () t) :
    t = s ∧
    (s.readU64 (fData + PflOff.capital)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    (payout = 0 ∨ s.readU64 (fData + PflOff.totalIm) = 0 ∨
      (s.readU64 (fData + PflOff.totalIm)).toNat ≤
        ((s.readU64 (fData + PflOff.capital)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat) / 5) := by
  unfold pvRequireExitGate at run
  svm_symexec run
  refine ⟨hpost, hadd, ?_⟩
  rcases hreq with (hP0 | hIm0) | hLe
  · exact Or.inl hP0
  · exact Or.inr (Or.inl hIm0)
  · have hLeN := UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_div, MathAuto.toNat_add_eq hadd] at hLeN
    exact Or.inr (Or.inr hLeN)

#print axioms navPerShare_nonDecreasing_trans
#print axioms navPerShare_nonDecreasing_of_deposit
#print axioms navPerShare_nonDecreasing_of_deposit_ge
#print axioms navPerShare_nonDecreasing_of_withdraw
#print axioms navPerShare_nonDecreasing_of_withdraw_le
#print axioms exit_gate_compiled_spec

end Percolator.Verify.AbstractVaultLpNavMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpNavMath."
