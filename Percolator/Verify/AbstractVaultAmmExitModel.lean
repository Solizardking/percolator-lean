import LeanSVM.Verify.Hygiene

/-! Vault AMM exit (issue 91), pure model: the exact Nat trigger, its `UInt64` guard forms, the dust bounds and
the abstract pending-share ledger. Nothing here needs symbolic execution. -/

namespace Percolator.Verify.AbstractVaultAmmExit

/-- Exact Nat trigger: pending value exceeds free cash, or post-exit equity is below `5 * totalIm`. -/
def Trigger (pend tot free locked im : Nat) : Prop :=
  free < pend * (free + locked) / tot ∨ free + locked - pend * (free + locked) / tot < 5 * im

theorem vault_amm_exit_trigger_iff (pendVal freeCap totIm remEq : UInt64) :
    (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) ↔
      (freeCap.toNat < pendVal.toNat ∨ remEq.toNat < 5 * totIm.toNat) := by
  grind

theorem vault_amm_exit_cancel_guard_iff (pendVal freeCap totIm remEq : UInt64) :
    (pendVal ≤ freeCap ∧ (totIm = 0 ∨ totIm ≤ remEq / 5)) ↔
      ¬ (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) := by
  grind

theorem trigger_iff_guard {a b pv : UInt64} {pend tot im : Nat} (hadd : a.toNat + b.toNat < 2 ^ 64)
    (hval : pv.toNat = pend * (a.toNat + b.toNat) / tot) :
    Trigger pend tot a.toNat b.toNat im ↔
      (a.toNat < pv.toNat ∨ (if a + b ≥ pv then a + b - pv else 0).toNat < 5 * im) := by
  grind [Trigger]

/-- Dust resistance from cash plus explicit IM headroom: no trigger. -/
theorem dust_no_trigger_of_headroom {pend tot free locked im : Nat} (_htot : 0 < tot)
    (cash : pend * (free + locked) / tot ≤ free)
    (imRoom : 5 * im + pend * (free + locked) / tot ≤ free + locked) : ¬ Trigger pend tot free locked im := by
  grind [Trigger]

/-- Small enough pending shares (`pend * equity < (free + 1) * totalShares`) keep the value within free cash. -/
theorem dust_value_le_free {pend tot free locked : Nat} (htot : 0 < tot)
    (small : pend * (free + locked) < (free + 1) * tot) : pend * (free + locked) / tot ≤ free := by
  have := (Nat.div_lt_iff_lt_mul htot).mpr small
  omega

/-- Ledger of one vault: `total` is `totalPendingShares`, `recs` the receipts' `pendingWithdrawShares`. -/
structure Ledger where
  total : Nat
  recs : List Nat

/-- One vault instruction. Only Ops 3, 5, 6 store `totalPendingShares` (the source has no other store), so
    Ops 1, 4, 7, 8 and a top-up `DepositVault` are `frame` steps, and `InitVault` yields the initial ledger. -/
inductive Step : Ledger → Ledger → Prop
  | frame (L : Ledger) : Step L L
  | openReceipt (t : Nat) (rs : List Nat) : Step ⟨t, rs⟩ ⟨t, 0 :: rs⟩
  | request (t r : Nat) (a b : List Nat) : Step ⟨t, a ++ 0 :: b⟩ ⟨t + r, a ++ r :: b⟩
  | cancel (t p : Nat) (a b : List Nat) : Step ⟨t, a ++ p :: b⟩ ⟨t - p, a ++ 0 :: b⟩
  | withdraw (t p burn : Nat) (a b : List Nat) :
      Step ⟨t, a ++ p :: b⟩ ⟨t - min burn p, a ++ (p - min burn p) :: b⟩
  | close (t : Nat) (a b : List Nat) : Step ⟨t, a ++ 0 :: b⟩ ⟨t, a ++ b⟩

/-- Ledgers reachable from a fresh `InitVault`. -/
inductive Reach : Ledger → Prop
  | init : Reach ⟨0, []⟩
  | step {L L' : Ledger} : Reach L → Step L L' → Reach L'

/-- Conservation on the abstract vault ledger model: `Reach` is built from `Step`, which mirrors the three compiled
    vault-side deltas of `vault_pending_deltas_compiled` (Ops 3, 5, 6). It proves `totalPendingShares` equals the sum
    of the receipts' `pendingWithdrawShares` on that model only. A refinement from the compiled receipt map (the
    on-chain receipt accounts) to `Ledger` is separate work and is not proved here. -/
theorem vault_totalPendingShares_conserved {L : Ledger} (reach : Reach L) : L.total = L.recs.sum := by
  induction reach with
  | init => rfl
  | step _ st ih =>
    cases st
    all_goals try simp only [List.sum_append, List.sum_cons] at ih ⊢
    all_goals omega

end Percolator.Verify.AbstractVaultAmmExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultAmmExit."
