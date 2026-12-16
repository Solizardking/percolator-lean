import LeanSVM.Verify
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.StructFrameAuto
import Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-- Sum of `f 0 .. f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n
theorem sumTo_update (f : Nat → Nat) (e v n : Nat) :
    sumTo (fun x => if x = e then v else f x) n + (if e < n then f e else 0) =
      sumTo f n + if e < n then v else 0 := by
  induction n with grind [sumTo]
theorem sumTo_mono (f : Nat → Nat) {n m : Nat} (le : n ≤ m) : sumTo f n ≤ sumTo f m := by
  induction le with grind [sumTo]
/-! ## 5. Governance theorems -/
/-- `strictMajority` is exactly the natural-number strict majority `2 * yes > max(snapshot, live)`. -/
theorem strictMajority_iff (yes snapshot live : UInt64) :
    strictMajority yes snapshot live = true ↔ max snapshot.toNat live.toNat < 2 * yes.toNat := by
  simp only [strictMajority, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
    UInt64.reduceToNat, maxU64_toNat]
  omega
/-- `strictVetoMajority` requires positive supply, strict `> 50%` of `max(snapshot, live)`,
    and strictly more votes than `min(origYes, max(snapshot, live) - 1)`. -/
theorem strictVetoMajority_iff (vetoYes snapshot live origYes : UInt64) :
    strictVetoMajority vetoYes snapshot live origYes = true ↔
    0 < max snapshot.toNat live.toNat ∧
    max snapshot.toNat live.toNat / 2 < vetoYes.toNat ∧
    min origYes.toNat (max snapshot.toNat live.toNat - 1) < vetoYes.toNat := by
  simp only [strictVetoMajority, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    maxU64_toNat, minU64_toNat, UInt64.toNat_div, UInt64.reduceToNat]
  grind [maxU64_toNat, UInt64.toNat_sub_of_le, UInt64.le_iff_toNat_le]
/-- Unanimous proposals (`origYes ≥ supply`) can still be vetoed by a unanimous veto (`vetoYes ≥ supply`),
    and zero supply always rejects. -/
theorem strictVetoMajority_edge_cases (vetoYes snapshot live origYes : UInt64) :
    (max snapshot.toNat live.toNat = 0 → strictVetoMajority vetoYes snapshot live origYes = false) ∧
    (0 < max snapshot.toNat live.toNat → origYes.toNat < max snapshot.toNat live.toNat →
      strictVetoMajority vetoYes snapshot live origYes = true → origYes.toNat < vetoYes.toNat) ∧
    (0 < max snapshot.toNat live.toNat → max snapshot.toNat live.toNat ≤ origYes.toNat →
      (strictVetoMajority vetoYes snapshot live origYes = true ↔
        max snapshot.toNat live.toNat ≤ vetoYes.toNat)) := by
  rw [← Bool.not_eq_true, strictVetoMajority_iff]
  omega
/-- Vault balance and escrow ledger of one realm after any sequence of locks and unlocks. Each step carries
    exactly what `gov_lock_credits_exact_amount` and `gov_unlock_owner_only_and_disjoint_from_voting` prove of the
    compiled handlers: a lock credits one escrow by the amount it transfers into the pinned vault, and an unlock
    debits one escrow by the amount it transfers out, never more than that escrow holds. The vault column is the
    SPL balance under the standard `TransferChecked` semantics, which this model assumes. `donated` covers coins
    sent to the vault outside the program. -/
inductive EscrowTrace : Nat → (Nat → Nat) → Prop
  | genesis (donated : Nat) : EscrowTrace donated fun _ => 0
  | lock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger →
      EscrowTrace (vault + amount) fun x => if x = i then ledger i + amount else ledger x
  | unlock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger → amount ≤ ledger i →
      EscrowTrace (vault - amount) fun x => if x = i then ledger i - amount else ledger x
/-- Full-reserve escrow: after any sequence of locks and unlocks, the vault holds at least the sum of every
    finite set of escrow balances, so all voters can exit their whole principal at once, and in particular each
    single escrow is covered. -/
theorem gov_escrow_solvency_trace {vault : Nat} {ledger : Nat → Nat} (trace : EscrowTrace vault ledger) :
    (∀ n, sumTo ledger n ≤ vault) ∧ ∀ i, ledger i ≤ vault := by
  have sums (n : Nat) : sumTo ledger n ≤ vault := by
    induction trace generalizing n with
    | genesis donated => exact Nat.rec (Nat.zero_le _) (fun _ ih => ih) n
    | @lock _ ledger i amount _ ih => grind [sumTo_update ledger i (ledger i + amount) n]
    | @unlock _ ledger i amount _ held ih =>
      have whole : sumTo ledger i + ledger i ≤ _ := ih (i + 1)
      have widen := sumTo_mono ledger (n := n) (m := i)
      grind [sumTo_update ledger i (ledger i - amount) n]
  exact ⟨sums, fun i => Nat.le_trans (Nat.le_add_left ..) (sums (i + 1))⟩
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
