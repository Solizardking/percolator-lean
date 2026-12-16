/-
  Percolator.Verify.PromiseGovernanceAndIncentives
  User-level promises of GovernanceModule and IncentivesModule.

  How to read this file. Each promise is one theorem whose statement is the conjunction of
    (a) small ledger-model facts proved here (sections 1 and 2), and
    (b) compiled-handler theorems of `AbstractGovernanceSpecs` / `AbstractIncentivesSpecs`, re-exported
        unchanged through `story_theorem` (the statement of conjunct `x` is literally the statement of `x`).
  The handler theorems are backward specs: a SUCCESSFUL instruction implies the listed checks and writes.
  Exit liveness (section 1) is therefore proved on the ledger model whose steps carry exactly those facts.
-/
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractIncentivesSpecs

namespace Percolator.Verify.PromiseGovernanceAndIncentives

open Percolator.Verify.AbstractExitGame Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs

/-! ## 1. Governance escrow as an exit game -/

/-- One voter's escrow as the owner sees it: locked `amount`, its `unlockSlot`, the cluster `slot`, and `paid`,
    the coins already returned to the owner. -/
structure Escrow where
  (amount unlockSlot slot paid : Nat)

/-- A vote by the owner (`VoteCast`): it is only accepted while the proposal is open (`slot < votingEnd`, the
    compiled guard), principal and payouts are untouched, the slot does not move, and the lock moves to exactly
    `max(unlockSlot, votingEnd)`. So right after a vote the escrow is LOCKED: `t.slot < t.unlockSlot`. -/
def Voted (votingEnd : Nat) (s t : Escrow) : Prop :=
  s.slot < votingEnd ∧ t.amount = s.amount ∧ t.paid = s.paid ∧ t.slot = s.slot ∧
    t.unlockSlot = max s.unlockSlot votingEnd

/-- Waiting out the lock: the clock moves forward from `t.slot` to a slot at or past the lock, and nothing else
    in the escrow changes. This is the only step between a vote and the exit game. -/
def AdvanceSlot (t u : Escrow) : Prop :=
  u.amount = t.amount ∧ u.paid = t.paid ∧ u.unlockSlot = t.unlockSlot ∧ t.slot ≤ u.slot ∧ t.unlockSlot ≤ u.slot

/-- Exit game of an escrow whose lock has expired.
    - `env`: any transactions the owner did not sign. By `WritesOnly.escrow_kept` and the owner-signature checks
      of `Locked`, `VoteCast` and `Unlocked` they change neither `amount` nor `unlockSlot`, so only time passes.
    - owner command: unlock the whole observed amount. `ready` is the guard of `Unlocked` (positive amount within
      the escrow, lock expired), `result` is the exact debit of `Exited`, and the fee is zero.
    - `goal`: the escrow is empty, which is the precondition of `CloseVoteEscrow`. -/
def govExit : Game Escrow Nat Nat where
  inv := fun s => s.unlockSlot ≤ s.slot
  goal := fun s => s.amount = 0
  observe := fun s => s.amount
  choose := id
  rank := fun s => s.amount
  env := fun s t => t.amount = s.amount ∧ t.unlockSlot = s.unlockSlot ∧ t.paid = s.paid ∧ s.slot ≤ t.slot
  ready := fun s a => 0 < a ∧ a ≤ s.amount ∧ s.unlockSlot ≤ s.slot
  result := fun t a u fee => u = { t with amount := t.amount - a, paid := t.paid + a } ∧ fee = 0
  cap := 0

/-- The owner can always move: whatever unsigned transactions interleave, the unlock is enabled, costs nothing
    and empties the escrow in one turn. -/
theorem govExit_contract : Contract govExit where
  zero := fun _ _ h => h
  available := fun s ok live => ⟨Nat.pos_of_ne_zero live, Nat.le_refl _, ok⟩
  quiet := fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  closed := fun s t ok env => by
    simp only [govExit] at ok env ⊢
    omega
  sticky := fun s t _ done env => by
    simp only [govExit] at done env ⊢
    omega
  decision := fun _ _ _ _ _ => ⟨_, 0, .mk ⟨rfl, rfl⟩⟩
  decrease := fun s t u fee ok _ env step => by
    simp only [govExit, id] at ok env step ⊢
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨?_, Nat.le_refl _, Or.inl ?_⟩
    all_goals dsimp only
    all_goals omega

/-- Non-confiscation: `paid + amount` (everything the owner has received or can still withdraw) never drops,
    and at the goal it has all been paid. -/
theorem govExit_value : ValueContract govExit (fun s => s.paid) (fun s => s.paid + s.amount) where
  env_lb := fun s t _ env => by
    simp only [govExit] at env
    omega
  step_lb := fun s t u fee _ _ env step => by
    simp only [govExit, id] at env step
    obtain ⟨rfl, -⟩ := step
    dsimp only
    omega
  goal_val := fun s _ done => by
    simp only [govExit] at done
    omega

/-- **Unlock liveness with full principal.** Three connected steps: a vote `s → t` cast while the proposal is
    open, a wait `t → u` until the lock set by that vote, then the exit game from `u`. The wait is strictly
    necessary (`t.slot < u.slot`, because the vote guard gives `t.slot < votingEnd ≤ t.unlockSlot`). From `u`
    the owner has a play, against any interleaving of unsigned transactions, that ends with an empty escrow,
    zero fees, and every coin that was in the escrow before the vote (plus everything paid before) paid out. -/
theorem gov_vote_then_full_exit {votingEnd : Nat} {s t u : Escrow} (vote : Voted votingEnd s t)
    (wait : AdvanceSlot t u) : ∃ z cost, Play govExit u u.amount z cost ∧ z.amount = 0 ∧ cost = 0 ∧
      s.paid + s.amount ≤ z.paid ∧ t.slot < u.slot := by
  obtain ⟨isOpen, amountKept, paidKept, slotKept, lock⟩ := vote
  obtain ⟨amountSame, paidSame, lockSame, -, reached⟩ := wait
  have expired : u.unlockSlot ≤ u.slot := lockSame ▸ reached
  obtain ⟨z, cost, play, -, -⟩ := playable_at_rank govExit govExit_contract u expired
  obtain ⟨done, fee, floor⟩ := valued_play_bound govExit govExit_contract govExit_value play expired
    (Nat.le_refl _)
  exact ⟨z, cost, play, done, Nat.le_zero.mp (Nat.mul_zero u.amount ▸ fee), by omega, by omega⟩

/-- A vote can only postpone the exit to the end of the voting window it joined, never beyond. -/
theorem gov_vote_lock_bounded {votingEnd : Nat} {s t : Escrow} (vote : Voted votingEnd s t)
    (wasOpen : s.unlockSlot ≤ s.slot) : t.unlockSlot ≤ max t.slot votingEnd := by
  obtain ⟨-, -, -, slotKept, lock⟩ := vote
  omega

/-! ## 2. Non-vacuous witnesses -/

/-- A concrete escrow history, every step starting from the state the previous one ended in: 30 coins with an
    open lock at slot 2, a vote on a proposal ending at slot 5 (allowed, `2 < 5`, and it locks until 5), a wait
    from slot 2 to slot 9, then the one-turn exit play returns all 30 coins at zero fee. The first two conjuncts
    are exactly the hypotheses of `gov_vote_then_full_exit`, so that theorem is not vacuous. Voting at slot 9
    is refused, and without the wait the voted escrow is still locked. -/
theorem gov_exit_witness :
    Voted 5 ⟨30, 0, 2, 0⟩ ⟨30, 5, 2, 0⟩ ∧ AdvanceSlot ⟨30, 5, 2, 0⟩ ⟨30, 5, 9, 0⟩ ∧
    Play govExit ⟨30, 5, 9, 0⟩ 30 ⟨0, 5, 9, 30⟩ 0 ∧ govExit.goal ⟨0, 5, 9, 30⟩ ∧
    (¬ ∃ t, Voted 5 ⟨30, 0, 9, 0⟩ t) ∧ ¬ govExit.inv ⟨30, 5, 2, 0⟩ := by
  refine ⟨by simp [Voted], by simp [AdvanceSlot], ?_, rfl, fun ⟨_, late, _⟩ => absurd late (by decide),
    by simp [govExit]⟩
  exact .turn (g := govExit) (s := .mk 30 5 9 0) (t := .mk 30 5 9 0) (u := .mk 0 5 9 30) (fee := 0) (n := 29)
    (rest := 0) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (.stop _ 29 rfl)

/-- A concrete realm ledger (`EscrowTrace`): two voters lock 30 and 12, the first unlocks 20. The vault then
    holds 22 and covers both remaining escrows (10 and 12) at once. -/
theorem gov_escrow_ledger_witness : ∃ ledger : Nat → Nat, EscrowTrace 22 ledger ∧ ledger 0 = 10 ∧ ledger 1 = 12 ∧
    sumTo ledger 2 ≤ 22 :=
  have trace := (((EscrowTrace.genesis 0).lock 0 30).lock 1 12).unlock 0 20 (by decide)
  ⟨_, trace, by decide, by decide, (gov_escrow_solvency_trace trace).1 2⟩

/-- A concrete incentives claim history (`TargetClaimTrace`): targets 0 and 1 with caps 60 and 40 claim 50, 40
    and 10. The running total is exactly 100, each target sits at or below its cap, and a further atom for
    target 1 exceeds its cap. -/
theorem inc_claim_ledger_witness : ∃ minted : Nat → Nat,
    TargetClaimTrace [0, 1] (fun t => if t = 0 then 60 else 40) minted 100 ∧ minted 0 = 60 ∧ minted 1 = 40 ∧
    ¬ minted 1 + 1 ≤ 40 :=
  have trace := ((TargetClaimTrace.nil (keys := [0, 1]) (cap := fun t => if t = 0 then 60 else 40)).claim 0 50
    (by decide) (by decide)).claim 1 40 (by decide) (by decide) |>.claim 0 10 (by decide) (by decide)
  ⟨_, trace, by decide, by decide, by decide⟩

/-! ## 3. The three promises -/

/-- **Governance timelocked escrow and unlock liveness.** Conjuncts, in order:
    1. `govExit_contract`, 2. `govExit_value`, 3. `gov_vote_then_full_exit`, 4. `gov_vote_lock_bounded`: on the
       escrow ledger a vote (only possible before `votingEnd`) locks the escrow, and after waiting until the
       lock the owner always has a zero-fee exit of the full principal. A vote sets the lock to exactly
       `max(oldUnlock, votingEnd)`: never beyond its own voting window, and an existing longer lock survives.
    5. `gov_lock_credits_exact_amount`: a successful `LockVoteCoins` is voter-signed, pays into the vault pinned
       in the realm and credits the escrow by the exact amount. The recorded owner is the signer.
    6. `gov_lock_fresh_escrow_requires_escrow_signer`: nobody can open an escrow account for someone else.
    7. `gov_castVote_no_double_vote_and_locks_past_end`: `CastVote` is CPI-free, owner-signed, keeps `amount`
       and `owner`, and sets the lock to exactly `max(unlockSlot, votingEndSlot)`.
    8. `gov_unlock_owner_only_and_disjoint_from_voting`: a successful `UnlockVoteCoins` needed only the owner's
       signature and `unlockSlot ≤ slot`, and debits the escrow by the exact amount paid out of the vault.
    9. `gov_closeVoteEscrow_owner_signed_and_drains`: closing needs the owner, an empty escrow, an expired lock.
    10. `gov_escrow_solvency_trace`: the single vault covers the sum of all escrows after any lock/unlock history.
    11. `gov_no_mint_authority_or_treasury`: the only token CPIs are the SPL transfers of lock and unlock, and
       init, proposal creation, voting and finalization are CPI-free. (`AllocVoteRecord` also invokes the
       System program, see `gov_record_lifecycle_sound`.) -/
story_theorem gov_lock_vote_unlock_promise := govExit_contract ∧ govExit_value ∧ gov_vote_then_full_exit ∧
  gov_vote_lock_bounded ∧ gov_lock_credits_exact_amount ∧ gov_lock_fresh_escrow_requires_escrow_signer ∧
  gov_castVote_no_double_vote_and_locks_past_end ∧ gov_unlock_owner_only_and_disjoint_from_voting ∧
  gov_closeVoteEscrow_owner_signed_and_drains ∧ gov_escrow_solvency_trace ∧ gov_no_mint_authority_or_treasury

/-- **Governance vote accounting and veto safety.** Conjuncts, in order:
    1. `gov_castVote_no_double_vote_and_locks_past_end`: a vote adds exactly the escrow `amount` to `yesVotes`
       (weight equals locked coins, never more), needs the unused vote record at the canonical address of
       `(proposal, voter)`, and marks it voted.
    2. `canonicalPda_unique`: one `(proposal, voter)` pair has one record address, so no second vote.
    3. `gov_finalize_requires_strict_majority_and_window`, 4. `strictMajority_iff`: passing needs
       `2 * yes > max(snapshot, live)` inside the window, and finalization writes only the proposal.
    5. `gov_veto_requires_strict_veto_majority_and_window`, 6. `strictVetoMajority_iff`: a veto needs a strict
       majority that also beats the original yes votes, and writes no escrow.
    7. `gov_participation_risk_free`: no instruction reduces or redirects another voter's escrow. -/
story_theorem gov_vote_weight_and_veto_sound := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_finalize_requires_strict_majority_and_window ∧ strictMajority_iff ∧
  gov_veto_requires_strict_veto_majority_and_window ∧ strictVetoMajority_iff ∧ gov_participation_risk_free

/-- **Record lifecycle cannot reopen a vote** (second half of vote accounting, stated separately to keep each
    statement small). Conjuncts, in order:
    1. `gov_allocVoteRecord_system_only_and_canonical_pda`: allocating a vote record invokes the System program
       (a non-token CPI) and no token program, at the canonical record address.
    2. `gov_closeVoteRecord_owner_signed_and_drains`, 3. `gov_closeVoteRecord_later_slots_cannot_cast`: only its
       voter closes a vote record, and for a live proposal only after voting ended, so no later vote on that
       proposal can follow the close.
    4. `gov_closeProposal_drains_after_finalize_window`, 5. `gov_closeProposal_later_slots_cannot_finalize`:
       closing a proposal happens after its window and cannot be used to finalize later. -/
story_theorem gov_record_lifecycle_sound := gov_allocVoteRecord_system_only_and_canonical_pda ∧
  gov_closeVoteRecord_owner_signed_and_drains ∧ gov_closeVoteRecord_later_slots_cannot_cast ∧
  gov_closeProposal_drains_after_finalize_window ∧ gov_closeProposal_later_slots_cannot_finalize

/-- **Incentives registry, receipt and claim conservation.** Rewards are MINTED against a schedule (there is no
    pre-funded pool), so conservation is a cap on issuance. Conjuncts, in order:
    1. `incentives_target_indexed_global_issuance`: over any number and order of claims across registered
       targets, the total paid equals the per-target sum, which is at most the summed target caps, at most the
       epoch budget, at most the base schedule.
    2. `incentives_registry_trace_global_cap`: from genesis, any sequence of target insertions, reweights and
       vetoes keeps total weight within 100% and the summed target caps within the epoch budget.
    3. `incentives_cumulative_issuance_bounded`: issuance summed over epochs stays under the schedule total.
    4. `incentives_claimEpoch_strictly_bounded`: the compiled `ClaimEpoch` enforces the per-pool cap.
    5. `incentives_initEpochPool_cap_within_schedule`: an epoch pool is born with a cap inside the schedule.
    6. `incentives_receipt_no_fake_and_no_double_spend`: a receipt must be owned by the target's pinned receipt
       program with the exact size and live magic, its checkpoint and pool sit at canonical addresses, and a
       claim needs `hasClaimed = 0` and sets it.
    7. `submitReceipt_requires_owner_signer`, 8. `incentives_submitReceipt_readonly_and_anti_double_count`:
       submission is signed by the receipt owner, leaves the receipt untouched and never counts slots twice.
    9. `incentives_only_cpi_is_capped_mint`: the program's only token CPI is the capped mint.
    10. `incentives_applyGov_cpi_free_timelocked_and_schedule_immutable`: a parameter update is CPI-free, needs a
       passed proposal of the pinned governance program and an unused replay marker (which it then sets), and
       is a timelocked write that cannot change the emission schedule.
    11. `incentives_applyGov_rejects_vetoed`: a vetoed proposal never applies.
    12. `incentives_closeAppliedProposal_later_slots_cannot_reapply`: the replay marker closes only after the
       apply deadline, so closing it does not allow a second application. -/
story_theorem inc_registry_claim_conserved := incentives_target_indexed_global_issuance ∧
  incentives_registry_trace_global_cap ∧ incentives_cumulative_issuance_bounded ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_initEpochPool_cap_within_schedule ∧
  incentives_receipt_no_fake_and_no_double_spend ∧ submitReceipt_requires_owner_signer ∧
  incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_only_cpi_is_capped_mint ∧ incentives_applyGov_cpi_free_timelocked_and_schedule_immutable ∧
  incentives_applyGov_rejects_vetoed ∧ incentives_closeAppliedProposal_later_slots_cannot_reapply

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovernanceAndIncentives."

end Percolator.Verify.PromiseGovernanceAndIncentives
