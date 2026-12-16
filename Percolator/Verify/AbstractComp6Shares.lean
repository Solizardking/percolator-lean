/-
  Percolator.Verify.AbstractComp6Shares
  Paired (`CompWorld`) forward simulations for `PercolatorVault`, `OracleAdapter` and `OracleAmmMatcher`,
  the share-safety invariant preserved by every queue update, and the delayed-exit payout floor (Issue #176).

  `ShareSafe` says every tracked receipt queues at most the shares it holds. It is a property of the share
  projection alone, so it is independent of Core's `TierAInv`. `exit_floor` is the Layer-2 payout bound of a
  delayed exit `min live ⌊burn · exitCap / pending⌋` (the compiled formula of
  `TypedInsuranceSpecs.compiled_withdraw_exact_payout`) read off a `ShareSafe` receipt.
-/
import Percolator.Verify.AbstractComp6Ops
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6Shares

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCompQueueShares
open Percolator.Verify.AbstractCompLpOps Percolator.Verify.AbstractComp6Ops

/-! ## 1. Paired Forward Simulations for Programs 4, 5 and 6 -/

/-- Share side of every compiled vault queue step: an exact vault queue update. -/
theorem compiled_vault_shares {coreProgId vaultProgId : Pubkey} {hCpi : VerifyCpiHandler}
    {track : List Pubkey} {c c' : AccountDb} (hT : vaultProgId ∈ track)
    (hStep : CompiledVaultStep coreProgId vaultProgId hCpi c c') :
    VaultQueueUpd (sharesOf track c) (sharesOf track c') := by
  cases hStep with
  | queueOp isCancel _ _ hB hRun => exact vault_queue_op_shares isCancel hT hB hRun

theorem compiled_vault_refinesS (coreProgId vaultProgId : Pubkey) (hCpi : VerifyCpiHandler)
    {track : List Pubkey} (hT : vaultProgId ∈ track) :
    RefinesStep (AbsRelS coreProgId track) (CompiledVaultStep coreProgId vaultProgId hCpi)
      (PairStep AbstractVaultStep VaultQueueUpd) :=
  refines_pair (compiled_vault_refines coreProgId vaultProgId hCpi) fun _ _ h => compiled_vault_shares hT h

/-- `OracleAdapter` writes one adapter-owned account, so an untracked adapter leaves all shares unchanged. -/
theorem compiled_oracleAdapter_refinesS (coreProgId adpProgId : Pubkey) (hCpi : VerifyCpiHandler)
    {track : List Pubkey} (hN : adpProgId ∉ track) :
    RefinesStep (AbsRelS coreProgId track) (CompiledOracleAdapterStep coreProgId adpProgId hCpi)
      (PairStep AbstractOracleAdapterStep ShareId) :=
  refines_pair (compiled_oracleAdapter_refines coreProgId adpProgId hCpi) fun _ _ h =>
    sharesOf_of_oneWrite (compiled_oracleAdapter_oneWrite h).1 hN

/-- `OracleAmmMatcher` writes one matcher-owned account, so an untracked matcher leaves all shares unchanged. -/
theorem compiled_matcher_refinesS (coreProgId matcherProgId : Pubkey) (hCpi : VerifyCpiHandler)
    {track : List Pubkey} (hN : matcherProgId ∉ track) :
    RefinesStep (AbsRelS coreProgId track) (CompiledMatcherStep coreProgId matcherProgId hCpi)
      (PairStep AbstractMatcherStep ShareId) :=
  refines_pair (compiled_matcher_refines coreProgId matcherProgId hCpi) fun _ _ h =>
    sharesOf_of_oneWrite (compiled_matcher_oneWrite h).1 hN

/-- A Core-side forward simulation with a concrete share frame lifts to `CompWorld` with `ShareId`. -/
theorem refines_shareFrame {progId : Pubkey} {track : List Pubkey} {C : AccountDb → AccountDb → Prop}
    {A : AbstractWorld → AbstractWorld → Prop} (hA : RefinesStep (AbsRel progId) C A) :
    RefinesStep (AbsRelS progId track) (fun c c' => C c c' ∧ sharesOf track c' = sharesOf track c)
      (PairStep A ShareId) :=
  refines_pair (fun c c' w hR h => hA c c' w hR h.1) fun _ _ h => h.2

/-! ## 2. Share Safety: Every Receipt Queues at Most the Shares It Holds -/

/-- Share-ledger safety of the companion projection. -/
def ShareSafe (sh : Shares) : Prop := ∀ k r, sh k = some r → r.isReceipt → r.pending ≤ r.shares

theorem shareSafe_shareId {sh sh' : Shares} (hS : ShareSafe sh) (h : ShareId sh sh') : ShareSafe sh' :=
  (show sh' = sh from h) ▸ hS

theorem shareSafe_insQueue {sh sh' : Shares} (hS : ShareSafe sh) (h : InsQueueUpd sh sh') : ShareSafe sh' := by
  obtain ⟨rec, r, p', e', _, _, hLe, rfl⟩ := h
  intro k r' hk hRec
  by_cases hEq : k = rec
  · subst hEq
    rw [mapUpdate_self] at hk
    cases Option.some.inj hk
    exact hLe
  · exact hS k r' ((mapUpdate_ne _ _ hEq).symm.trans hk) hRec

theorem shareSafe_vaultQueue {sh sh' : Shares} (hS : ShareSafe sh) (h : VaultQueueUpd sh sh') :
    ShareSafe sh' := by
  obtain ⟨v, rec, rv, r, t', p', e', _, hKv, _, _, _, hLe, _, rfl⟩ := h
  intro k r' hk hRec
  by_cases hEq : k = rec
  · subst hEq
    rw [mapUpdate_self] at hk
    cases Option.some.inj hk
    exact hLe
  · rw [mapUpdate_ne _ _ hEq] at hk
    by_cases hV : k = v
    · subst hV
      rw [mapUpdate_self] at hk
      cases Option.some.inj hk
      exact absurd hRec (by simp [ShareRec.isReceipt, hKv])
    · exact hS k r' ((mapUpdate_ne _ _ hV).symm.trans hk) hRec

/-! ## 3. Delayed-Exit Payout Floor over the Share Projection -/

/-- Layer-2 delayed-exit payout: the live pro-rata payout capped by the request-time snapshot. -/
def exitPayout (burn live exitCap pending : Nat) : Nat := min live (burn * exitCap / pending)

/-- **Exit floor**: on a `ShareSafe` projection, burning `burn ≤ pending` queued shares of a receipt is
    covered by the receipt's shares, never pays more than the snapshot `exitCap`, and pays at least
    `⌊burn · exitCap / pending⌋` whenever the live pro-rata payout has not fallen below that cap. -/
theorem exit_floor {sh : Shares} (hS : ShareSafe sh) {k : Pubkey} {r : ShareRec} (hr : sh k = some r)
    (hRec : r.isReceipt) {burn live : Nat} (hB : burn ≤ r.pending)
    (hLive : burn * r.exitCap / r.pending ≤ live) :
    burn ≤ r.shares ∧ burn * r.exitCap / r.pending ≤ exitPayout burn live r.exitCap r.pending ∧
      exitPayout burn live r.exitCap r.pending ≤ r.exitCap := by
  have hCap : burn * r.exitCap / r.pending ≤ r.exitCap :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right r.exitCap hB)
  exact ⟨Nat.le_trans hB (hS k r hr hRec), Nat.le_min.mpr ⟨hLive, Nat.le_refl _⟩,
    Nat.le_trans (Nat.min_le_right _ _) hCap⟩

/-- A full burn of the queue pays exactly the snapshot `exitCap` under the same live-payout condition. -/
theorem exit_floor_full {r : ShareRec} {live : Nat} (hPos : 0 < r.pending) (hLive : r.exitCap ≤ live) :
    exitPayout r.pending live r.exitCap r.pending = r.exitCap := by
  unfold exitPayout
  rw [Nat.mul_div_cancel_left _ hPos]
  exact Nat.min_eq_right hLive

/-! ## 4. Separating Share Maps -/

/-- One receipt that queues more shares than it holds. -/
def badReceipt : ShareRec := ⟨Pubkey.zero, .insReceipt, Pubkey.zero, 0, 1, 0⟩

/-- A share map that violates `ShareSafe` (used to separate `LpExitSafeInv` from `TierAInv`). -/
def badShares : Shares := fun _ => some badReceipt

theorem badShares_not_safe : ¬ ShareSafe badShares := fun h =>
  absurd (h Pubkey.zero badReceipt rfl (Or.inl rfl)) (by decide)

/-- The empty share map is `ShareSafe`. -/
theorem shareSafe_empty : ShareSafe (fun _ => none) := fun _ _ h => nomatch h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6Shares."
end Percolator.Verify.AbstractComp6Shares
