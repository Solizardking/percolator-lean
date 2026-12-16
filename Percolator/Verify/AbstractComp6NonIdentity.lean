/-
  Percolator.Verify.AbstractComp6NonIdentity
  Non-identity witnesses for the 6-program relation over `CompWorld` (Issue #176).

  On the bare `AbstractWorld`, `Percolator6Rel` collapsed to `AbstractCore21Step ∨ w' = w` and every
  `PercolatorVault` / `OracleAdapter` / `OracleAmmMatcher` step was the identity. Over `CompWorld` an
  `InsuranceLp` queue step and a `PercolatorVault` queue step change the share projection, so both collapses
  are refuted by explicit steps. `AbstractCompQueueShares.ins_request_pending_exact` is the matching
  compiled statement for `InsuranceModule` Op 4.
-/
import Percolator.Verify.AbstractComp6Demo
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6NonIdentity

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCompLpOps
open Percolator.Verify.AbstractComp6Ops Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCompQueueShares Percolator.Verify.AbstractComp6Shares
open Percolator.Verify.AbstractComp6Demo

/-- An insurance receipt holding 5 shares with an empty queue. -/
def idleReceipt : ShareRec := ⟨Pubkey.zero, .insReceipt, Pubkey.zero, 5, 0, 0⟩

/-- A vault with 10 shares and no queued shares, and one of its receipts holding 5 shares. -/
def idleVault : ShareRec := ⟨Pubkey.zero, .vault, Pubkey.zero, 10, 0, 0⟩
def vaultRecKey : Pubkey := ⟨1, 0, 0, 0⟩
def idleVaultReceipt : ShareRec := ⟨Pubkey.zero, .vaultReceipt, Pubkey.zero, 5, 0, 0⟩
def vaultShares : Shares := mapUpdate (mapUpdate (fun _ => none) Pubkey.zero idleVault) vaultRecKey idleVaultReceipt

/-- **`Percolator6Rel` no longer collapses to `Core 21-op ∨ identity`**: for every Core world `w` there is a
    6-program step from a `CompWorld` over `w` that is neither a Core 21-op step nor the identity. It is an
    `InsuranceLp` request queueing 3 of a receipt's 5 shares against a snapshot of 7. -/
theorem percolator6Rel_not_core21_or_eq (dexKey : Pubkey) (w : AbstractWorld) :
    ∃ x x' : CompWorld, x.core = w ∧ Percolator6Rel dexKey x x' ∧
      ¬ (PairStep (AbstractCore21Step dexKey) ShareId x x' ∨ x' = x) := by
  have hNe : mapUpdate (fun _ => some idleReceipt) Pubkey.zero { idleReceipt with pending := 3, exitCap := 7 } ≠
      (fun _ => some idleReceipt) := insQueueUpd_ne rfl (by decide)
  refine ⟨⟨w, fun _ => some idleReceipt⟩,
    ⟨w, mapUpdate (fun _ => some idleReceipt) Pubkey.zero { idleReceipt with pending := 3, exitCap := 7 }⟩, rfl,
    Or.inr (Or.inl ⟨.mk (.requestWithdraw .insurance Pubkey.zero Pubkey.zero 3 5 1) ⟨by decide, by decide, rfl⟩,
      Pubkey.zero, idleReceipt, 3, 7, rfl, rfl, by decide, rfl⟩), fun h => ?_⟩
  rcases h with hC | hEq
  · exact hNe hC.2
  · exact hNe (congrArg CompWorld.shares hEq)

/-- **Companion steps are no longer all identities**: a `PercolatorVault` request step that queues 3 of a
    receipt's 5 shares moves both the receipt's `pending` and the vault's `totalPendingShares`. -/
theorem comp345_step_not_identity (w : AbstractWorld) :
    ∃ x x' : CompWorld, x.core = w ∧ PairStep AbstractVaultStep VaultQueueUpd x x' ∧ x' ≠ x := by
  have hV : vaultShares Pubkey.zero = some idleVault :=
    (mapUpdate_ne _ _ (by decide)).trans (mapUpdate_self _ _ _)
  have hR : vaultShares vaultRecKey = some idleVaultReceipt := mapUpdate_self _ _ _
  have hNe : mapUpdate (mapUpdate vaultShares Pubkey.zero { idleVault with pending := 3 })
      vaultRecKey { idleVaultReceipt with pending := 3, exitCap := 7 } ≠ vaultShares := fun h => by
    have h1 := congrFun h vaultRecKey
    rw [mapUpdate_self, hR] at h1
    exact absurd (congrArg ShareRec.pending (Option.some.inj h1)) (by decide)
  exact ⟨⟨w, vaultShares⟩, ⟨w, mapUpdate (mapUpdate vaultShares Pubkey.zero { idleVault with pending := 3 })
      vaultRecKey { idleVaultReceipt with pending := 3, exitCap := 7 }⟩, rfl,
    ⟨.requestWithdraw Pubkey.zero vaultRecKey 3 5 (by decide),
      Pubkey.zero, vaultRecKey, idleVault, idleVaultReceipt, 3, 3, 7, hV, rfl, hR, rfl, rfl, by decide, rfl, rfl⟩,
    fun hEq => hNe (congrArg CompWorld.shares hEq)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6NonIdentity."
end Percolator.Verify.AbstractComp6NonIdentity
