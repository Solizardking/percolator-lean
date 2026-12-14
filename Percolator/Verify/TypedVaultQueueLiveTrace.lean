import Percolator.Verify.TypedVaultQueueLiveStepProof
import LeanSVM.Verify.Hygiene

/-!
Compiled live-AMM + multi-LP queue trace invariants and queued payout lower bound (Issue #152).

Proves across arbitrary `CompiledVaultLiveQueueTrace` histories mixing LP B's `AuthenticCpi`
deposits/withdrawals, queue ops, Vault Op 1 `SetMatcher`, Vault Op 4 `Takeover`, Core
`OracleAmmMatcher` fills, Core refreshes/liquidations, external txs, and slot ticks:
1. `VaultLiveBound cfg` is preserved (live vault + open LP portfolio + pinned config).
2. LP A's `ProtectedVaultReceipt` keeps its exact `owner` and `data` bytes.
3. Slot advances monotonically (`c0.slot.toNat ≤ c1.slot.toNat`).
4. `LossBoundedRatio` holds with `LossBudget` increased ONLY by actual AMM/Core/Takeover losses.
5. Exact queued payout lower bound `proratedClaimPayout_loss_bound` and zero-loss non-dilution.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveTrace

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueLiveStep Percolator.Verify.TypedVaultQueueLiveStepProof

/-- Multi-step invariant preservation and `LossBoundedRatio` across any
`CompiledVaultLiveQueueTrace`. -/
theorem compiledVaultLiveQueueTrace_preserves {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 c1 : Chain} {L : LossBudget} {preRec : ChainAcct}
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) :
    VaultLiveBound cfg c1 ∧
    (∃ postRec, c1.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1) ∧
    c0.slot.toNat ≤ c1.slot.toNat ∧
    LossBoundedRatio (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey) L := by
  induction tr with
  | refl =>
    exact ⟨hLive0, ⟨preRec, hRecLk0, rfl, rfl, hRec0⟩, Nat.le_refl _, lossBoundedRatio_refl _ _⟩
  | snoc _ step ih =>
    obtain ⟨hL1, ⟨midRec, hMidR, hOwn1, hData1, hRec1⟩, hSl1, hRat1⟩ := ih
    obtain ⟨hL2, ⟨postRec, hPostR, hOwn2, hData2, hRec2⟩, hSl2, hStep⟩ :=
      compiledVaultLiveQueueStep_preserves hL1 hRec1 hMidR step
    refine ⟨hL2, ⟨postRec, hPostR, hOwn2.trans hOwn1, hData2.trans hData1, hRec2⟩,
      Nat.le_trans hSl1 hSl2, ?_⟩
    rcases hStep with ⟨rfl, hNonDil⟩ | ⟨rfl, hSameSh, _⟩
    · rw [addStepOpt_zero]
      exact lossBoundedRatio_nonDilutive hL1.1.2.2 hRat1 hNonDil
    · rw [addStepOpt_pos _ _ _ hL1.1.2.2]
      exact lossBoundedRatio_sameShares hL1.1.2.2 hRat1 hSameSh

/-- **Deliverable 2 Payout Lower Bound (`compiled_vault_live_queue_payout_bound`):**
Across any `CompiledVaultLiveQueueTrace` (LP B's `AuthenticCpi` deposits/withdrawals, queue ops,
Vault Op 1 `SetMatcher`, Vault Op 4 `Takeover`, Core `OracleAmmMatcher` fills, Core refreshes /
liquidations, external txs, ticks), LP A's `proratedClaimPayout` is bounded below by its initial
value reduced ONLY by `ceilDiv (burn * L.num) L.den`. -/
theorem compiled_vault_live_queue_payout_bound {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 c1 : Chain} {L : LossBudget} {preRec : ChainAcct} {burn exitCap pending : Nat}
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) :
    VaultLiveBound cfg c1 ∧
    (∃ postRec, c1.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1) ∧
    c0.slot.toNat ≤ c1.slot.toNat ∧
    proratedClaimPayout burn (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      exitCap pending - ceilDiv (burn * L.num) L.den ≤
      proratedClaimPayout burn (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey)
        exitCap pending := by
  obtain ⟨hL1, hR1, hSl, hRat⟩ := compiledVaultLiveQueueTrace_preserves hLive0 hRec0 hRecLk0 tr
  exact ⟨hL1, hR1, hSl, proratedClaimPayout_loss_bound hLive0.1.2.2 hL1.1.2.2 hRat⟩

/-- Zero-loss specialization: when no AMM/Core/Takeover loss was realized (`L.num = 0`),
LP A's `proratedClaimPayout` NEVER shrinks across arbitrary LP B deposits/withdrawals and
non-loss Vault/Core/external operations. -/
theorem compiled_vault_live_queue_payout_zero_loss {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 c1 : Chain} {L : LossBudget} {preRec : ChainAcct} {burn exitCap pending : Nat}
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) (hZero : L.num = 0) :
    proratedClaimPayout burn (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      exitCap pending ≤
      proratedClaimPayout burn (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey)
        exitCap pending := by
  obtain ⟨hL1, _, _, hRat⟩ := compiledVaultLiveQueueTrace_preserves hLive0 hRec0 hRecLk0 tr
  exact proratedClaimPayout_zero_loss hLive0.1.2.2 hL1.1.2.2 hRat hZero

#print axioms compiledVaultLiveQueueTrace_preserves
#print axioms compiled_vault_live_queue_payout_bound
#print axioms compiled_vault_live_queue_payout_zero_loss

end Percolator.Verify.TypedVaultQueueLiveTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveTrace."
