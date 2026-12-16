import Percolator.Verify.AbstractVaultDepositWitness

/-! # Open-Vault Deposit Pricing-Prefix Witnesses (Issue #108)

The two pricing-prefix witnesses of the legacy deposit files, restated on the canonical linked fixture
`AbstractVaultDepositPre.s0` (the state `open_vault_deposit_commit_witness` runs end to end): the open
portfolio reaches the live spot check with one market and a pinned Pyth feed, and fresh NAV replay is
satisfiable from the empty stack. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultDepositSpotWitness
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr)
open Percolator.Verify.AbstractVaultDepositPre Percolator.Verify.AbstractVaultDepositWitness

/-- The open fixture reaches the live spot check with one market and a pinned Pyth feed. -/
theorem open_vault_live_spot_witness :
    s0.readU64 (vaultPfl.dataPtr + PflOff.totalIm) = 1 ∧
    (match (do
      let ctx ← Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx 1 perc
      let nav ← loadFreshPvNav vault.dataPtr vaultPfl perc ctx 100 1
      pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc ctx
      pure nav) s0 with
     | .ok nav _ => decide (nav = (1000, 1000))
     | .err _ _ => false) = true := by
  decide +kernel

/-- Fresh NAV replay is satisfiable on the serialized open-spot fixture with an empty stack. -/
theorem fresh_nav_empty_stack_witness :
    s0.stackSp = STACK_MEM_HI ∧ MathSpecs.StackRoom s0 216 ∧
    ∃ before, AbstractVaultDeposit.evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 =
      .ok (1000, 1000) before :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, open_vault_fresh_nav_run⟩

end Percolator.Verify.AbstractVaultDepositSpotWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositSpotWitness."
