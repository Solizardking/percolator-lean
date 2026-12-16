/-
  Percolator.Verify.AbstractComp6VaultWithdrawCpiWitness
  The CPI-backed `PercolatorVault` withdrawal step is inhabited and moves state (Issue #176).

  On the fixture of `AbstractVaultLinkedWithdrawFixture` (chain slot 150, flat vault portfolio, a burn of 500
  of the receipt's 2000 shares) the compiled `handleWithdrawVault` run under `linkedCoreClock percKey cw`
  succeeds and commits to the closed chain `cw1`. `vaultCpi_withdraw_inhabited` packages that run as a
  `CompiledVaultWithdrawCpiStep`, and `vaultCpi_withdraw_step_moves` records that the vault supply word and
  the Core DEX vault balance both go from 2000 to 1500 across the step.
-/
import Percolator.Verify.AbstractComp6VaultWithdrawCpi
import Percolator.Verify.AbstractVaultLinkedWithdrawWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultWithdrawCpiWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractComp6VaultWithdrawCpi
open Percolator.Verify.AbstractVaultDepositPre (percKey vaultProgId dexKey vaultKey)
open Percolator.Verify.AbstractVaultLinkedWithdrawFixture Percolator.Verify.AbstractVaultLinkedWithdrawWitness

/-- **The compiled CPI-backed vault withdrawal step is inhabited**: `cw` steps to the closed chain `cw1`. -/
theorem vaultCpi_withdraw_inhabited : CompiledVaultWithdrawCpiStep percKey vaultProgId dexKey cw cw1 := by
  obtain ⟨s1, hRun, hCommit⟩ := withdraw_linked_run_witness
  obtain ⟨hB, hNeCore, hNeSpl, hNe22, _, _, hCore10, hV⟩ := withdraw_witness_premises
  obtain ⟨_, d, d', hd, hd', hB0, hB1⟩ := withdraw_witness_moves
  refine hCommit ▸ .withdraw hNeCore hNeSpl hNe22 hB hCore10 hV hRun ?_
  rw [hCommit]
  intro d0 hd0 _ ⟨d1, hd1, _, hEq⟩
  obtain rfl := Option.some.inj (hd0.symm.trans hd)
  obtain rfl := Option.some.inj (hd1.symm.trans hd')
  have h := congrArg Dex.vaultBalance hEq
  rw [hB0, hB1] at h
  exact absurd h (by decide)

/-- **The step moves state on both components**: the vault supply word goes from 2000 to 1500 shares and
    the Core DEX vault balance from 2000 to 1500. -/
theorem vaultCpi_withdraw_step_moves :
    CompiledVaultWithdrawCpiStep percKey vaultProgId dexKey cw cw1 ∧
    (∃ a a', cw.accts vaultKey = some a ∧ cw1.accts vaultKey = some a' ∧
      shareWord a PvOff.totalShares = 2000 ∧ shareWord a' PvOff.totalShares = 1500) ∧
    (∃ d d', cw.accts dexKey = some d ∧ cw1.accts dexKey = some d' ∧
      (dexOf d).vaultBalance = 2000 ∧ (dexOf d').vaultBalance = 1500) :=
  ⟨vaultCpi_withdraw_inhabited, withdraw_witness_moves⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultWithdrawCpiWitness."
end Percolator.Verify.AbstractComp6VaultWithdrawCpiWitness
