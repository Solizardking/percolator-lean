/-
  Percolator.Verify.AbstractComp6VaultTakeoverCpiWitness
  The CPI-backed `PercolatorVault` takeover step is inhabited and moves state (Issue #176).

  On the fixture of `AbstractVaultLinkedTakeoverWitFix` (thirteen accounts, no trailing market, a second
  protected DEX `pkDex2`) the compiled `handleVaultTakeoverLiquidate` run under `linkedCoreClock pkCore c0`
  succeeds. `vaultCpi_takeover_step_moves` packages that run as a `CompiledVaultTakeoverCpiStep` whose
  committed chain differs from `c0`: the victim portfolio's `totalIm` word goes from 100000 to 0, and the
  vault portfolio's `totalIm` goes from 0 to 100000 while its capital goes from 10000000 to 9950000.

  Scope. The fixture market has a zero liquidation fee, so the run takes the no-sweep branch: the second CPI
  (Core Op 6) is not exercised by any witness. The committed chain is not pinned as a closed term.
-/
import Percolator.Verify.AbstractComp6VaultTakeoverCpi
import Percolator.Verify.AbstractVaultLinkedTakeoverWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultTakeoverCpiWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractComp6VaultTakeoverCpi
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFix Percolator.Verify.AbstractVaultLinkedTakeoverWitness

/-- **The compiled CPI-backed vault takeover step is inhabited and moves state**: `c0` steps to a committed
    chain in which the liquidated position has moved from the victim portfolio to the vault portfolio. -/
theorem vaultCpi_takeover_step_moves :
    ∃ c', CompiledVaultTakeoverCpiStep pkCore pkPv pkDex2 c0 c' ∧
      (∃ a a', c0.accts pkVictim = some a ∧ c'.accts pkVictim = some a' ∧
        byteArrayReadU64 a.data 104 = 100000 ∧ byteArrayReadU64 a'.data 104 = 0) ∧
      (∃ a a', c0.accts pkPortfolio = some a ∧ c'.accts pkPortfolio = some a' ∧
        byteArrayReadU64 a.data 104 = 0 ∧ byteArrayReadU64 a'.data 104 = 100000) ∧
      (∃ a a', c0.accts pkPortfolio = some a ∧ c'.accts pkPortfolio = some a' ∧
        byteArrayReadU64 a.data 88 = 10000000 ∧ byteArrayReadU64 a'.data 88 = 9950000) := by
  obtain ⟨s1, hRun, hV, hP, hC⟩ := takeover_linked_run_witness
  obtain ⟨hNeCore, hNeSpl, hNe22, hB, hPres, hMax, hCore11, hVSpl, hV0, hDisj, hOwnA, hNoSig, hVaultKey,
    hVaultRec⟩ := takeover_witness_premises
  exact ⟨_, .takeover hNeCore hNeSpl hNe22 hB hPres hMax hCore11 hVSpl hV0 hDisj hOwnA hNoSig hVaultKey
    hVaultRec hRun, hV, hP, hC⟩

/-- The raw data offsets read by `vaultCpi_takeover_step_moves` are the portfolio `totalIm` and `capital`
    words. -/
theorem takeover_word_offsets : PflOff.totalIm.toNat = 104 ∧ PflOff.capital.toNat = 88 := by decide

/-- The takeover step is not the identity on the fixture. -/
theorem vaultCpi_takeover_step_ne : ∃ c', CompiledVaultTakeoverCpiStep pkCore pkPv pkDex2 c0 c' ∧ c' ≠ c0 := by
  obtain ⟨c', hStep, ⟨a, a', ha, ha', h0, h1⟩, _⟩ := vaultCpi_takeover_step_moves
  refine ⟨c', hStep, fun hEq => ?_⟩
  obtain rfl := Option.some.inj (ha.symm.trans (hEq ▸ ha'))
  exact absurd (h0.symm.trans h1) (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultTakeoverCpiWitness."
end Percolator.Verify.AbstractComp6VaultTakeoverCpiWitness
