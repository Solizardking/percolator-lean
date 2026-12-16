/-
  Percolator.Verify.AbstractComp6OracleCpiWitness
  The CPI-backed `OracleAdapter` crank step is inhabited and moves state (Issue #176).

  On the fixture of `AbstractOracleLinkedWitnessPre` (chain slot 100, market last updated at slot 50, custom
  feed at 1000500) the compiled `handleCrank` run under `linkedCoreClock coreKey c0` succeeds and commits to
  the closed chain `c1`. `oracleCpi_crank_inhabited` packages that run as a `CompiledOracleCpiStep`, and
  `oracleCpi_crank_step_moves` records that the market mark price and oracle slot differ across the step.
  The fixture holds no DEX account at `dexKey`, so the foreign-vault frame of the step is trivially true here.
-/
import Percolator.Verify.AbstractComp6OracleCpiTrace
import Percolator.Verify.AbstractOracleLinkedWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6OracleCpiWitness

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractComp6OracleCpiTrace
open Percolator.Verify.AbstractOracleLinkedWitnessPre Percolator.Verify.AbstractOracleLinkedWitness

/-- **The compiled CPI-backed oracle crank step is inhabited**: `c0` steps to the closed chain `c1`. -/
theorem oracleCpi_crank_inhabited : CompiledOracleCpiStep coreKey adpProg dexKey c0 c1 := by
  obtain ⟨post, hRun, hCommit⟩ := oracleCpi_crank_run
  obtain ⟨hNeCore, hNeSpl, hCore4⟩ := oracleCpi_static
  refine hCommit ▸ .crank hNeCore hNeSpl oracleCpi_bounds hCore4 hRun ?_
  intro dA hd
  have hNone : c0.accts dexKey = none := by decide +kernel
  exact nomatch hNone.symm.trans hd

/-- **The step moves Core state**: the market mark price goes from 1000000 to 1000500 and its last oracle
    slot from 50 to the transaction slot 100, so the step is not the identity. -/
theorem oracleCpi_crank_step_moves :
    CompiledOracleCpiStep coreKey adpProg dexKey c0 c1 ∧ c1 ≠ c0 ∧
    (∃ m m', c0.accts mktKey = some m ∧ c1.accts mktKey = some m' ∧
      (mktOf m).markPrice = 1000000 ∧ (mktOf m').markPrice = 1000500 ∧
      (mktOf m).lastOracleSlot = 50 ∧ (mktOf m').lastOracleSlot = 100) :=
  let ⟨h0, h1, hP0, hS0, hP1, hS1⟩ := oracleCpi_crank_moves
  ⟨oracleCpi_crank_inhabited, oracleCpi_crank_ne, _, _, h0, h1, hP0, hP1, hS0, hS1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6OracleCpiWitness."
end Percolator.Verify.AbstractComp6OracleCpiWitness
