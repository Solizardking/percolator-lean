import Percolator.Verify.AbstractLiqLiveSelected
import LeanSVM.Verify.Hygiene

/-! # Selected-Target & Live-Breach Fixtures (Issues #129, #143, #171)

`positiveCapTwo` (capital = 1, two deficient legs, not `PortfolioSynced`) and `storedHealthyLive`
(stored `equity >= cachedMm` yet live shortfall = 950), plus their shared coherence/balance proofs. -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractLiqLiveFixture

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegComplete
open Percolator.Verify.AbstractLiqLiveSelected

abbrev p0 : Ptr := CoverageWitness.p0

/-- Move one unit of target lock into free capital, preserving total equity and coherence. -/
def positiveCapTwo : SvmState :=
  ((CoverageWitness.twoUnderfunded.writeU64 (p0 + PflOff.capital) 1).writeU64
    (p0 + PflOff.totalLockedMm) 99).writeU64 (legPtrAt p0 0 + LegOff.lockedMm) 49

abbrev M0 : Market := Market.read positiveCapTwo CoverageWitness.m0

/-- Lower stored `cachedMm` (`100 -> 40`) and coherent `totalMm` (`200 -> 140`) while live shortfall stays 950. -/
def storedHealthyLive : SvmState :=
  (positiveCapTwo.writeU64 (p0 + PflOff.totalMm) 140).writeU64 (legPtrAt p0 0 + LegOff.cachedMm) 40

abbrev M0' : Market := Market.read storedHealthyLive CoverageWitness.m0

abbrev fixState (b : Bool) : SvmState := if b then storedHealthyLive else positiveCapTwo
def clkOf (s : SvmState) : SvmState :=
  match Core.Kernels.getClockSlot s with | .ok _ t => t | .err _ t => t

theorem coh_of_bool (b : Bool) :
    PortfolioMarginCoherent (fixState b) p0 ∧ PortfolioMarginCoherent (clkOf (fixState b)) p0 := by
  cases b
  all_goals
    refine ⟨⟨by unfold PflMmExactRead
                decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_⟩,
      ⟨by unfold PflMmExactRead
          decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_⟩⟩
    · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel

theorem positiveCapTwo_coherent : PortfolioMarginCoherent positiveCapTwo p0 := (coh_of_bool false).1
theorem positiveCapTwo_capital_pos : 0 < (PortfolioHeader.read positiveCapTwo p0).capital.toNat := by decide +kernel

theorem positiveCapTwo_balances :
    (PortfolioHeader.read positiveCapTwo p0).capital = 1 ∧
    (PortfolioHeader.read positiveCapTwo p0).totalLockedMm = 99 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).lockedMm = 49 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 1)).lockedMm = 50 ∧
    portfolioEquityNat positiveCapTwo p0 = 100 ∧ portfolioMmNat positiveCapTwo p0 = 200 ∧
    legShortfallNat (PortfolioHeader.read positiveCapTwo p0) (Leg.read positiveCapTwo (legPtrAt p0 0)) M0 = 950 := by
  decide +kernel

theorem positiveCapTwo_two_underfunded :
    legIsOpen (Leg.read positiveCapTwo (legPtrAt p0 0)) = true ∧
    legIsOpen (Leg.read positiveCapTwo (legPtrAt p0 1)) = true ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).marketId = 1 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 1)).marketId = 2 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).marketId ≠ (Leg.read positiveCapTwo (legPtrAt p0 1)).marketId ∧
    Underfunded positiveCapTwo p0 0 ∧ Underfunded positiveCapTwo p0 1 := by
  unfold Underfunded
  decide +kernel

theorem positiveCapTwo_not_synced : ¬ PortfolioSynced positiveCapTwo p0 := by
  intro synced
  rcases synced with zero | locked
  · have positive := positiveCapTwo_capital_pos
    rw [zero] at positive
    contradiction
  · exact (by decide +kernel : ¬ (Leg.read positiveCapTwo (legPtrAt p0 0)).cachedMm ≤
      (Leg.read positiveCapTwo (legPtrAt p0 0)).lockedMm) (locked 0 (by decide) (by decide +kernel))

theorem storedHealthyLive_not_underfunded :
    ¬ Underfunded storedHealthyLive p0 0 ∧
    (Leg.read storedHealthyLive (legPtrAt p0 0)).cachedMm.toNat ≤
      (PortfolioHeader.read storedHealthyLive p0).capital.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).lockedMm.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).posPnl.toNat ∧
    legShortfallNat (PortfolioHeader.read storedHealthyLive p0) (Leg.read storedHealthyLive (legPtrAt p0 0)) M0' =
      950 := by
  unfold Underfunded
  decide +kernel

end Percolator.Verify.AbstractLiqLiveFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqLiveFixture."
