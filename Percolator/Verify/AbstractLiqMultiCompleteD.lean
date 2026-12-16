import Percolator.Verify.AbstractLiqMultiCompleteC

namespace Percolator.Verify.AbstractLiqMultiCompleteD

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
  AbstractLiqMultiExistsA AbstractLiqMultiExistsH AbstractLiqMultiExistsI AbstractLiqMultiExistsJ
  AbstractLiqMultiExistsL AbstractLiqMultiCoverA AbstractLiqMultiFinalA AbstractLiqMultiFinalE
  LeanSVM.Verify.ConstructiveChainAuto TypedLiqChainCommit AbstractLiqMultiCompleteA AbstractLiqMultiCompleteB
  AbstractLiqMultiCompleteC AbstractLiqMultiCompleteB.CoverageWitness AbstractLiqMultiCompleteC.CoverageWitness

namespace CoverageWitness

theorem small_shortfall_coherent : PortfolioMarginCoherent smallShortfall p0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, fun j hj => ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem increasing_mm_coherent : PortfolioMarginCoherent increasingMm p1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, fun j hj => ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

abbrev Underfunded (s : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
    (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat

theorem two_underfunded_facts : PortfolioSynced twoUnderfunded p0 ∧ activeLegCount twoUnderfunded p0 = 2 ∧
      portfolioEquityNat twoUnderfunded p0 < portfolioMmNat twoUnderfunded p0 ∧
      Underfunded twoUnderfunded p0 0 ∧ Underfunded twoUnderfunded p0 1 :=
  ⟨Or.inl (by decide +kernel), by decide +kernel⟩

theorem small_shortfall_facts : PortfolioSynced smallShortfall p0 ∧ activeLegCount smallShortfall p0 = 2 ∧
      portfolioEquityNat smallShortfall p0 < portfolioMmNat smallShortfall p0 ∧
      legShortfallNat (PortfolioHeader.read smallShortfall p0) (Leg.read smallShortfall l0)
        (Market.read smallShortfall m0) = 1 ∧
      legLossNat (Leg.read smallShortfall l0) (Market.read smallShortfall m0) = 26 ∧
      (Leg.read smallShortfall l0).cachedMm.toNat = 100 :=
  ⟨Or.inl (by decide +kernel), by decide +kernel⟩

theorem increasing_mm_facts : PortfolioSynced increasingMm p1 ∧ activeLegCount increasingMm p1 = 2 ∧
      portfolioEquityNat increasingMm p1 < portfolioMmNat increasingMm p1 ∧
      legShortfallNat (PortfolioHeader.read increasingMm p1) (Leg.read increasingMm l1)
        (Market.read increasingMm m1) = 0 ∧
      (PortfolioHeader.read increasingMm p1).totalMm.toNat = 190 ∧ (Leg.read increasingMm l1).cachedMm.toNat = 90 ∧
      newMarginNat (Leg.read increasingMm l1) (Market.read increasingMm m1) (Market.read increasingMm m1).mmBps = 100 :=
  ⟨Or.inl (by decide +kernel), by decide +kernel⟩

/-- The refreshed MM is observed at the actual settle output, before the keeper close. -/
def increasingTraceCheck : Bool :=
  match Core.Kernels.getClockSlot increasingMm with
  | .err _ _ => false
  | .ok slot a =>
    match settleAndRefreshLeg (ACC_MEM_LO + 96) m1 p1 0 slot false a with
    | .err _ _ => false
    | .ok sf b => decide (sf = 0 ∧ (PortfolioHeader.read b p1).totalMm.toNat = 200 ∧
        (Leg.read b l1).cachedMm.toNat = 100)

theorem two_underfunded_dispatch_checked : progressCheck twoUnderfunded p0 = true := by decide +kernel
theorem small_shortfall_dispatch_checked : progressCheck smallShortfall p0 = true := by decide +kernel
theorem increasing_mm_dispatch_checked : progressCheck increasingMm p1 = true := by decide +kernel
theorem increasing_mm_trace_checked : increasingTraceCheck = true := by decide +kernel

/-- Non-vacuity: two deficient live legs in a coherent synced breach execute Mode 0. -/
theorem two_underfunded_witness : PortfolioMarginCoherent twoUnderfunded p0 ∧ PortfolioSynced twoUnderfunded p0 ∧
      Underfunded twoUnderfunded p0 0 ∧ Underfunded twoUnderfunded p0 1 ∧
      ∃ t, Core.dispatch ACC_MEM_LO twoUnderfunded = .ok () t ∧
        (Leg.read t l0).rawBasis.toNat < (Leg.read twoUnderfunded l0).rawBasis.toNat ∧
        (PortfolioHeader.read t p0).totalMm.toNat < (PortfolioHeader.read twoUnderfunded p0).totalMm.toNat ∧
        activeLegCount t p0 < activeLegCount twoUnderfunded p0 :=
  ⟨two_underfunded_coherent, two_underfunded_facts.1, two_underfunded_facts.2.2.2.1,
    two_underfunded_facts.2.2.2.2, progress_of_check two_underfunded_dispatch_checked⟩

/-- Non-vacuity: the small positive shortfall executes the active-market Mode 0 close. -/
theorem small_shortfall_witness : PortfolioMarginCoherent smallShortfall p0 ∧ PortfolioSynced smallShortfall p0 ∧
      legShortfallNat (PortfolioHeader.read smallShortfall p0) (Leg.read smallShortfall l0)
        (Market.read smallShortfall m0) = 1 ∧ legLossNat (Leg.read smallShortfall l0) (Market.read smallShortfall m0) <
        (Leg.read smallShortfall l0).cachedMm.toNat ∧ ∃ t, Core.dispatch ACC_MEM_LO smallShortfall = .ok () t ∧
        (Leg.read t l0).rawBasis.toNat < (Leg.read smallShortfall l0).rawBasis.toNat ∧
        (PortfolioHeader.read t p0).totalMm.toNat < (PortfolioHeader.read smallShortfall p0).totalMm.toNat ∧
        activeLegCount t p0 < activeLegCount smallShortfall p0 := by
  refine ⟨small_shortfall_coherent, small_shortfall_facts.1, small_shortfall_facts.2.2.2.1, ?_,
    progress_of_check small_shortfall_dispatch_checked⟩
  rw [small_shortfall_facts.2.2.2.2.1, small_shortfall_facts.2.2.2.2.2]
  decide

/-- Non-vacuity: the solvent target with increasing refreshed MM executes the Mode 1 close. -/
theorem increasing_mm_witness : PortfolioMarginCoherent increasingMm p1 ∧ PortfolioSynced increasingMm p1 ∧
      increasingTraceCheck = true ∧ ∃ t, Core.dispatch ACC_MEM_LO increasingMm = .ok () t ∧
        (Leg.read t l1).rawBasis.toNat < (Leg.read increasingMm l1).rawBasis.toNat ∧
        (PortfolioHeader.read t p1).totalMm.toNat < (PortfolioHeader.read increasingMm p1).totalMm.toNat ∧
        activeLegCount t p1 < activeLegCount increasingMm p1 ∧ (PortfolioHeader.read t p1).totalMm.toNat = 100 := by
  obtain ⟨t, run, raw, mm, count⟩ := progress_of_check increasing_mm_dispatch_checked
  have exactMm := exact_mm_of_check increasing_mm_dispatch_checked run
  rw [increasing_mm_facts.2.2.2.2.1, increasing_mm_facts.2.2.2.2.2.1] at exactMm
  exact ⟨increasing_mm_coherent, increasing_mm_facts.1, increasing_mm_trace_checked, t, run, raw, mm, count, exactMm⟩

/-- Astra's gain puts collateral strictly between cached and refreshed maintenance. -/
def gainBetweenMm : SvmState := increasingMm.writeU64 (m1 + Market.kLongOff) 960000

def gainBetweenTraceCheck : Bool :=
  match Core.Kernels.getClockSlot gainBetweenMm with
  | .err _ _ => false
  | .ok slot a =>
    match settleAndRefreshLeg (ACC_MEM_LO + 96) m1 p1 0 slot false a with
    | .err _ _ => false
    | .ok sf b => decide (sf = 0 ∧
        (PortfolioHeader.read b p1).capital.toNat + (Leg.read b l1).lockedMm.toNat +
          (Leg.read b l1).posPnl.toNat = 95 ∧ (Leg.read b l1).cachedMm.toNat = 100)

theorem gain_between_mm_checked : portfolioEquityNat gainBetweenMm p1 = 100 ∧ portfolioMmNat gainBetweenMm p1 = 190 ∧
      (Leg.read gainBetweenMm l1).cachedMm.toNat = 90 ∧
      (PortfolioHeader.read gainBetweenMm p1).capital.toNat + (Leg.read gainBetweenMm l1).lockedMm.toNat +
        (Leg.read gainBetweenMm l1).posPnl.toNat +
          legGainNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1) = 95 ∧
      newMarginNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1)
        (Market.read gainBetweenMm m1).mmBps = 100 ∧
      gainBetweenTraceCheck = true ∧ progressCheck gainBetweenMm p1 = true := by
  decide +kernel

/-- The checked gain-between-margins case executes the actual Mode 1 instruction and ends at MM 100. -/
theorem gain_between_cached_and_refreshed_mm_witness :
    portfolioEquityNat gainBetweenMm p1 = 100 ∧ portfolioMmNat gainBetweenMm p1 = 190 ∧
      (Leg.read gainBetweenMm l1).cachedMm.toNat = 90 ∧
      (PortfolioHeader.read gainBetweenMm p1).capital.toNat + (Leg.read gainBetweenMm l1).lockedMm.toNat +
        (Leg.read gainBetweenMm l1).posPnl.toNat +
          legGainNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1) = 95 ∧
      newMarginNat (Leg.read gainBetweenMm l1) (Market.read gainBetweenMm m1)
        (Market.read gainBetweenMm m1).mmBps = 100 ∧ gainBetweenTraceCheck = true ∧
      ∃ t, Core.dispatch ACC_MEM_LO gainBetweenMm = .ok () t ∧
        (Leg.read t l1).rawBasis.toNat < (Leg.read gainBetweenMm l1).rawBasis.toNat ∧
        (PortfolioHeader.read t p1).totalMm.toNat < (PortfolioHeader.read gainBetweenMm p1).totalMm.toNat ∧
        activeLegCount t p1 < activeLegCount gainBetweenMm p1 ∧ (PortfolioHeader.read t p1).totalMm.toNat = 100 := by
  obtain ⟨equity, mm, cached, gain, fresh, trace, check⟩ := gain_between_mm_checked
  obtain ⟨t, run, raw, drop, count⟩ := progress_of_check check
  have exactMm := exact_mm_of_check check run
  have total : (PortfolioHeader.read gainBetweenMm p1).totalMm.toNat = 190 := by decide +kernel
  rw [total, cached] at exactMm
  exact ⟨equity, mm, cached, gain, fresh, trace, t, run, raw, drop, count, exactMm⟩

/-- Clock output of the concrete TxBuilder fixture used by the top-level instantiation. -/
def completeFixtureClock : SvmState :=
  match Core.Kernels.getClockSlot witSetup.slots.sPre with
  | .ok _ t => t
  | .err _ t => t

theorem complete_fixture_synced : PortfolioSynced completeFixtureClock (witSetup.slots.dataPtr 2) :=
  Or.inl (by decide +kernel)

theorem complete_fixture_two_legs : activeLegCount completeFixtureClock (witSetup.slots.dataPtr 2) = 2 := by
  obtain ⟨clk, _, clock, count, _⟩ := AbstractLiqMultiExistsL.multiLeg_two_leg_mode0_witness.2
  have clockEq : clk = completeFixtureClock := by
    unfold completeFixtureClock
    rw [clock]
  rwa [clockEq] at count

/-- Direct application of the portfolio-wide completeness theorem to a serialized two-leg transaction. -/
theorem complete_theorem_instantiation_witness :
    let sIn := completeFixtureClock
    let p := witSetup.slots.dataPtr 2
    activeLegCount sIn p = 2 ∧ ∃ markets : UInt64 → Market, PortfolioMarginCoherent sIn p ∧ PortfolioSynced sIn p ∧
      portfolioEquityNat sIn p < portfolioMmNat sIn p ∧
      ∃ (i : UInt64) (mode : UInt8) (input : Ptr) (s t : SvmState), i.toNat < 8 ∧
        ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i)) ∨
          (mode = 1 ∧ legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i) = 0)) ∧
        Core.dispatch input s = .ok () t ∧
        (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read sIn (legPtrAt p i)).rawBasis.toNat ∧
        (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read sIn p).totalMm.toNat ∧
        activeLegCount t p < activeLegCount sIn p := by
  refine ⟨complete_fixture_two_legs, ?_⟩
  obtain ⟨h⟩ := AbstractLiqMultiExistsL.multiLeg_two_leg_mode0_witness.1
  let c := mode0ConditionsOfCovered h
  have clockEq : h.sIn = completeFixtureClock := by
    unfold completeFixtureClock
    rw [h.clock]
  have victimEq : AccountView.dataPtr h.victim = witSetup.slots.dataPtr 2 := by
    have concrete : (match Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO witSetup.slots.sPre with
      | .ok (_, _, victim, _, _, _, _, _, _) _ => AccountView.dataPtr victim
      | .err _ _ => 0) = witSetup.slots.dataPtr 2 := by decide +kernel
    rwa [h.unpack] at concrete
  have result := multiLeg_equity_below_mm_liquidation_complete h.coherent
    (by simpa only [clockEq, victimEq] using complete_fixture_synced) h.equityBreach (fun _ => h.M) (by
      intro i hi _ deficient
      have index : i = h.i := by
        by_cases eq : i = h.i
        · exact eq
        · have covered := h.sibCovered i hi eq
          omega
      subst i
      refine ⟨ACC_MEM_LO, witSetup.slots.sPre,
        ⟨fun _ => ⟨c, rfl, rfl, rfl, rfl, h.reads.rh.symm, h.reads.rl.symm⟩, ?_, ?_⟩⟩
      all_goals
        intro zero
        have positive : 0 < legShortfallNat h.H h.L h.M := c.shortfall
        rw [h.reads.rh, h.reads.rl] at zero
        omega)
  rw [clockEq, victimEq] at result
  refine ⟨fun _ => h.M, ?_, complete_fixture_synced, ?_, result⟩
  · simpa only [clockEq, victimEq] using h.coherent
  · simpa only [clockEq, victimEq] using h.equityBreach

end CoverageWitness

end Percolator.Verify.AbstractLiqMultiCompleteD

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCompleteD."
