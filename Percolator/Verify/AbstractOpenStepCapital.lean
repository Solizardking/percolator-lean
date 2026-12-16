import Percolator.Verify.AbstractOpenStepFrames
import Percolator.Verify.AbstractExactCoreSpecTradePrims

/-!
# Capital writes on a portfolio header

`set_capital` / `add_capital` change the portfolio and leg equities by exactly the capital delta and leave
every leg slot untouched, and so does `applyExecSpread` on both portfolios.
-/

namespace Percolator.Verify.AbstractOpenStepCapital
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractLiqMode1Helpers2 Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFields Percolator.Verify.AbstractOpenStepFrames

private theorem add_capital_set {p amt ret : UInt64} {s s' : SvmState}
    (h : (PortfolioHeader.add_capital p amt) s = .ok ret s') :
    ret.toNat = (PortfolioHeader.read s p).capital.toNat + amt.toNat ∧
    PortfolioHeader.set_capital p ret s = .ok () s' := by
  obtain ⟨-, -, hAdd, hSt⟩ := (addU64AtErr_ok_iff ..).mp h
  exact ⟨hAdd, (storeU64_ok_iff ..).mpr hSt⟩

theorem set_capital_legs_eq {p : Ptr} (vp : SpanValid p PflOff.size) {c : UInt64}
    {s t : SvmState} (h : PortfolioHeader.set_capital p c s = .ok () t) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨_, hSw⟩ := storeU64_at_spec vp (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat) h
  intro j hj
  have hD : spansDisjoint p PortfolioHeader.size (legPtrAt p j) Leg.size :=
    legLayout_ptr p j ▸ Specs.legLayout.hdrSpan_disjoint_elemSpan vp hj
  have vh : SpanValid p PortfolioHeader.size := Specs.legLayout.hdrSpan_valid vp
  exact Leg.read_eq_of_memStackOr (legLayout_ptr p j ▸ Specs.legLayout.elemSpan_valid vp hj) hSw fun x hx hIn =>
    not_inSpan_of_spansDisjoint hD hx (inFieldSpans_inSpan vh (by decide) hIn)

/-- Exact equity & frame spec for `PortfolioHeader.set_capital`. -/
theorem set_capital_equity {p : Ptr} (vp : SpanValid p PflOff.size) {c : UInt64}
    {s s' : SvmState} (h : PortfolioHeader.set_capital p c s = .ok () s') :
    portfolioEquityState s' p = c.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat + sumPosPnl s p ∧
    (∀ j : UInt64, j.toNat < 8 →
      legEquityState s' p j = c.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat +
        (Leg.read s (legPtrAt p j)).posPnl.toNat) ∧
    MemStackOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨hRd, hSw⟩ := PortfolioHeader.read_after_set_capital p c s s' (Specs.legLayout.hdrSpan_valid vp) h
  have hState : s' = s.writeU64 (p + PortfolioHeader.capitalOff) c :=
    (storeU64_ok_iff p PortfolioHeader.capitalOff c () s s').mp h
  have hLegsEq := set_capital_legs_eq vp h
  have hMemW : MemStackOr s s' (inFieldSpans p [⟨PortfolioHeader.capitalOff, 8⟩]) := hSw
  refine ⟨?_, fun j hj => ?_, hMemW.weaken (fun _ hIn => inFieldSpans_inSpan vp (by decide) hIn),
    hState ▸ rfl, hState ▸ rfl⟩
  · unfold portfolioEquityState
    rw [hRd, sumPosPnl_eq_of_legs fun j hj => congrArg Leg.posPnl (hLegsEq j hj)]
  · unfold legEquityState
    rw [hRd, hLegsEq j hj]

/-- Exact equity & frame spec for `PortfolioHeader.add_capital` (default overflow error). -/
theorem add_capital_equity {p : Ptr} (vp : SpanValid p PflOff.size) {amt ret : UInt64}
    {s s' : SvmState} (h : (PortfolioHeader.add_capital p amt) s = .ok ret s') :
    portfolioEquityState s' p = portfolioEquityState s p + amt.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' p j = legEquityState s p j + amt.toNat) ∧
    MemStackOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨hAdd, hSet⟩ := add_capital_set h
  obtain ⟨hEq, hLegEq, rest⟩ := set_capital_equity vp hSet
  refine ⟨?_, fun j hj => ?_, rest⟩
  · rw [hEq, hAdd]
    unfold portfolioEquityState
    omega
  · rw [hLegEq j hj, hAdd]
    unfold legEquityState
    omega

theorem add_capital_legs_eq {p : Ptr} (vp : SpanValid p PflOff.size) {amt ret : UInt64}
    {s t : SvmState} (h : (PortfolioHeader.add_capital p amt) s = .ok ret t) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  set_capital_legs_eq vp (add_capital_set h).2

theorem applyExecSpread_clean {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {qty execPrice : UInt64} {cl : Bool} {s s' : SvmState} (hSp : StackRoom s 48)
    (h : applyExecSpread m fL fS qty execPrice cl s = .ok () s') :
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt fL j) = Leg.read s (legPtrAt fL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt fS j) = Leg.read s (legPtrAt fS j)) := by
  obtain ⟨r, -, oL, oS, -⟩ := AbstractExactCoreSpecTradePrims.applyExecSpread_exact (iL := 0) (iS := 0) qf
    (by decide) (by decide) (AbstractExactCoreSpecTradeState.Reads.init s d m fL fS 0 0)
    (hSp.mono (by decide)) h
  obtain ⟨-, -, eL, eS⟩ := AbstractExactCoreSpecTradePrims.spreadModel_frame
    (AbstractExactCoreSpecTradeState.TradeState.ofState s d m fL fS 0 0) qty execPrice
  exact ⟨fun j hj => if e : j = 0 then e ▸ r.legL.trans eL else oL j hj e,
    fun j hj => if e : j = 0 then e ▸ r.legS.trans eS else oS j hj e⟩

end Percolator.Verify.AbstractOpenStepCapital

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepCapital."
