import Percolator.Verify.AbstractOpenStepFrames
import Percolator.Verify.AbstractOpenStepAlgebra

/-!
# Per-portfolio view of a `tradeCore` run

One side of a trade goes through the same phases in every mode: steps that leave the portfolio alone
(`Kept`), its slot allocation, its own `settleAndRefreshLeg`, and the mode tail. `SideReady` is the
invariant up to the settle, `SideSettled` the one after it, and `SideSettled.credit` /
`SideSettled.debit` close the `TradeSubStepEquityRule` from the record-level `SideTail` of the exact
`Trade` models.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOpenStepSide

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
open Percolator.Verify.AbstractOpenStepDefs Percolator.Verify.AbstractOpenStepFields
open Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractExactCoreSpecTradeState (OtherLegs)
open Percolator.Verify.AbstractOpenStepAlgebra

variable {d m p : Ptr} {i : UInt64} {s a b t : SvmState}

/-- Portfolio `p` reads the same (header and all eight legs) in `b` as in `a`. -/
def Kept (a b : SvmState) (p : Ptr) : Prop :=
  PortfolioHeader.read b p = PortfolioHeader.read a p ∧ LegsEq a b p

theorem Kept.of_wall (vp : SpanValid p PflOff.size) {W : Ptr → Prop} (w : MemStackOr a b W)
    (dj : ∀ x, inSpan p PflOff.size x → ¬ W x) : Kept a b p :=
  have h := equity_eq_of_memStackOr (i := 0) vp (by decide) w dj
  ⟨h.1, h.2.1⟩

theorem Kept.trans {c : SvmState} (k1 : Kept a b p) (k2 : Kept b c p) : Kept a c p :=
  ⟨k2.1.trans k1.1, fun j hj => (k2.2 j hj).trans (k1.2 j hj)⟩

theorem keq_of_eq {A B C : Market} (e : A = B) (k : MktPriceBpsKEq B C) : MktPriceBpsKEq A C := e ▸ k

theorem Kept.pEq (k : Kept a b p) : portfolioEquityState b p = portfolioEquityState a p := by
  rw [← PortfolioSnap.ofState_portfolioEquity, ← PortfolioSnap.ofState_portfolioEquity,
    PortfolioSnap.ofState_eq_of_parts k.1 k.2]

theorem Kept.legEq (k : Kept a b p) (hi : i.toNat < 8) : legEquityState b p i = legEquityState a p i := by
  unfold legEquityState
  rw [k.1, k.2 i hi]

/-- Slot `i` of `p` just before its own settle, at state `a` of a trade that started at `s`. -/
structure SideReady (m p : Ptr) (i : UInt64) (s a : SvmState) : Prop where
  act : (Leg.read a (legPtrAt p i)).active ≠ 0
  mid : (Leg.read a (legPtrAt p i)).marketId = (Market.read s m).marketId
  oth : OtherLegs s a p i
  clean : InactiveLegsZeroPnl a p
  mkt : MktPriceBpsKEq (Market.read a m) (Market.read s m)
  br : ((Leg.read s (legPtrAt p i)).active = 0 ∧ portfolioEquityState a p = portfolioEquityState s p ∧
      legEquityState a p i = (PortfolioHeader.read s p).capital.toNat ∧
      (Leg.read a (legPtrAt p i)).side = SIDE_FLAT) ∨
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ Leg.read a (legPtrAt p i) = Leg.read s (legPtrAt p i) ∧
      portfolioEquityState a p = portfolioEquityState s p ∧ legEquityState a p i = legEquityState s p i)

/-- Slot `i` of `p` after its own settle, at state `b`: the settle disjunct of the sub-step rule. -/
structure SideSettled (m p : Ptr) (i : UInt64) (s b : SvmState) : Prop where
  act : (Leg.read b (legPtrAt p i)).active ≠ 0
  mid : (Leg.read b (legPtrAt p i)).marketId = (Market.read s m).marketId
  oth : OtherLegs s b p i
  clean : InactiveLegsZeroPnl b p
  mkt : MktPriceBpsKEq (Market.read b m) (Market.read s m)
  ek : (Leg.read b (legPtrAt p i)).side ≠ SIDE_FLAT → (Leg.read b (legPtrAt p i)).entryK =
    if (Leg.read b (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort
  br : ((Leg.read s (legPtrAt p i)).active = 0 ∧ portfolioEquityState b p = portfolioEquityState s p ∧
      legEquityState b p i = (PortfolioHeader.read s p).capital.toNat) ∨
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧
      (Leg.read s (legPtrAt p i)).marketId = (Market.read s m).marketId ∧
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) 0
        (portfolioEquityState s p) (portfolioEquityState b p) ∧
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) 0
        (legEquityState s p i) (legEquityState b p i))

/-- A leg found active on market `m` in a state that kept `p` since `s`. -/
theorem SideReady.same (k : Kept s a p) (hi : i.toNat < 8) (act : (Leg.read a (legPtrAt p i)).active ≠ 0)
    (mid : (Leg.read a (legPtrAt p i)).marketId = (Market.read s m).marketId)
    (mkt : MktPriceBpsKEq (Market.read a m) (Market.read s m)) (clean : InactiveLegsZeroPnl s p) :
    SideReady m p i s a :=
  ⟨act, mid, fun j hj _ => k.2 j hj, clean.of_legs_eq k.2, mkt,
    Or.inr ⟨fun z => act ((congrArg Leg.active (k.2 i hi)).trans z), k.2 i hi, k.pEq, k.legEq hi⟩⟩

/-- The slot `findOrAllocLegSlot` returns, in a run from a state that kept `p` since `s`. -/
theorem SideReady.alloc (pf : PFrame d m p) {key mid : UInt64} {a0 : SvmState} (k : Kept s a0 p)
    (hmid : mid = (Market.read s m).marketId) (mk : MktPriceBpsKEq (Market.read a0 m) (Market.read s m))
    (clean : InactiveLegsZeroPnl s p) (h : findOrAllocLegSlot p key mid a0 = .ok i a) :
    i.toNat < 8 ∧ SideReady m p i s a := by
  obtain ⟨hi, hAct, hHdr, -, hMk, -, -, -, hOth, hCases⟩ := findOrAllocLegSlot_equity pf h
  have c0 := clean.of_legs_eq k.2
  refine ⟨hi, hAct, ((findOrAllocLegSlot_marketId pf h).1).trans hmid,
    fun j hj ne => (hOth j hj ne).trans (k.2 j hj), ?_, hMk ▸ mk, ?_⟩
  · exact inactiveZero_of_single_slot hOth (fun ha => absurd ha hAct)
      (fun ha hr => hCases.elim (fun e => (e.1 ▸ c0).2 i hi ha hr) fun e => e.2.1) c0
  · rcases hCases with ⟨e, -⟩ | ⟨hA0, hFl, -, hP0, hL0⟩
    · subst e
      exact Or.inr ⟨fun z => hAct ((congrArg Leg.active (k.2 i hi)).trans z), k.2 i hi, k.pEq, k.legEq hi⟩
    · have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hi hOth
      rw [hP0, c0.1 i hi hA0] at hSum
      refine Or.inl ⟨(congrArg Leg.active (k.2 i hi)).symm.trans hA0, ?_, ?_, hFl⟩
      · rw [← k.pEq]
        unfold portfolioEquityState
        rw [hHdr]
        omega
      · unfold legEquityState
        rw [hHdr, hL0, hP0, k.1]
        rfl

/-- Transport through a step that kept `p`. -/
theorem SideReady.other (r : SideReady m p i s a) (hi : i.toNat < 8) (k : Kept a b p)
    (mkt : MktPriceBpsKEq (Market.read b m) (Market.read a m)) : SideReady m p i s b :=
  have e := k.2 i hi
  ⟨fun z => r.act ((congrArg Leg.active e).symm.trans z), (congrArg Leg.marketId e).trans r.mid,
    fun j hj ne => (k.2 j hj).trans (r.oth j hj ne), r.clean.of_legs_eq k.2, mkt.trans r.mkt,
    r.br.imp (fun x => ⟨x.1, k.pEq.trans x.2.1, (k.legEq hi).trans x.2.2.1, (congrArg Leg.side e).trans x.2.2.2⟩)
      fun x => ⟨x.1, e.trans x.2.1, k.pEq.trans x.2.2.1, (k.legEq hi).trans x.2.2.2⟩⟩

theorem SideSettled.other (r : SideSettled m p i s a) (hi : i.toNat < 8) (k : Kept a b p)
    (mkt : MktPriceBpsKEq (Market.read b m) (Market.read a m)) : SideSettled m p i s b := by
  have e := k.2 i hi
  refine ⟨fun z => r.act ((congrArg Leg.active e).symm.trans z), (congrArg Leg.marketId e).trans r.mid,
    fun j hj ne => (k.2 j hj).trans (r.oth j hj ne), r.clean.of_legs_eq k.2, mkt.trans r.mkt, ?_, ?_⟩
  · rw [e]
    exact r.ek
  · rw [k.pEq, k.legEq hi]
    exact r.br

/-- Market fields a no-bankruptcy settle keeps. -/
theorem settle_px (pf : PFrame d m p) (hi : i.toNat < 8) {cur sf : UInt64} (room : StackRoom a 56)
    (act : (Leg.read a (legPtrAt p i)).active ≠ 0)
    (h : settleAndRefreshLeg d m p i cur false a = .ok sf b) :
    MktPriceBpsKEq (Market.read b m) (Market.read a m) := by
  have hEq := settleAndRefreshLeg_equity pf hi room h
  have hFrz := (settleAndRefreshLeg_pres pf hi cur act room h).2.1.2.2.2.2.2.2.1
  exact ⟨hEq.2.2.2.2.1.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hFrz,
    congrArg (fun x => x.2.mmBps) hFrz, congrArg (fun x => x.2.tradeFeeBps) hFrz,
    hEq.2.2.2.2.1.2.2.2.2.2.2.1, hEq.2.2.2.2.1.2.2.2.2.2.2.2.1,
    (settleAndRefreshLeg_mktId_legId pf hi room h).1⟩

/-- The portfolio's own `settleAndRefreshLeg`. -/
theorem SideReady.settle (r : SideReady m p i s a) (pf : PFrame d m p) (hi : i.toNat < 8) {cur sf : UInt64}
    (room : StackRoom a 56) (h : settleAndRefreshLeg d m p i cur false a = .ok sf b) :
    SideSettled m p i s b := by
  obtain ⟨hRule, hRuleL, hSf, hEk, -, hSide, hRaw, hOth⟩ := settleAndRefreshLeg_equity pf hi room h
  have sf0 : sf = 0 := Classical.byContradiction fun z => Bool.noConfusion (hSf z)
  subst sf0
  have hAct := (settleAndRefreshLeg_pres pf hi cur r.act room h).2.2.2.1
  refine ⟨fun z => r.act (hAct.symm.trans z),
    ((settleAndRefreshLeg_mktId_legId pf hi room h).2).trans r.mid,
    fun j hj ne => (hOth j hj ne).trans (r.oth j hj ne), ?_, (settle_px pf hi room r.act h).trans r.mkt,
    fun nf => ?_, ?_⟩
  · exact inactiveZero_of_single_slot hOth (fun ha => absurd (hAct.symm.trans ha) r.act)
      (fun _ hr => hSide.trans (r.clean.2 i hi r.act (hRaw.symm.trans hr))) r.clean
  · have nfa : (Leg.read a (legPtrAt p i)).side ≠ SIDE_FLAT := fun e => nf (hSide.trans e)
    rw [hSide, hEk nfa fun z => nfa (r.clean.2 i hi r.act z), r.mkt.2.2.2.2.1, r.mkt.2.2.2.2.2.1]
  · unfold MarkSettleEquityRule at hRule hRuleL
    rcases r.br with ⟨a0, pe, le, fl⟩ | ⟨an, le0, pe, lg⟩
    · rw [fl] at hRule hRuleL
      simp only [true_or, ↓reduceIte] at hRule hRuleL
      exact Or.inl ⟨a0, hRule.trans pe, hRuleL.trans le⟩
    · rw [le0, pe, r.mkt.2.2.2.2.1, r.mkt.2.2.2.2.2.1] at hRule
      rw [le0, lg, r.mkt.2.2.2.2.1, r.mkt.2.2.2.2.2.1] at hRuleL
      exact Or.inr ⟨an, (congrArg Leg.marketId le0).symm.trans r.mid, hRule, hRuleL⟩

/-- Lift a record-level `SideTail` to the portfolio and leg equities of two SVM states. -/
theorem SideTail.lift {M : Market} {qty px : UInt64} {cl : Bool} {fee : Nat} (hi : i.toNat < 8)
    (oth : OtherLegs b t p i)
    (h : SideTail M qty px cl fee (PortfolioHeader.read b p) (PortfolioHeader.read t p)
      (Leg.read b (legPtrAt p i)) (Leg.read t (legPtrAt p i))) :
    SpreadDelta M qty px cl (portfolioEquityState b p) (portfolioEquityState t p + fee) ∧
    SpreadDelta M qty px cl (legEquityState b p i) (legEquityState t p i + fee) := by
  obtain ⟨pnl, eP, eL⟩ := h
  have sum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hi oth
  rw [pnl] at sum
  have a := SpreadDelta.add eP (sumPosPnl b p)
  have c := SpreadDelta.add eL (Leg.read b (legPtrAt p i)).posPnl.toNat
  have e1 : (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat + fee +
      sumPosPnl b p = portfolioEquityState t p + fee := by
    unfold portfolioEquityState
    omega
  have e2 : (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat + fee +
      (Leg.read b (legPtrAt p i)).posPnl.toNat = legEquityState t p i + fee := by
    unfold legEquityState
    rw [pnl]
    omega
  rw [e1] at a
  rw [e2] at c
  exact ⟨a, c⟩

variable {M K : Market} {qty px : UInt64} {cl : Bool} {fee : Nat} {side : UInt8}

/-- The sub-step rule from a settled side, a lifted tail and the settled post-leg. -/
theorem SideSettled.rule (pre : SideSettled m p i s b) (hi : i.toNat < 8) (hq : 0 < qty.toNat)
    (oth : OtherLegs b t p i)
    (tail : SideTail M qty px cl fee (PortfolioHeader.read b p) (PortfolioHeader.read t p)
      (Leg.read b (legPtrAt p i)) (Leg.read t (legPtrAt p i)))
    (hM : MktPriceBpsKEq M (Market.read s m))
    (hfee : fee = 0 ∨ fee = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (settled : LegSettledAt (Market.read s m) (Leg.read t (legPtrAt p i)))
    (midT : (Leg.read t (legPtrAt p i)).active ≠ 0 →
      (Leg.read t (legPtrAt p i)).marketId = (Market.read s m).marketId) :
    TradeSubStepEquityRule (Market.read s m) qty px cl (PortfolioSnap.ofState s p) (PortfolioSnap.ofState t p) := by
  obtain ⟨sP, sL⟩ := SideTail.lift hi oth tail
  unfold SpreadDelta at sP sL
  rw [hM.1, hM.2.1, hM.2.2.1] at sP sL
  have hLeg (u : SvmState) : (PortfolioSnap.ofState u p).legs ⟨i.toNat, hi⟩ = Leg.read u (legPtrAt p i) := by
    change Leg.read u (legPtrAt p (UInt64.ofNat i.toNat)) = _
    rw [fin8_u64_eq hi]
  refine ⟨hq, ⟨i.toNat, hi⟩, portfolioEquityState b p, portfolioEquityState t p + fee,
    legEquityState b p i, legEquityState t p i + fee, fee, ?_, sP, sL,
    hfee.imp id fun e => by rw [e, hM.1, hM.2.2.2.1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLeg, PortfolioSnap.ofState_portfolioEquity, PortfolioSnap.ofState_legEquity, fin8_u64_eq hi]
    exact pre.br
  · rw [PortfolioSnap.ofState_portfolioEquity]
  · rw [PortfolioSnap.ofState_legEquity, fin8_u64_eq hi]
  · rw [hLeg]
    exact settled
  · rw [hLeg]
    exact midT
  · intro j ne
    exact (oth _ (Specs.ofNat_lt8 j.isLt) (fin8_u64_ne hi ne)).trans
      (pre.oth _ (Specs.ofNat_lt8 j.isLt) (fin8_u64_ne hi ne))

/-- Finish a side whose tail credits the traded leg (open, hand-off buyer). -/
theorem SideSettled.credit (pre : SideSettled m p i s b) (hi : i.toNat < 8) (hq : 0 < qty.toNat)
    (oth : OtherLegs b t p i)
    {H' : PortfolioHeader} {L' : Leg} (eH : PortfolioHeader.read t p = H') (eL : Leg.read t (legPtrAt p i) = L')
    (tail : SideTail M qty px cl fee (PortfolioHeader.read b p) H' (Leg.read b (legPtrAt p i)) L')
    (hM : MktPriceBpsKEq M (Market.read s m))
    (hfee : fee = 0 ∨ fee = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (cr : Credited K (Leg.read b (legPtrAt p i)) L' side)
    (hK : MktPriceBpsKEq K (Market.read s m)) :
    TradeSubStepEquityRule (Market.read s m) qty px cl (PortfolioSnap.ofState s p)
      (PortfolioSnap.ofState t p) ∧ InactiveLegsZeroPnl t p := by
  subst eH eL
  refine ⟨pre.rule hi hq oth tail hM hfee (Or.inr (Or.inr (Or.inr ?_))) fun _ => cr.2.1.trans pre.mid,
    inactiveZero_of_single_slot oth (fun z => absurd (cr.1.symm.trans z) pre.act) (fun _ => cr.2.2.2.2)
      pre.clean⟩
  by_cases fl : (Leg.read b (legPtrAt p i)).side = SIDE_FLAT
  · rw [(cr.2.2.1 fl).1, (cr.2.2.1 fl).2, hK.2.2.2.2.1, hK.2.2.2.2.2.1]
  · rw [(cr.2.2.2.1 fl).1, (cr.2.2.2.1 fl).2, pre.ek fl]

/-- Finish a side whose tail debits (and possibly frees) the traded leg (close, hand-off seller). -/
theorem SideSettled.debit (pre : SideSettled m p i s b) (hi : i.toNat < 8) (hq : 0 < qty.toNat)
    (oth : OtherLegs b t p i)
    {H' : PortfolioHeader} {L' : Leg} (eH : PortfolioHeader.read t p = H') (eL : Leg.read t (legPtrAt p i) = L')
    (tail : SideTail M qty px cl 0 (PortfolioHeader.read b p) H' (Leg.read b (legPtrAt p i)) L')
    (hM : MktPriceBpsKEq M (Market.read s m))
    (db : Debited (Leg.read b (legPtrAt p i)) L') :
    TradeSubStepEquityRule (Market.read s m) qty px cl (PortfolioSnap.ofState s p)
      (PortfolioSnap.ofState t p) ∧ InactiveLegsZeroPnl t p := by
  subst eH eL
  rcases db with z | ⟨ac, md, ek, sd, flat⟩
  · have a0 : (Leg.read t (legPtrAt p i)).active = 0 := congrArg Leg.active z
    exact ⟨pre.rule hi hq oth tail hM (Or.inl rfl) (Or.inl a0) fun n => absurd a0 n,
      inactiveZero_of_single_slot oth (fun _ => congrArg Leg.posPnl z) (fun n => absurd a0 n) pre.clean⟩
  · refine ⟨pre.rule hi hq oth tail hM (Or.inl rfl) ?_ fun _ => md.trans pre.mid,
      inactiveZero_of_single_slot oth (fun z => absurd (ac.symm.trans z) pre.act) (fun _ => flat) pre.clean⟩
    by_cases r0 : (Leg.read t (legPtrAt p i)).rawBasis = 0
    · exact Or.inr (Or.inr (Or.inl r0))
    · by_cases fl : (Leg.read b (legPtrAt p i)).side = SIDE_FLAT
      · exact Or.inr (Or.inl ((sd r0).trans fl))
      · exact Or.inr (Or.inr (Or.inr (by rw [sd r0, ek, pre.ek fl])))

end Percolator.Verify.AbstractOpenStepSide

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepSide."
