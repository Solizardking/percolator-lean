import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecTradeCloseStep
import Percolator.Verify.AbstractExactCoreSpecDuoFrame
import Percolator.Verify.AbstractResolveDebtTradeCoreB0
import LeanSVM.Verify.Hygiene
/-!
# Mode-1 `tradeCore` debt step from the one-time factorization (Issue #171)

`mode1_debt` re-derives the legacy `AbstractResolveDebtTradeClose.mode1_debt` (identical statement)
from `tradeCore_close_run`: the compiled `tradeCore` is not unfolded here. Each link of the chain is
discharged by a per-kernel debt rule applied to that link's run equation.
-/
namespace Percolator.Verify.AbstractResolveDebtTradeClose
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA AbstractResolveDebtTradeCoreB0
open AbstractExactCoreSpecTradeCloseStep AbstractExactCoreSpecSettleModel AbstractExactCoreSpecLegRaw
open AbstractExactCoreSpecDuo AbstractExactCoreSpecBilateral AbstractExactCoreSpecSpread

/-- A stack-only step is a debt step that keeps the market and every leg of both portfolios. -/
theorem stack_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (mem : MemStackOr s t (fun _ => False))
    (hsp : t.stackSp.toNat ≤ s.stackSp.toNat) :
    TradeDebtStep pid c mk m pL pS s t ∧ MktLegsPres m pL pS s t :=
  have hM := mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim) ▸ mktDebtFieldsEq_refl _
  have hL := legs_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim)
  have hS := legs_eq_of_memStackOr_avoid qf.pfS mem (fun _ h => h.elim)
  ⟨TradeDebtStep.of_pres hM hL hS hsp, hM, hL, hS⟩

/-- `debitQ` never changes the market key of the leg. -/
theorem debitQ_leg_market (q : Quad) (r cs : UInt64) : (debitQ q r cs).leg.market = q.leg.market := by
  unfold debitQ debitPre
  split
  all_goals rfl

/-- `bilateralReduceCore` keeps the market key of both selected legs (from its exact spec). -/
theorem bilat_market {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS qty redL redS cs : UInt64}
    {req : Bool} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {s t : SvmState} (room : StackRoom s 112)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cs req s = .ok () t) :
    (Leg.read t (legPtrAt pL iL)).market = (Leg.read s (legPtrAt pL iL)).market ∧
    (Leg.read t (legPtrAt pS iS)).market = (Leg.read s (legPtrAt pS iS)).market := by
  obtain ⟨at', -, -⟩ := bilateralReduceCore_exact qf hiL hiS qty redL redS cs req
    (x := ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s pL, Leg.read s (legPtrAt pL iL),
      PortfolioHeader.read s pS, Leg.read s (legPtrAt pS iS)⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ room h
  rw [at'.rlL, at'.rlS]
  exact ⟨debitQ_leg_market _ redL cs, debitQ_leg_market _ redS cs⟩

/-- `applyExecSpread` keeps every debt-relevant market field and every leg (from its exact spec). -/
theorem spread_pres {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {qty px : UInt64} {clamp : Bool}
    {s t : SvmState} (room : StackRoom s 16) (h : applyExecSpread m pL pS qty px clamp s = .ok () t) :
    MktLegsPres m pL pS s t := by
  obtain ⟨hd, -⟩ := applyExecSpread_exact qf qty px clamp
    (x := ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s pL, Leg.read s (legPtrAt pL 0),
      PortfolioHeader.read s pS, Leg.read s (legPtrAt pS 0)⟩) rfl rfl rfl room h
  exact ⟨hd.rm ▸ mktDebtFieldsEq_refl _, hd.legsL, hd.legsS⟩

/-- Releasing a slot of `pL` leaves every leg of the disjoint portfolio `pS`. -/
theorem other_free {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty pL i s = .ok () t) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := fun j hj =>
  have mem := (AbstractExactCoreSpecLegSlot.freeLegIfEmpty_exact qf.pfL hi h).2.2.2.2.2.2.1
  Leg.read_eq_of_mem_agree (qf.pfS.leg hj).vl fun x hx => Eq.symm <| mem x fun hIn =>
    not_inSpan_of_spansDisjoint qf.disjLS
      (legLayout.elemSpan_sub_totalSpan qf.pfS.vp hj ((legLayout_ptr pS j).symm ▸ hx))
      (legLayout.elemSpan_sub_totalSpan qf.pfL.vp hi ((legLayout_ptr pL i).symm ▸ hIn))

/-- The conditional margin check of mode 1 (as factored by `TradeCloseRun.im`) is a stack-only debt
    step in each of its three cases. -/
theorem im_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {fc cur : UInt64}
    {A B C D : Prop} {sE sF : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom sE 320)
    (h : (A ∧ B ∧ C ∧ requirePortfolioIm pS fc cur sE = .ok () sF) ∨
      (A ∧ B ∧ ¬ C ∧ requirePortfolioIm pL fc cur sE = .ok () sF) ∨ (D ∧ sF = sE)) :
    StackStep sE sF 320 ∧ TradeDebtStep pid c mk m pL pS sE sF ∧ MktLegsPres m pL pS sE sF := by
  rcases h with ⟨_, _, _, hIm⟩ | ⟨_, _, _, hIm⟩ | ⟨_, rfl⟩
  · obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ fc cur room hIm
    exact ⟨st, stack_debt qf mem st.2⟩
  · obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ fc cur room hIm
    exact ⟨st, stack_debt qf mem st.2⟩
  · exact ⟨KernelSpecs.stackStep_mono (StackStep.refl _ 0) (by decide), TradeDebtStep.refl _ _ _ _ _ _ _,
      MktLegsPres.refl _ _ _ _⟩

/-- `tradeCore` mode 1 (bilateral close) is a `TradeDebtStep`, derived from `tradeCore_close_run`
    without unfolding `tradeCore`. Statement identical to the legacy `mode1_debt`. -/
theorem mode1_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨w, r⟩ := tradeCore_close_run qf room hm hKeyPtr rfl rfl rfl rfl h
  have hiL := r.hiL
  have hiS := r.hiS
  have memClk := r.clock.2.1
  have hKeyS1 : readPubkey w.s1 mktKey = mk :=
    (ctx.read_pres (memClk.weaken fun _ hf => hf.elim)).trans hKeyRd
  have dClk : TradeDebtStep pid c mk m pL pS s w.s1 := (stack_debt qf memClk r.clock.1.2).1
  have hNotRes : (Market.read w.s1 m).status ≠ STATUS_RESOLVED := by
    rw [mkt_eq_of_memStackOr_avoid qf.pfL memClk fun _ hf => hf.elim]
    rcases r.status with h1 | h2
    · rw [h1]
      decide
    · rw [h2]
      decide
  obtain ⟨-, hFirstL⟩ := findLegLoop_spec pL _ 0 w.slotL w.s1 w.s1 r.findL
  obtain ⟨-, hFirstS⟩ := findLegLoop_spec pS _ 0 w.slotS w.s1 w.s1 r.findS
  have ltL : w.slotL < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hiL
  have ltS : w.slotS < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hiS
  have hActL0 : (Leg.read w.s1 (legPtrAt pL w.slotL)).active ≠ 0 :=
    hFirstL.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ ltL) (by decide)
  have hActS0 : (Leg.read w.s1 (legPtrAt pS w.slotS)).active ≠ 0 :=
    hFirstS.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ ltS) (by decide)
  have hMkL : (Leg.read w.s1 (legPtrAt pL w.slotL)).market = mk := r.keyL.trans hKeyS1
  have hMkS : (Leg.read w.s1 (legPtrAt pS w.slotS)).market = mk := r.keyS.trans hKeyS1
  have room1 : StackRoom w.s1 56 := r.room1.mono (by decide)
  have roomA : StackRoom w.sA 56 := r.roomA.mono (by decide)
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiL room1 hActL0 hMkL r.settleL
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS roomA
      (hS_S1 w.slotS hiS ▸ hActS0) (hS_S1 w.slotS hiS ▸ hMkS) r.settleS
  have dS2 := dS2'.swap
  have sideA := settle_step_side_helper qf hiL room1 hActL0 r.settleL
  have sideB := settle_step_side_helper qf.swap hiS roomA (hS_S1 w.slotS hiS ▸ hActS0) r.settleS
  have hNotRes2 : (Market.read w.sB m).status ≠ STATUS_RESOLVED := by
    rw [sideB.1, sideA.1]
    exact hNotRes
  have capOK := r.capStepL.trans r.capStepS
  obtain ⟨dCap, -, hLC, hSC⟩ := stack_debt (pid := pid) (c := c) (mk := mk) qf capOK.2.1 capOK.1.2
  have hMC : Market.read w.sC m = Market.read w.sB m :=
    mkt_eq_of_memStackOr_avoid qf.pfL capOK.2.1 fun _ hf => hf.elim
  have roomC : StackRoom w.sC 112 := r.roomC.mono (by decide)
  have stB := (AbstractPoolBucketTradeRules.bilat_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hiL hiS
    roomC.1 roomC.2 r.bilat).1
  obtain ⟨hMkL_B0, hMkS_B0⟩ := bilat_market qf hiL hiS roomC r.bilat
  have stSpr := (AbstractPoolBucketTradeRules.spread_rule (Q := ⟨d, m, fun b => cond b pS pL⟩) (b := true) qf.swap
    (r.roomD.mono (by decide)).1 r.roomD.2 r.spread).1
  have hPresSpr := spread_pres qf.swap (r.roomD.mono (by decide)) r.spread
  have hPresSpr' := hPresSpr.swap
  have dSpr : TradeDebtStep pid c mk m pL pS w.sD w.sE :=
    TradeDebtStep.of_pres hPresSpr'.1 hPresSpr'.2.1 hPresSpr'.2.2 stSpr.2
  obtain ⟨stIm, dIm, hPresIm⟩ := im_debt (pid := pid) (c := c) (mk := mk) qf (r.roomE.mono (by decide)) r.im
  have stFr1 := (AbstractPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hiL
    r.freeL).1
  have stFr2 := (AbstractPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf hiS
    r.freeS).1
  have dPre : TradeDebtStep pid c mk m pL pS s w.sC := ((dClk.trans dS1).trans dS2).trans dCap
  refine ⟨r.stack, tradeDebtStep_chain dPre ((((stB.trans stSpr).trans stIm).trans stFr1).trans stFr2).2
    fun ext u0 hStInit => ?_⟩
  have rClk := dClk.step ext u0 hStInit
  have rLP1 := hLP1 ext _ rClk.2.2.2.1
  have rS1 := dS1.step ext _ rClk.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hMkL_S2 : (Leg.read w.sB (legPtrAt pL w.slotL)).market = mk := by
    rw [hL_S2 w.slotL hiL, rLP1.1.2.1]
    exact hMkL
  have hMkS_S2 : (Leg.read w.sB (legPtrAt pS w.slotS)).market = mk := by
    rw [rLP2.1.2.1, hS_S1 w.slotS hiS]
    exact hMkS
  have hSideL_C : (Leg.read w.sC (legPtrAt pL w.slotL)).side = SIDE_LONG := by
    rw [hLC w.slotL hiL, hL_S2 w.slotL hiL, rLP1.1.2.2.2.1]
    exact r.sideL
  have hSideS_C : (Leg.read w.sC (legPtrAt pS w.slotS)).side = SIDE_SHORT := by
    rw [hSC w.slotS hiS, rLP2.1.2.2.2.1, hS_S1 w.slotS hiS]
    exact r.sideS
  have hSetL_C : (Leg.read w.sC (legPtrAt pL w.slotL)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read w.sC m) SIDE_LONG := by
    have hne : (Leg.read w.sA (legPtrAt pL w.slotL)).side ≠ SIDE_FLAT := by
      rw [rLP1.1.2.2.2.1, r.sideL]
      decide
    have hpos : 0 < (Leg.read w.sA (legPtrAt pL w.slotL)).rawBasis.toNat := by
      have w0 := rS1.2.2.2.1.2.1 w.slotL hiL
      have hrb : (Leg.read w.sA (legPtrAt pL w.slotL)).rawBasis ≠ 0 := fun e => hne (w0.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP1.2 hne hpos
    rw [rLP1.1.2.2.2.1, r.sideL] at hK
    rw [hLC w.slotL hiL, hL_S2 w.slotL hiL, hMC]
    simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte, rS2.1] using hK
  have hSetS_C : (Leg.read w.sC (legPtrAt pS w.slotS)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read w.sC m) SIDE_SHORT := by
    have hne : (Leg.read w.sB (legPtrAt pS w.slotS)).side ≠ SIDE_FLAT := by
      rw [rLP2.1.2.2.2.1, hS_S1 w.slotS hiS, r.sideS]
      decide
    have hpos : 0 < (Leg.read w.sB (legPtrAt pS w.slotS)).rawBasis.toNat := by
      have w0 := rS2.2.2.2.1.2.2 w.slotS hiS
      have hrb : (Leg.read w.sB (legPtrAt pS w.slotS)).rawBasis ≠ 0 := fun e => hne (w0.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP2.2 hne hpos
    rw [rLP2.1.2.2.2.1, hS_S1 w.slotS hiS, r.sideS] at hK
    rw [hSC w.slotS hiS, hMC]
    exact hK
  have dBil := (bilat_debt_step (pid := pid) (c := c) (mk := mk) qf hiL hiS roomC
    (by
      rw [hLC w.slotL hiL, hL_S2 w.slotL hiL, rLP1.1.1]
      exact hActL0)
    (by
      rw [hLC w.slotL hiL]
      exact hMkL_S2)
    hSideL_C hSetL_C
    (by
      rw [hSC w.slotS hiS, rLP2.1.1, hS_S1 w.slotS hiS]
      exact hActS0)
    (by
      rw [hSC w.slotS hiS]
      exact hMkS_S2)
    hSideS_C hSetS_C (hMC ▸ hNotRes2) r.bilat).2
  have hMkL_Im : (Leg.read w.sF (legPtrAt pL w.slotL)).market = mk := by
    rw [hPresIm.2.1 w.slotL hiL, hPresSpr'.2.1 w.slotL hiL]
    exact hMkL_B0.trans ((hLC w.slotL hiL).symm ▸ hMkL_S2)
  have hMkS_Im : (Leg.read w.sF (legPtrAt pS w.slotS)).market = mk := by
    rw [hPresIm.2.2 w.slotS hiS, hPresSpr'.2.2 w.slotS hiS]
    exact hMkS_B0.trans ((hSC w.slotS hiS).symm ▸ hMkS_S2)
  obtain ⟨-, dFr1⟩ := free_debt_step (pid := pid) (c := c) (mk := mk) qf hiL (Or.inr hMkL_Im) r.freeL
  have hS_Fr1 : Leg.read w.sG (legPtrAt pS w.slotS) = Leg.read w.sF (legPtrAt pS w.slotS) :=
    (other_free qf hiL r.freeL) w.slotS hiS
  obtain ⟨-, dFr2'⟩ :=
    free_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS (Or.inr (hS_Fr1.symm ▸ hMkS_Im)) r.freeS
  exact dBil.trans (((dSpr.trans dIm).trans dFr1).trans dFr2'.swap)

end Percolator.Verify.AbstractResolveDebtTradeClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeClose."
