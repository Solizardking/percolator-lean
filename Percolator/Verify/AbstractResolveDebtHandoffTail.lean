import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffFee
import Percolator.Verify.AbstractResolveDebtTradeCoreB0
import LeanSVM.Verify.Hygiene
/-!
# Debt step of the `tradeCore` hand-off tail (Issue #171)

From a `TradeHandoffRun` (the one-time factorization of `tradeCore` in `mode = 2 / 3`) this leaf
derives the `TradeDebtStep` of the part after the remaining-cap guard: seller debit, spread, fee
block, buyer credit, margin checks and slot release. `tradeCore` is not unfolded here: every link of
the run is consumed by a per-kernel fact applied to that link's run equation (committed exact specs
for the spread and the fee block, legacy per-kernel debt rules for the rest).
-/
namespace Percolator.Verify.AbstractResolveDebtHandoffTail
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA AbstractResolveDebtTradeCoreB0
open AbstractExactCoreSpecSpread AbstractExactCoreSpecTradeHandoffSteps AbstractExactCoreSpecTradeHandoffStep
open AbstractExactCoreSpecTradeHandoffFee

variable {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {mode : UInt8}
  {key qty px fc : UInt64} {s t : SvmState} {x : HandoffTrace}

/-- A stack-only step keeps the debt-relevant market fields and every leg of both portfolios. -/
theorem pres_of_stack (qf : QuadFrame d m pL pS) {u v : SvmState} (mem : MemStackOr u v (fun _ => False)) :
    MktLegsPres m pL pS u v :=
  ⟨mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
   legs_eq_of_memStackOr_avoid qf.pfL mem fun _ hf => hf.elim,
   legs_eq_of_memStackOr_avoid qf.pfS mem fun _ hf => hf.elim⟩

/-- The spread link keeps the market and every leg (from `applyExecSpread_exact`). -/
theorem pres_of_spread (qf : QuadFrame d m pL pS) (run : TradeHandoffRun d m pL pS mode key qty px fc s t x)
    (rooms : HandoffRooms s t x) : MktLegsPres m pL pS x.sDb x.sSp := by
  by_cases h2 : mode = 2
  · have st := (applyExecSpread_exact
      (x := ⟨Dex.read x.sDb d, _, _, Leg.read x.sDb (legPtrAt pS 0), _, Leg.read x.sDb (legPtrAt pL 0)⟩)
      qf.swap qty px true rfl rfl rfl (rooms.rDb.mono (by decide)) (run.spreadLong h2)).1
    exact ⟨st.rm ▸ mktDebtFieldsEq_refl _, st.legsS, st.legsL⟩
  · have st := (applyExecSpread_exact
      (x := ⟨Dex.read x.sDb d, _, _, Leg.read x.sDb (legPtrAt pL 0), _, Leg.read x.sDb (legPtrAt pS 0)⟩)
      qf qty px true rfl rfl rfl (rooms.rDb.mono (by decide)) (run.spreadShort h2)).1
    exact ⟨st.rm ▸ mktDebtFieldsEq_refl _, st.legsL, st.legsS⟩

/-- The fee block keeps the debt-relevant market fields and every leg (from `handoffFee_post`). -/
theorem pres_of_fee (qf : QuadFrame d m pL pS) {markP oiSide fee : UInt64} {u v : SvmState}
    (hf : HandoffFee d m pL pS qty px markP oiSide fee u v) : MktLegsPres m pL pS u v := by
  by_cases hp : fee > 0
  · obtain ⟨-, hM, -, -, lL, lS, -⟩ := handoffFee_post qf hf hp
    refine ⟨?_, lL, lS⟩
    rw [hM]
    exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl := hf.1 hp
    exact MktLegsPres.refl _ _ _ _

/-- Debt step of the hand-off tail, from the state `x.sD` after the remaining-cap guard to the end,
    given the leg facts the prefix establishes at `x.sD`. -/
theorem handoff_tail_debt (qf : QuadFrame d m pL pS) (run : TradeHandoffRun d m pL pS mode key qty px fc s t x)
    (rooms : HandoffRooms s t x)
    (hLeSell : x.rawXfer.toNat ≤ (Leg.read x.sD (legPtrAt pL x.slotSell)).rawBasis.toNat)
    (hActSell : (Leg.read x.sD (legPtrAt pL x.slotSell)).active ≠ 0)
    (hMkSell : (Leg.read x.sD (legPtrAt pL x.slotSell)).market = mk)
    (hSideSell : (Leg.read x.sD (legPtrAt pL x.slotSell)).side = hoSide mode)
    (hSetSell : (Leg.read x.sD (legPtrAt pL x.slotSell)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read x.sD m) (hoSide mode))
    (hActBuy : (Leg.read x.sD (legPtrAt pS x.slotBuy)).active ≠ 0)
    (hMkBuy : (Leg.read x.sD (legPtrAt pS x.slotBuy)).market = mk)
    (hSideBuy : (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = SIDE_FLAT ∨
      (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = hoSide mode)
    (hSetBuy : (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = hoSide mode →
      (Leg.read x.sD (legPtrAt pS x.slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read x.sD m) (hoSide mode)) :
    TradeDebtStep pid c mk m pL pS x.sD t := by
  have hiSell := run.sellLt
  have hiBuy := run.buyLt
  have hDb := run.debit
  have rD40 : StackRoom x.sD 40 := rooms.rD.mono (by decide)
  have hPresDb := debitLegRaw_pres qf.pfL hiSell x.rawXfer s.slot hActSell rD40 hDb
  have hDbDebt := debitLegRaw_debt qf.pfL hiSell x.rawXfer s.slot rD40 hLeSell hDb
  have hMidSt : StackStep x.sDb x.sFee 32 :=
    (rooms.stSpread.trans run.feeStep.1).trans rooms.stFeeBlock
  have hMidPres : MktLegsPres m pL pS x.sDb x.sFee :=
    ((pres_of_spread qf run rooms).trans (pres_of_stack qf run.feeStep.2.1)).trans (pres_of_fee qf run.feeBlock)
  have hTS : hoSide mode = SIDE_LONG ∨ hoSide mode = SIDE_SHORT := by
    unfold hoSide
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨stH, dH⟩ := handoff_commit_debt (pid := pid) (c := c) (mk := mk) qf hiSell hiBuy
    (rooms.rD.mono (by decide)) hTS run.capGuards.2.2.1 hLeSell hActSell hMkSell hSideSell hSetSell
    hActBuy hMkBuy hSideBuy hSetBuy hDb hMidSt hMidPres run.credit
  have hS1 : Leg.read x.sDb (legPtrAt pS x.slotBuy) = Leg.read x.sD (legPtrAt pS x.slotBuy) :=
    legs_eq_of_memStackOr_avoid qf.pfS (hPresDb.2.2.2.2.2.1.to_memStackOr rD40.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) x.slotBuy hiBuy
  have rFee40 : StackRoom x.sFee 40 := rooms.rFee.mono (by decide)
  have hPresCr := creditLegRaw_pres qf.pfS hiBuy (hoSide mode) x.rawXfer s.slot
    (hMidPres.2.2 x.slotBuy hiBuy ▸ hS1 ▸ hActBuy) rFee40 run.credit
  have hMkSell_3 : (Leg.read x.sCr (legPtrAt pL x.slotSell)).market = mk := by
    have hL23 := legs_eq_of_memStackOr_avoid qf.pfL (hPresCr.2.2.2.2.2.1.to_memStackOr rFee40.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm)
        (fun hs => not_inSpan_of_spansDisjoint qf.disjLS hs hp)) x.slotSell hiSell
    rw [hL23, hMidPres.2.1 x.slotSell hiSell, hDbDebt.2.2.1]
    exact hMkSell
  have rCr320 : StackRoom x.sCr 320 := rooms.rCr.mono (by decide)
  obtain ⟨-, dIm1'⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap rCr320 run.imBuy
  obtain ⟨memIm1, -⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack pS fc s.slot rCr320 run.imBuy
  have hMkSell_Im1 : (Leg.read x.sIm1 (legPtrAt pL x.slotSell)).market = mk := by
    rw [legs_eq_of_memStackOr_avoid qf.pfL memIm1 (fun _ hf => hf.elim) x.slotSell hiSell]
    exact hMkSell_3
  have rIm320 : StackRoom x.sIm1 320 := rooms.rIm1.mono (by decide)
  obtain ⟨dIm2, hMkSell_Im2⟩ : TradeDebtStep pid c mk m pL pS x.sIm1 x.sIm2 ∧
      (Leg.read x.sIm2 (legPtrAt pL x.slotSell)).market = mk := by
    cases hp : sellerPaid mode px (x.mark m)
    · rw [run.imSell.2 hp]
      exact ⟨TradeDebtStep.refl _ _ _ _ _ _ _, hMkSell_Im1⟩
    · have hIm := run.imSell.1 hp
      obtain ⟨memIm2, -⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack pL fc s.slot rIm320 hIm
      refine ⟨(requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf rIm320 hIm).2, ?_⟩
      rw [legs_eq_of_memStackOr_avoid qf.pfL memIm2 (fun _ hf => hf.elim) x.slotSell hiSell]
      exact hMkSell_Im1
  obtain ⟨-, dFr⟩ := free_debt_step (pid := pid) (c := c) (mk := mk) qf hiSell (Or.inr hMkSell_Im2) run.free
  exact ((dH.trans dIm1'.swap).trans dIm2).trans dFr

end Percolator.Verify.AbstractResolveDebtHandoffTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtHandoffTail."
