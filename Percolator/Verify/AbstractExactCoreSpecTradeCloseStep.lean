import Percolator.Verify.AbstractExactCoreSpecBilateral
import Percolator.Verify.AbstractExactCoreSpecSpread
import Percolator.Verify.AbstractExactCoreSpecLegSlot
import Percolator.Verify.AbstractPoolBucketTrace
import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.AbstractCensorshipBounds
import LeanSVM.Verify.Hygiene
/-!
# One-time factorization of `tradeCore` in mode 1 (bilateral close) (Issue #171, keystone)

`tradeCore_close_run` steps the compiled `tradeCore` ONCE for `mode = 1` and returns the run as an
explicit chain of intermediate states (`CloseWit`) linked by the exact kernel calls with their exact
arguments in source order (`TradeCloseRun`), every `require`d guard as a fact, and the stack room
available at each link, so consumers apply per-kernel specs without unfolding `tradeCore` again.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeCloseStep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open TypedChainComposition AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules

/-- Stack room left after a step that consumed at most `k` bytes. -/
theorem room_step {s u : SvmState} {n k r : Nat} (room : StackRoom s n) (st : StackStep s u k)
    (h : r + k ≤ n) : StackRoom u r :=
  ⟨by
    have h1 := room.1
    have h2 := st.1
    omega, Nat.le_trans st.2 room.2⟩

/-- A stack-only symbolic frame with its stack step, as a `StepOK`. -/
theorem stepOK_of_rule {s u : SvmState} {k : Nat} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (r : SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u k) : StepOK s u k :=
  ⟨r.2, r.1.to_memStackOr hHi, r.1.slotEq⟩

/-- What a successful `sideCapAndRedU64 oi rMkt rLeg qty` guarantees about its result `red`. -/
def CapFacts (oi rMkt rLeg qty red : UInt64) : Prop :=
  qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
    red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat

/-- Witnesses of a mode-1 `tradeCore` run: the two found leg slots, the ignored settle returns, the
    two raw reductions, and the intermediate states in source order. -/
structure CloseWit where
  /-- Slot of the long portfolio's leg on the market. -/
  slotL : UInt64
  /-- Slot of the short portfolio's leg on the market. -/
  slotS : UInt64
  /-- Ignored return value of the long settle. -/
  retL : UInt64
  /-- Ignored return value of the short settle. -/
  retS : UInt64
  /-- Raw-basis reduction of the long leg. -/
  redL : UInt64
  /-- Raw-basis reduction of the short leg. -/
  redS : UInt64
  /-- State after the clock read (all guards and lookups run here). -/
  s1 : SvmState
  /-- State after the long settle. -/
  sA : SvmState
  /-- State after the short settle (the six position reads happen here). -/
  sB : SvmState
  /-- State after the long `sideCapAndRedU64`. -/
  sC1 : SvmState
  /-- State after the short `sideCapAndRedU64`. -/
  sC : SvmState
  /-- State after `bilateralReduceCore`. -/
  sD : SvmState
  /-- State after `applyExecSpread`. -/
  sE : SvmState
  /-- State after the conditional `requirePortfolioIm`. -/
  sF : SvmState
  /-- State after the long `freeLegIfEmpty`. -/
  sG : SvmState

/-- Factorization of a successful mode-1 `tradeCore` run from `s` to `t` with argument values
    `mktKey`, `aw` (allowWideClose), `qty`, `px` (execPrice), `fc` (freshCtx). The clock slot is
    `s.slot`. -/
structure TradeCloseRun (d m pL pS mktKey : Ptr) (aw : UInt8) (qty px fc : UInt64) (s t : SvmState)
    (w : CloseWit) : Prop where
  qtyPos : qty > 0
  status : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN
  clock : StepOK s w.s1 40
  room1 : StackRoom w.s1 1016
  findL : findLegLoop pL (Market.read w.s1 m).marketId 0 w.s1 = .ok w.slotL w.s1
  findS : findLegLoop pS (Market.read w.s1 m).marketId 0 w.s1 = .ok w.slotS w.s1
  hiL : w.slotL.toNat < 8
  hiS : w.slotS.toNat < 8
  keyL : (Leg.read w.s1 (legPtrAt pL w.slotL)).market = readPubkey w.s1 mktKey
  keyS : (Leg.read w.s1 (legPtrAt pS w.slotS)).market = readPubkey w.s1 mktKey
  sideL : (Leg.read w.s1 (legPtrAt pL w.slotL)).side = SIDE_LONG
  sideS : (Leg.read w.s1 (legPtrAt pS w.slotS)).side = SIDE_SHORT
  settleL : settleAndRefreshLeg d m pL w.slotL s.slot false w.s1 = .ok w.retL w.sA
  roomA : StackRoom w.sA 960
  settleS : settleAndRefreshLeg d m pS w.slotS s.slot false w.sA = .ok w.retS w.sB
  roomB : StackRoom w.sB 904
  capL : sideCapAndRedU64 (Market.read w.sB m).oiLong (Market.read w.sB m).rawBasisLong
    (Leg.read w.sB (legPtrAt pL w.slotL)).rawBasis qty w.sB = .ok w.redL w.sC1
  capS : sideCapAndRedU64 (Market.read w.sB m).oiShort (Market.read w.sB m).rawBasisShort
    (Leg.read w.sB (legPtrAt pS w.slotS)).rawBasis qty w.sC1 = .ok w.redS w.sC
  capStepL : StepOK w.sB w.sC1 16
  roomC1 : StackRoom w.sC1 888
  capStepS : StepOK w.sC1 w.sC 16
  roomC : StackRoom w.sC 872
  bilat : bilateralReduceCore m pL pS w.slotL w.slotS qty w.redL w.redS s.slot true w.sC = .ok () w.sD
  roomD : StackRoom w.sD 760
  spread : applyExecSpread m pS pL qty px (aw == 0) w.sD = .ok () w.sE
  roomE : StackRoom w.sE 744
  im : (px ≠ 0 ∧ px ≠ (Market.read w.sE m).markPrice ∧ px > (Market.read w.sE m).markPrice ∧
      requirePortfolioIm pS fc s.slot w.sE = .ok () w.sF) ∨
    (px ≠ 0 ∧ px ≠ (Market.read w.sE m).markPrice ∧ ¬ px > (Market.read w.sE m).markPrice ∧
      requirePortfolioIm pL fc s.slot w.sE = .ok () w.sF) ∨
    ((px = 0 ∨ px = (Market.read w.sE m).markPrice) ∧ w.sF = w.sE)
  roomF : StackRoom w.sF 424
  freeL : freeLegIfEmpty pL w.slotL w.sF = .ok () w.sG
  roomG : StackRoom w.sG 424
  freeS : freeLegIfEmpty pS w.slotS w.sG = .ok () t
  stack : StackStep s t 1056
  capFactsL : CapFacts (Market.read w.sB m).oiLong (Market.read w.sB m).rawBasisLong
    (Leg.read w.sB (legPtrAt pL w.slotL)).rawBasis qty w.redL
  capFactsS : CapFacts (Market.read w.sB m).oiShort (Market.read w.sB m).rawBasisShort
    (Leg.read w.sB (legPtrAt pS w.slotS)).rawBasis qty w.redS

/-- The conditional initial-margin check of mode 1, split into its three cases. -/
theorem im_cases {pL pS : Ptr} {px markP fc cur : UInt64} {jp : Unit → SolanaM Unit} {s t : SvmState}
    (room : StackRoom s 320)
    (h : (if (px != 0 && px != markP) = true then
      if px > markP then
        requirePortfolioIm pS fc cur >>= jp
      else
        requirePortfolioIm pL fc cur >>= jp
      else jp ()) s = .ok () t) :
    ∃ sF, ((px ≠ 0 ∧ px ≠ markP ∧ px > markP ∧ requirePortfolioIm pS fc cur s = .ok () sF) ∨
        (px ≠ 0 ∧ px ≠ markP ∧ ¬ px > markP ∧ requirePortfolioIm pL fc cur s = .ok () sF) ∨
        ((px = 0 ∨ px = markP) ∧ sF = s)) ∧
      StackStep s sF 320 ∧ jp () sF = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hc, h⟩ | ⟨hc, h⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hgt, h⟩ | ⟨hgt, h⟩
    · obtain ⟨⟨⟩, sF, hIm, hJp⟩ := (bind_ok_iff ..).mp h
      exact ⟨sF, Or.inl ⟨hc.1, hc.2, hgt, hIm⟩,
        (AbstractLiqMode1Base.requirePortfolioIm_stack pS fc cur room hIm).2, hJp⟩
    · obtain ⟨⟨⟩, sF, hIm, hJp⟩ := (bind_ok_iff ..).mp h
      exact ⟨sF, Or.inr (Or.inl ⟨hc.1, hc.2, hgt, hIm⟩),
        (AbstractLiqMode1Base.requirePortfolioIm_stack pL fc cur room hIm).2, hJp⟩
  · refine ⟨s, Or.inr (Or.inr ⟨?_, rfl⟩), KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide), h⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact Classical.byContradiction fun hn => hc ⟨fun e => hn (Or.inl e), fun e => hn (Or.inr e)⟩

/-- Mode 1 (bilateral close) of `tradeCore`, stepped once: every successful run factors as a
    `TradeCloseRun`. The argument values are the reads of the `TradeArgs` struct at `s`. -/
theorem tradeCore_close_run {d m pL pS args mktKey : Ptr} {aw : UInt8} {qty px fc : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (hKey : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hAw : s.readU8 (args + TradeArgs.allowWideCloseOff) = aw)
    (hQty : s.readU64 (args + TradeArgs.qtyOff) = qty)
    (hPx : s.readU64 (args + TradeArgs.execPriceOff) = px)
    (hFc : s.readU64 (args + TradeArgs.freshCtxOff) = fc)
    (h : tradeCore d m pL pS args s = .ok () t) :
    ∃ w : CloseWit, TradeCloseRun d m pL pS mktKey aw qty px fc s t w := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h 13 using [step_clock]
  rw [hKey, hAw, hQty, hPx, hFc] at h
  rw [hQty] at hreq
  have ck : StepOK s s₁ 40 := stepOK_of_rule hHi ⟨hframe, hstack⟩
  have room1 : StackRoom s₁ 1016 := room_step room hstack (by decide)
  clear hF₁ hframe
  bdn slotL sF1 hFindL
  obtain ⟨e1, -⟩ := findLegLoop_spec pL _ 0 slotL s₁ sF1 hFindL
  subst sF1
  bdn slotS sF2 hFindS
  obtain ⟨e2, -⟩ := findLegLoop_spec pS _ 0 slotS s₁ sF2 hFindS
  subst sF2
  svm_symexec h 1
  have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2.1
  have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2.2
  bdn _ sRm1 hRmL
  obtain ⟨hMkL, e3⟩ := (Leg.require_market_ok_iff ..).mp hRmL
  subst sRm1
  bdn _ sRm2 hRmS
  obtain ⟨hMkS, e4⟩ := (Leg.require_market_ok_iff ..).mp hRmS
  subst sRm2
  svm_symexec h
  bdn retL sA hSetL
  bdn retS sB hSetS
  have stA := (settleAndRefreshLeg_frame qf.pfL hiL (room1.mono (by decide)) hSetL).stack
  have roomA : StackRoom sA 960 := room_step room1 stA (by decide)
  have stB := (settleAndRefreshLeg_frame qf.pfS hiS (roomA.mono (by decide)) hSetS).stack
  have roomB : StackRoom sB 904 := room_step roomA stB (by decide)
  replace h := HandlerStepAuto.step_get (Market.get_oiLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_oiShort_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisShort_ok_iff _) h
  bdn redL sC1 hCapL
  bdn redS sC hCapS
  have rL := sideCap_rule (roomB.mono (by decide)).1 roomB.2 hCapL
  have roomC1 : StackRoom sC1 888 := room_step roomB rL.2 (by decide)
  have rS := sideCap_rule (roomC1.mono (by decide)).1 roomC1.2 hCapS
  have roomC : StackRoom sC 872 := room_step roomC1 rS.2 (by decide)
  bdn _ sD hBil
  have stD := (bilat_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hiL hiS
    (roomC.mono (by decide)).1 roomC.2 hBil).1
  have roomD : StackRoom sD 760 := room_step roomC stD (by decide)
  bdn _ sE hSpr
  have stE := (spread_rule (Q := ⟨d, m, fun b => cond b pS pL⟩) (b := true) qf.swap
    (roomD.mono (by decide)).1 roomD.2 hSpr).1
  have roomE : StackRoom sE 744 := room_step roomD stE (by decide)
  replace h := HandlerStepAuto.step_get (Market.get_markPrice_ok_iff _) h
  obtain ⟨sF, hIm, stF, h⟩ := im_cases (roomE.mono (by decide)) h
  have roomF : StackRoom sF 424 := room_step roomE stF (by decide)
  bdn _ sG hFrL
  have stG := (free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hiL hFrL).1
  have stT := (free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf hiS h).1
  exact ⟨⟨slotL, slotS, retL, retS, redL, redS, s₁, sA, sB, sC1, sC, sD, sE, sF, sG⟩,
    hreq, hreq_1, ck, room1, hFindL, hFindS, hiL, hiS, hMkL, hMkS, hreq_3.1, hreq_3.2, hSetL, roomA, hSetS, roomB,
    hCapL, hCapS, stepOK_of_rule roomB.2 rL, roomC1, stepOK_of_rule roomC1.2 rS, roomC, hBil, roomD, hSpr, roomE,
    hIm,
    roomF, hFrL, room_step roomF stG (by decide), h,
    KernelSpecs.stackStep_mono (((((((((hstack.trans stA).trans stB).trans rL.2).trans rS.2).trans stD).trans
      stE).trans stF).trans stG).trans stT) (by decide),
    AbstractCensorshipBounds.sideCapAndRedU64_spec (roomB.mono (by decide)) hCapL,
    AbstractCensorshipBounds.sideCapAndRedU64_spec (roomC1.mono (by decide)) hCapS⟩

end Percolator.Verify.AbstractExactCoreSpecTradeCloseStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeCloseStep."
