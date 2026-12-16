import Percolator.Verify.AbstractExactCoreSpecTradeOpenFee
import Percolator.Verify.AbstractExactCoreSpecTradeCloseStep
import LeanSVM.Verify.Hygiene
/-!
# One-time factorization of `tradeCore` in mode 0 (open) (Issue #171, keystone)

`tradeCore_open_run` steps the compiled `tradeCore` ONCE for `mode = 0` and returns the run as an
explicit chain of intermediate states (`OpenWit`) linked by the exact kernel calls in source order
(`TradeOpenRun`): guards, both slot allocations, both settles, the spread, the pinned stack-only
computation with all its guards (`OpenGuards`), the fee block (`FeeBlock`), and the six market writes
with the credits and margin checks (`WriteRun`), each with the stack room available at that link.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeOpenStep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open TypedChainComposition AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractExactCoreSpecTradeCloseStep
open AbstractExactCoreSpecTradeOpenCalc AbstractExactCoreSpecTradeOpenFee

/-- Witnesses of a mode-0 `tradeCore` run: the two leg slots, the ignored settle returns, and the
    intermediate states in source order. -/
structure OpenWit where
  /-- Slot found or allocated in the long portfolio. -/
  slotL : UInt64
  /-- Slot found or allocated in the short portfolio. -/
  slotS : UInt64
  /-- Ignored return value of the long settle. -/
  retL : UInt64
  /-- Ignored return value of the short settle. -/
  retS : UInt64
  /-- State after the clock read (status and oracle guards run here). -/
  s1 : SvmState
  /-- State after the long slot allocation. -/
  sA : SvmState
  /-- State after the short slot allocation (the side guards read here). -/
  sB : SvmState
  /-- State after the long settle. -/
  sC : SvmState
  /-- State after the short settle. -/
  sD : SvmState
  /-- State after `applyExecSpread` (the computation reads the market and both legs here). -/
  sE : SvmState
  /-- State after the stack-only computation. -/
  sF : SvmState
  /-- State after the fee block. -/
  sG : SvmState
  /-- State after the six market position writes. -/
  sH : SvmState
  /-- State after the long credit. -/
  sI : SvmState
  /-- State after the short credit. -/
  sJ : SvmState
  /-- State after the long margin check. -/
  sK : SvmState

/-- Factorization of a successful mode-0 `tradeCore` run from `s` to `t` with argument values
    `mktKey`, `qty`, `px` (execPrice), `fc` (freshCtx). The clock slot is `s.slot`. -/
structure TradeOpenRun (d m pL pS mktKey : Ptr) (qty px fc : UInt64) (s t : SvmState) (w : OpenWit) :
    Prop where
  qtyPos : qty > 0
  status : (Market.read s m).status = STATUS_ACTIVE
  clock : StepOK s w.s1 40
  room1 : StackRoom w.s1 1016
  fresh : (if s.slot ≥ (Market.read w.s1 m).lastOracleSlot then s.slot - (Market.read w.s1 m).lastOracleSlot
    else 0) ≤ (Market.read w.s1 m).maxStaleness
  allocL : findOrAllocLegSlot pL mktKey (Market.read w.s1 m).marketId w.s1 = .ok w.slotL w.sA
  allocS : findOrAllocLegSlot pS mktKey (Market.read w.s1 m).marketId w.sA = .ok w.slotS w.sB
  hiL : w.slotL.toNat < 8
  hiS : w.slotS.toNat < 8
  roomA : StackRoom w.sA 1016
  roomB : StackRoom w.sB 1016
  sideL : (Leg.read w.sB (legPtrAt pL w.slotL)).side = SIDE_FLAT ∨
    (Leg.read w.sB (legPtrAt pL w.slotL)).side = SIDE_LONG
  sideS : (Leg.read w.sB (legPtrAt pS w.slotS)).side = SIDE_FLAT ∨
    (Leg.read w.sB (legPtrAt pS w.slotS)).side = SIDE_SHORT
  settleL : settleAndRefreshLeg d m pL w.slotL s.slot false w.sB = .ok w.retL w.sC
  roomC : StackRoom w.sC 960
  settleS : settleAndRefreshLeg d m pS w.slotS s.slot false w.sC = .ok w.retS w.sD
  roomD : StackRoom w.sD 904
  spread : applyExecSpread m pL pS qty px true w.sD = .ok () w.sE
  roomE : StackRoom w.sE 888
  calcStep : StepOK w.sE w.sF 72
  guards : OpenGuards (Market.read w.sE m) (Leg.read w.sE (legPtrAt pL w.slotL)).rawBasis
    (Leg.read w.sE (legPtrAt pS w.slotS)).rawBasis qty
  roomF : StackRoom w.sF 816
  fee : FeeBlock d m pL pS qty px (Market.read w.sE m).markPrice (oiRef (Market.read w.sE m) qty)
    (feeOf qty (Market.read w.sE m).markPrice (Market.read w.sE m).tradeFeeBps) w.sF w.sG
  roomG : StackRoom w.sG 816
  write : WriteRun d m pL pS w.slotL w.slotS fc s.slot (nOiL (Market.read w.sE m) qty)
    (nOiS (Market.read w.sE m) qty) (nRawL (Market.read w.sE m) qty) (nRawS (Market.read w.sE m) qty)
    (adlOf (nOiL (Market.read w.sE m) qty) (nRawL (Market.read w.sE m) qty))
    (adlOf (nOiS (Market.read w.sE m) qty) (nRawS (Market.read w.sE m) qty))
    (addL (Market.read w.sE m) qty) (addS (Market.read w.sE m) qty) w.sG t w.sH w.sI w.sJ w.sK
  stack : StackStep s t 1056

/-- Mode 0 (open) of `tradeCore`, stepped once: every successful run factors as a `TradeOpenRun`.
    The argument values are the reads of the `TradeArgs` struct at `s`. -/
theorem tradeCore_open_run {d m pL pS args mktKey : Ptr} {qty px fc : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (hKey : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hQty : s.readU64 (args + TradeArgs.qtyOff) = qty)
    (hPx : s.readU64 (args + TradeArgs.execPriceOff) = px)
    (hFc : s.readU64 (args + TradeArgs.freshCtxOff) = fc)
    (h : tradeCore d m pL pS args s = .ok () t) :
    ∃ w : OpenWit, TradeOpenRun d m pL pS mktKey qty px fc s t w := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h 13 using [step_clock]
  rw [hKey, hQty, hPx, hFc] at h
  rw [hQty] at hreq
  have ck : StepOK s s₁ 40 := stepOK_of_rule hHi ⟨hframe, hstack⟩
  have room1 : StackRoom s₁ 1016 := room_step room hstack (by decide)
  clear hF₁ hframe
  obtain ⟨_, hOr, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  unfold checkOracleFresh at hOr
  replace hOr := HandlerStepAuto.step_get (Market.get_lastOracleSlot_ok_iff _) hOr
  replace hOr := HandlerStepAuto.step_get (Market.get_maxStaleness_ok_iff _) hOr
  have hFresh := of_decide_eq_true ((require_ok_iff ..).mp hOr).1
  bdn slotL sA hAL
  bdn slotS sB hAS
  obtain ⟨stA, -, hiL⟩ := alloc_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf room1.2 hAL
  have roomA : StackRoom sA 1016 := room_step room1 stA (by decide)
  obtain ⟨stB, -, hiS⟩ := alloc_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf roomA.2 hAS
  have roomB : StackRoom sB 1016 := room_step roomA stB (by decide)
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  obtain ⟨gL, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨gS, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.or_eq_true, beq_iff_eq] at gL gS
  bdn retL sC hSetL
  bdn retS sD hSetS
  have stC := (settleAndRefreshLeg_frame qf.pfL hiL (roomB.mono (by decide)) hSetL).stack
  have roomC : StackRoom sC 960 := room_step roomB stC (by decide)
  have stD := (settleAndRefreshLeg_frame qf.pfS hiS (roomC.mono (by decide)) hSetS).stack
  have roomD : StackRoom sD 904 := room_step roomC stD (by decide)
  bdn _ sE hSpr
  have stE := (spread_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf
    (roomD.mono (by decide)).1 roomD.2 hSpr).1
  have roomE : StackRoom sE 888 := room_step roomD stE (by decide)
  have hT : calcTail d m pL pS slotL slotS qty px fc s.slot sE = .ok () t := by
    unfold calcTail feeTail
    exact h
  clear h
  obtain ⟨sF, stF, guards, hT⟩ := calcTail_run qf hiL hiS qty px fc s.slot rfl rfl rfl (roomE.mono (by decide)) hT
  have roomF : StackRoom sF 816 := room_step roomE stF.1 (by decide)
  obtain ⟨sG, fee, stG, hT⟩ := feeBlock_run qf hT
  have roomG : StackRoom sG 816 := room_step roomF stG (by decide)
  obtain ⟨sH, sI, sJ, sK, wr⟩ := writeTail_run qf hiL hiS (roomG.mono (by decide)) hT
  exact ⟨⟨slotL, slotS, retL, retS, s₁, sA, sB, sC, sD, sE, sF, sG, sH, sI, sJ, sK⟩,
    hreq, hreq_1, ck, room1, hFresh, hAL, hAS, hiL, hiS, roomA, roomB, gL, gS, hSetL, roomC, hSetS, roomD, hSpr,
    roomE, stF, guards, roomF, fee, roomG, wr,
    KernelSpecs.stackStep_mono ((((((((hstack.trans stA).trans stB).trans stC).trans stD).trans stE).trans
      stF.1).trans stG).trans wr.stack) (by decide)⟩

end Percolator.Verify.AbstractExactCoreSpecTradeOpenStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpenStep."
