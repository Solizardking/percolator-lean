import Percolator.Verify.AbstractExactCoreSpecTradeClose
import Percolator.Verify.AbstractExactCoreSpecTradeFree
import Percolator.Verify.AbstractCoreSpecIdK

/-!
# Exact record-level spec for compiled `tradeCore` in bilateral close mode 1

`tradeCore_close_split` peels the compiled `tradeCore` prefix (argument loads, guards, slot lookup and
the two `settleAndRefreshLeg` runs, which the Settle shard specifies) down to `closeTail`, and
`tradeCore_close_exact` composes it with `closeTail_exact`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeCloseCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractCoreSpecDefs (step_clock settle_step)
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade (oracle_rule oracle_ite)
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractExactCoreSpecTradeClose Percolator.Verify.AbstractExactCoreSpecTradeFree

/-- The compiled `tradeCore` prefix in mode 1: clock, slot lookup, side guards and both settles. -/
structure ClosePrefix (d m pL pS args : Ptr) (s s1 s4 s5 : SvmState) (iL iS : UInt64) : Prop where
  clock : SymExec.SymFrame (fun _ => False) s s1
  clockStack : StackStep s s1 40
  qtyPos : s.readU64 (args + TradeArgs.qtyOff) > 0
  findL : findLegLoop pL (s1.readU64 (m + Market.marketIdOff)) 0 s1 = .ok iL s1
  findS : findLegLoop pS (s1.readU64 (m + Market.marketIdOff)) 0 s1 = .ok iS s1
  slotL : iL < MAX_LEGS
  slotS : iS < MAX_LEGS
  mktL : (Leg.read s1 (legPtrAt pL iL)).market = readPubkey s1 (s.readU64 (args + TradeArgs.mktKeyOff))
  mktS : (Leg.read s1 (legPtrAt pS iS)).market = readPubkey s1 (s.readU64 (args + TradeArgs.mktKeyOff))
  sideL : (Leg.read s1 (legPtrAt pL iL)).side = SIDE_LONG
  sideS : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_SHORT
  settleL : ∃ x, settleAndRefreshLeg d m pL iL s.slot false s1 = .ok x s4
  settleS : ∃ x, settleAndRefreshLeg d m pS iS s.slot false s4 = .ok x s5

theorem tradeCore_close_split {d m pL pS args : Ptr} {s s' : SvmState} (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s4 s5 iL iS, ClosePrefix d m pL pS args s s1 s4 s5 iL iS ∧
      closeTail m pL pS (s.readU8 (args + TradeArgs.allowWideCloseOff)) iL iS
        (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
        (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot (do
          freeLegIfEmpty pL iL
          freeLegIfEmpty pS iS) s5 = .ok () s' := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  obtain ⟨iL, s2, hfL, h2⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨e2, -⟩ := findLegLoop_spec _ _ _ _ _ _ hfL
  subst e2
  obtain ⟨iS, s3, hfS, h⟩ := (bind_ok_iff ..).mp h2
  clear h2
  obtain ⟨e3, -⟩ := findLegLoop_spec _ _ _ _ _ _ hfS
  subst e3
  obtain ⟨hlt, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hmL, h⟩ := HandlerStepAuto.step_guard (Leg.require_market_ok_iff _ _ _) h
  obtain ⟨hmS, h⟩ := HandlerStepAuto.step_guard (Leg.require_market_ok_iff _ _ _) h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  obtain ⟨hside, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨x4, s4, hset1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨x5, s5, hset2, h⟩ := (bind_ok_iff ..).mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlt hside
  exact ⟨_, s4, s5, iL, iS,
    ⟨hframe, hstack, hreq, hfL, hfS, hlt.1, hlt.2, hmL, hmS, hside.1, hside.2, ⟨x4, hset1⟩,
      ⟨x5, hset2⟩⟩, h⟩

/-- Exact refinement of compiled `tradeCore` in mode 1: after the prefix (whose two settle runs are
    exposed for the Settle shard), the six records at the final state read as
    `freeS (freeL (closeModel ..))` of the post-settle records at the raw reductions `sideCapAndRedU64`
    returned, `CloseOk` and the reduction bounds hold, and every other leg slot is untouched. -/
theorem tradeCore_close_exact {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s4 s5 iL iS redL redS sa sb, ClosePrefix d m pL pS args s s1 s4 s5 iL iS ∧
      iL.toNat < 8 ∧ iS.toNat < 8 ∧
      sideCapAndRedU64 (Market.read s5 m).oiLong (Market.read s5 m).rawBasisLong
        (Leg.read s5 (legPtrAt pL iL)).rawBasis (s.readU64 (args + TradeArgs.qtyOff)) s5 = .ok redL sa ∧
      sideCapAndRedU64 (Market.read s5 m).oiShort (Market.read s5 m).rawBasisShort
        (Leg.read s5 (legPtrAt pS iS)).rawBasis (s.readU64 (args + TradeArgs.qtyOff)) sa = .ok redS sb ∧
      SideCapOk (Market.read s5 m).oiLong (Market.read s5 m).rawBasisLong
        (Leg.read s5 (legPtrAt pL iL)).rawBasis (s.readU64 (args + TradeArgs.qtyOff)) redL ∧
      SideCapOk (Market.read s5 m).oiShort (Market.read s5 m).rawBasisShort
        (Leg.read s5 (legPtrAt pS iS)).rawBasis (s.readU64 (args + TradeArgs.qtyOff)) redS ∧
      CloseOk (TradeState.ofState s5 d m pL pS iL iS) (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) s.slot redL redS ∧
      Reads s' d m pL pS iL iS (freeS (freeL (closeModel (TradeState.ofState s5 d m pL pS iL iS)
        (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff)) s.slot
        redL redS))) ∧
      OtherLegs s5 s' pL iL ∧ OtherLegs s5 s' pS iS ∧ StackStep s s' 1056 := by
  obtain ⟨s1, s4, s5, iL, iS, pre, tail⟩ := tradeCore_close_split room hm h
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slotL
  have hiS : iS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slotS
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have st4 := settle_step qf.pfL hiL (Nat.le_trans (by decide) room1.1) room1.2 set1
  have room4 : StackRoom s4 960 := StackStep.room_after (need := 960) room1 st4
  have st5 := settle_step qf.pfS hiS (Nat.le_trans (by decide) room4.1) room4.2 set2
  have room5 : StackRoom s5 904 := StackStep.room_after (need := 904) room4 st5
  obtain ⟨redL, redS, sa, sb, u, hx1, hx2, b1, b2, ru, stu, oL, oS, ok, hk⟩ :=
    closeTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  have roomU : StackRoom u 424 := StackStep.room_after (need := 424) room5 stu
  obtain ⟨_, v, hf1, hf2⟩ := (bind_ok_iff ..).mp hk
  obtain ⟨rv, spv, oL1, oS1⟩ := freeL_exact qf hiL hiS ru roomU.2 hf1
  obtain ⟨rw', spw, oL2, oS2⟩ := freeS_exact qf hiL hiS rv (StackRoom.of_sp_eq roomU spv).2 hf2
  exact ⟨s1, s4, s5, iL, iS, redL, redS, sa, sb, pre, hiL, hiS, hx1, hx2, b1, b2, ok, rw',
    oL.trans (oL1.trans oL2), oS.trans (oS1.trans oS2),
    (pre.clockStack.trans (st4.trans (st5.trans (stu.trans
      (PeelFrameAuto.StackStep.of_sp_eq 0 (spw.trans spv)))))).mono (by omega)⟩

end Percolator.Verify.AbstractExactCoreSpecTradeCloseCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeCloseCore."
