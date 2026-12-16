import Percolator.Verify.AbstractExactCoreSpecTradeOpenTail
import Percolator.Verify.AbstractCoreSpecIdK
import Percolator.Verify.TypedCoreLiveOpsDischarge

/-!
# Exact record-level spec for compiled `tradeCore` in open mode 0

`tradeCore_open_split` peels the compiled `tradeCore` prefix (argument loads, guards, slot allocation and
the two `settleAndRefreshLeg` runs, which the Settle shard specifies) down to `openTail`, and
`tradeCore_open_exact` composes it with `openTail_exact`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeOpenCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractCoreSpecDefs (step_clock settle_step)
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade (oracle_rule oracle_ite)
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeOpen
open Percolator.Verify.AbstractExactCoreSpecTradeOpenTail

/-- The compiled `tradeCore` prefix in mode 0: clock, slot allocation and both settles. -/
structure OpenPrefix (d m pL pS args : Ptr) (s s1 s2 s3 s4 s5 : SvmState) (iL iS : UInt64) : Prop where
  clock : SymExec.SymFrame (fun _ => False) s s1
  clockStack : StackStep s s1 40
  qtyPos : s.readU64 (args + TradeArgs.qtyOff) > 0
  active : s.readU8 (m + Market.statusOff) = STATUS_ACTIVE
  allocL : findOrAllocLegSlot pL (s.readU64 (args + TradeArgs.mktKeyOff))
    (s1.readU64 (m + Market.marketIdOff)) s1 = .ok iL s2
  allocS : findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff))
    (s1.readU64 (m + Market.marketIdOff)) s2 = .ok iS s3
  sideL : (Leg.read s3 (legPtrAt pL iL)).side = SIDE_FLAT ∨ (Leg.read s3 (legPtrAt pL iL)).side = SIDE_LONG
  sideS : (Leg.read s3 (legPtrAt pS iS)).side = SIDE_FLAT ∨ (Leg.read s3 (legPtrAt pS iS)).side = SIDE_SHORT
  settleL : ∃ x, settleAndRefreshLeg d m pL iL s.slot false s3 = .ok x s4
  settleS : ∃ x, settleAndRefreshLeg d m pS iS s.slot false s4 = .ok x s5

theorem tradeCore_open_split {d m pL pS args : Ptr} {s s' : SvmState} (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s2 s3 s4 s5 iL iS, OpenPrefix d m pL pS args s s1 s2 s3 s4 s5 iL iS ∧
      openTail d m pL pS iL iS (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
        s5 = .ok () s' := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock, oracle_rule]
  obtain ⟨iL, s2, hallocL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨iS, s3, hallocS, h⟩ := (bind_ok_iff ..).mp h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  obtain ⟨hsL, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hsS, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨x4, s4, hset1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨x5, s5, hset2, h⟩ := (bind_ok_iff ..).mp h
  simp only [Bool.or_eq_true, beq_iff_eq] at hsL hsS
  exact ⟨s₁, s2, s3, s4, s5, iL, iS,
    ⟨hframe, hstack, hreq, hreq_1, hallocL, hallocS, hsL, hsS, ⟨x4, hset1⟩, ⟨x5, hset2⟩⟩, h⟩

/-- Exact refinement of compiled `tradeCore` in mode 0: after the prefix (whose two settle runs are
    exposed for the Settle shard), the six records read as `openModel` of the post-settle records,
    every other leg slot is untouched since the settles, and `OpenOk` holds on the post-settle records. -/
theorem tradeCore_open_exact {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s2 s3 s4 s5 iL iS, OpenPrefix d m pL pS args s s1 s2 s3 s4 s5 iL iS ∧
      iL.toNat < 8 ∧ iS.toNat < 8 ∧
      Reads s' d m pL pS iL iS (openModel (TradeState.ofState s5 d m pL pS iL iS)
        (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff)) s.slot) ∧
      OtherLegs s5 s' pL iL ∧ OtherLegs s5 s' pS iS ∧
      OpenOk (TradeState.ofState s5 d m pL pS iL iS) (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) ∧ StackStep s s' 1056 := by
  obtain ⟨s1, s2, s3, s4, s5, iL, iS, pre, tail⟩ := tradeCore_open_split room hm h
  obtain ⟨hiL, -, -, -, -, -, sp2, -⟩ := TypedTradeWire3.findOrAllocLegSlot_pres qf.pfL _ _ pre.allocL
  obtain ⟨hiS, -, -, -, -, -, sp3, -⟩ := TypedTradeWire3.findOrAllocLegSlot_pres qf.pfS _ _ pre.allocS
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have room3 : StackRoom s3 1016 := StackRoom.of_sp_eq (StackRoom.of_sp_eq room1 sp2) sp3
  have st4 := settle_step qf.pfL hiL (Nat.le_trans (by decide) room3.1) room3.2 set1
  have room4 : StackRoom s4 960 := StackStep.room_after (need := 960) room3 st4
  have st5 := settle_step qf.pfS hiS (Nat.le_trans (by decide) room4.1) room4.2 set2
  have room5 : StackRoom s5 904 := StackStep.room_after (need := 904) room4 st5
  obtain ⟨rd, stu, oL, oS, g⟩ :=
    openTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  exact ⟨s1, s2, s3, s4, s5, iL, iS, pre, hiL, hiS, rd, oL, oS, g,
    (pre.clockStack.trans ((TypedKernelInvPfl.StackStep.of_eq (sp3.trans sp2) st4).trans
      (st5.trans stu))).mono (by omega)⟩

end Percolator.Verify.AbstractExactCoreSpecTradeOpenCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpenCore."
