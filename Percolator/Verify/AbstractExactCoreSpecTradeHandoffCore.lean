import Percolator.Verify.AbstractExactCoreSpecTradeHandoff
import Percolator.Verify.AbstractExactCoreSpecTradeFree
import Percolator.Verify.AbstractCoreSpecIdK

/-!
# Exact record-level spec for compiled `tradeCore` in hand-off modes 2 and 3

`tradeCore_handoff_split` peels the compiled `tradeCore` prefix (argument loads, guards, slot lookup and
the two `settleAndRefreshLeg` runs, which the Settle shard specifies) down to `handoffTail`, and
`tradeCore_handoff_exact` composes it with `handoffTail_exact`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractCoreSpecDefs (step_clock settle_step)
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade (oracle_rule oracle_ite)
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeHandoff
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeFree

/-- The compiled `tradeCore` prefix in modes 2 / 3: clock, side reads, slot lookup and both settles. -/
structure HandoffPrefix (d m pL pS args : Ptr) (s s1 s3 s4 s5 : SvmState) (iL iS oiSide rMktSide : UInt64) :
    Prop where
  clock : SymExec.SymFrame (fun _ => False) s s1
  clockStack : StackStep s s1 40
  qtyPos : s.readU64 (args + TradeArgs.qtyOff) > 0
  oiPos : oiSide > 0
  oi : oiSide = s1.readU64 (m + if (s.readU8 (args + TradeArgs.modeOff) == 2) = true
    then Market.oiLongOff else Market.oiShortOff)
  raw : rMktSide = s1.readU64 (m + if (s.readU8 (args + TradeArgs.modeOff) == 2) = true
    then Market.rawBasisLongOff else Market.rawBasisShortOff)
  qty : s.readU64 (args + TradeArgs.qtyOff) ≤ oiSide
  find : findLegLoop pL (s1.readU64 (m + Market.marketIdOff)) 0 s1 = .ok iL s1
  slot : iL < MAX_LEGS
  mktSell : (Leg.read s1 (legPtrAt pL iL)).market = readPubkey s1 (s.readU64 (args + TradeArgs.mktKeyOff))
  sideSell : (Leg.read s1 (legPtrAt pL iL)).side =
    if (s.readU8 (args + TradeArgs.modeOff) == 2) = true then SIDE_LONG else SIDE_SHORT
  sideBuy : (Leg.read s3 (legPtrAt pS iS)).side = SIDE_FLAT ∨ (Leg.read s3 (legPtrAt pS iS)).side =
    if (s.readU8 (args + TradeArgs.modeOff) == 2) = true then SIDE_LONG else SIDE_SHORT
  alloc : findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff))
    (s1.readU64 (m + Market.marketIdOff)) s1 = .ok iS s3
  settleL : ∃ x, settleAndRefreshLeg d m pL iL s.slot false s3 = .ok x s4
  settleS : ∃ x, settleAndRefreshLeg d m pS iS s.slot false s4 = .ok x s5

theorem tradeCore_handoff_split {d m pL pS args : Ptr} {s s' : SvmState} (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s3 s4 s5 iL iS oiSide rMktSide, HandoffPrefix d m pL pS args s s1 s3 s4 s5 iL iS oiSide rMktSide ∧
      handoffTail d m pL pS (s.readU8 (args + TradeArgs.modeOff)) iL iS (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
        oiSide rMktSide s5 = .ok () s' := by
  have hHi := room.2
  unfold tradeCore at h
  rcases hm with hm | hm
  all_goals
    svm_symexec h using [step_clock]
    replace h := oracle_ite h
    obtain ⟨oiSide, hoi, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨rMktSide, hrm, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨hq, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨iL, s2, hfind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨e2, -⟩ := findLegLoop_spec _ _ _ _ _ _ hfind
    subst e2
    obtain ⟨hlt, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨hmk, h⟩ := HandlerStepAuto.step_guard (Leg.require_market_ok_iff _ _ _) h
    replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
    obtain ⟨hside, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨iS, s3, halloc, h⟩ := (bind_ok_iff ..).mp h
    replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
    obtain ⟨hsideB, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨x4, s4, hset1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨x5, s5, hset2, h⟩ := (bind_ok_iff ..).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hsB := ((Bool.or_eq_true _ _).mp hsideB).imp beq_iff_eq.mp beq_iff_eq.mp
    exact ⟨s2, s3, s4, s5, iL, iS, oiSide, rMktSide,
      ⟨hframe, hstack, hreq, hq.1, ((loadU64_ok_iff ..).mp hoi).1, ((loadU64_ok_iff ..).mp hrm).1, hq.2,
        hfind, of_decide_eq_true hlt, hmk, beq_iff_eq.mp hside, hsB, halloc, ⟨x4, hset1⟩,
        ⟨x5, hset2⟩⟩, h⟩

/-- Exact refinement of compiled `tradeCore` in modes 2 / 3: after the prefix (whose two settle runs are
    exposed for the Settle shard), the six records at the final state read as `freeL (handoffModel ..)`
    of the post-settle records, `HandoffOk` and the `sideCapAndRedU64` bounds hold, and every other leg
    slot is untouched since the settles. -/
theorem tradeCore_handoff_exact {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s3 s4 s5 iL iS oiSide rMktSide rawXfer sx,
      HandoffPrefix d m pL pS args s s1 s3 s4 s5 iL iS oiSide rMktSide ∧ iL.toNat < 8 ∧ iS.toNat < 8 ∧
      sideCapAndRedU64 oiSide rMktSide (Leg.read s5 (legPtrAt pL iL)).rawBasis
        (s.readU64 (args + TradeArgs.qtyOff)) s5 = .ok rawXfer sx ∧
      SideCapOk oiSide rMktSide (Leg.read s5 (legPtrAt pL iL)).rawBasis
        (s.readU64 (args + TradeArgs.qtyOff)) rawXfer ∧
      HandoffOk (TradeState.ofState s5 d m pL pS iL iS) (s.readU8 (args + TradeArgs.modeOff))
        (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff)) s.slot
        oiSide rawXfer ∧
      Reads s' d m pL pS iL iS (freeL (handoffModel (TradeState.ofState s5 d m pL pS iL iS)
        (s.readU8 (args + TradeArgs.modeOff)) (s.readU64 (args + TradeArgs.qtyOff))
        (s.readU64 (args + TradeArgs.execPriceOff)) s.slot oiSide rawXfer)) ∧
      OtherLegs s5 s' pL iL ∧ OtherLegs s5 s' pS iS ∧ StackStep s s' 1056 := by
  obtain ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, pre, tail⟩ := tradeCore_handoff_split room hm h
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slot
  obtain ⟨hiS, -, -, -, -, -, sp3, -⟩ := TypedTradeWire3.findOrAllocLegSlot_pres qf.pfS _ _ pre.alloc
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have room3 : StackRoom s3 1016 := StackRoom.of_sp_eq room1 sp3
  have st4 := settle_step qf.pfL hiL (Nat.le_trans (by decide) room3.1) room3.2 set1
  have room4 : StackRoom s4 960 := StackStep.room_after (need := 960) room3 st4
  have st5 := settle_step qf.pfS hiS (Nat.le_trans (by decide) room4.1) room4.2 set2
  have room5 : StackRoom s5 904 := StackStep.room_after (need := 904) room4 st5
  obtain ⟨rawXfer, sx, u, hx, bnd, ru, stu, oL, oS, ok, hfree⟩ :=
    handoffTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  have roomU : StackRoom u 128 := StackStep.room_after (need := 128) room5 stu
  obtain ⟨rf, spf, oLf, oSf⟩ := freeL_exact qf hiL hiS ru roomU.2 hfree
  have total : StackStep s s' 1056 :=
    (pre.clockStack.trans ((TypedKernelInvPfl.StackStep.of_eq sp3 st4).trans (st5.trans
      (stu.trans (PeelFrameAuto.StackStep.of_sp_eq 0 spf))))).mono (by omega)
  exact ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, rawXfer, sx, pre, hiL, hiS, hx, bnd, ok, rf,
    oL.trans oLf, oS.trans oSf, total⟩

end Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore."
