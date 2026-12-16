import Percolator.Verify.AbstractExactCoreSpecNettedSplit
import Percolator.Verify.AbstractExactCoreSpecTradeOpenCore
import Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
import LeanSVM.Verify.Hygiene

/-!
# Exact record-level spec for the compiled netting kernel `tradeNettedCore`

`tradeNettedCore` has no settle prefix of its own: it reads both close caps, allocates a sub-args block
and runs `tradeCore` up to three times (close, hand-off, open), each call settling its own two legs.
`tradeNettedCore_exact` returns that netting decision as a `Netted` chain in which every call is related
by its per-mode exact model (`closeModel`, `handoffModel`, `openModel`) on the records read after that
call's settles, with the model arguments rewritten to the caller's exec price and slot.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecNetted

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractExactCoreSpecTradeOpen Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff
open Percolator.Verify.AbstractExactCoreSpecTradeOpenCore Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
open Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
open Percolator.Verify.AbstractExactCoreSpecNettedCall Percolator.Verify.AbstractExactCoreSpecNettedSplit

/-- Exact open call (mode 0) from call-entry state `u`: after the prefix (whose two settle runs end in
    `s5`), the six records read as `openModel` of the post-settle records at `(q, px, cur)`. -/
def OpenStep (d m pL pS sub : Ptr) (q px cur : UInt64) (u t : SvmState) : Prop :=
  ∃ s1 s2 s3 s4 s5 iL iS, OpenPrefix d m pL pS sub u s1 s2 s3 s4 s5 iL iS ∧ iL.toNat < 8 ∧ iS.toNat < 8 ∧
    Reads t d m pL pS iL iS (openModel (TradeState.ofState s5 d m pL pS iL iS) q px cur) ∧
    OtherLegs s5 t pL iL ∧ OtherLegs s5 t pS iS ∧ OpenOk (TradeState.ofState s5 d m pL pS iL iS) q px ∧
    StackStep u t 1056

/-- Exact bilateral close call (mode 1) from call-entry state `u`: the six records read as
    `freeS (freeL (closeModel ..))` of the post-settle records at the two `sideCapAndRedU64` results. -/
def CloseStep (d m pL pS sub : Ptr) (q px cur : UInt64) (u t : SvmState) : Prop :=
  ∃ s1 s4 s5 iL iS redL redS sa sb, ClosePrefix d m pL pS sub u s1 s4 s5 iL iS ∧
    iL.toNat < 8 ∧ iS.toNat < 8 ∧
    sideCapAndRedU64 (Market.read s5 m).oiLong (Market.read s5 m).rawBasisLong
      (Leg.read s5 (legPtrAt pL iL)).rawBasis q s5 = .ok redL sa ∧
    sideCapAndRedU64 (Market.read s5 m).oiShort (Market.read s5 m).rawBasisShort
      (Leg.read s5 (legPtrAt pS iS)).rawBasis q sa = .ok redS sb ∧
    SideCapOk (Market.read s5 m).oiLong (Market.read s5 m).rawBasisLong
      (Leg.read s5 (legPtrAt pL iL)).rawBasis q redL ∧
    SideCapOk (Market.read s5 m).oiShort (Market.read s5 m).rawBasisShort
      (Leg.read s5 (legPtrAt pS iS)).rawBasis q redS ∧
    CloseOk (TradeState.ofState s5 d m pL pS iL iS) q px cur redL redS ∧
    Reads t d m pL pS iL iS
      (freeS (freeL (closeModel (TradeState.ofState s5 d m pL pS iL iS) q px cur redL redS))) ∧
    OtherLegs s5 t pL iL ∧ OtherLegs s5 t pS iS ∧ StackStep u t 1056

/-- Exact hand-off call (mode 2 or 3) from call-entry state `u`: the six records read as
    `freeL (handoffModel ..)` of the post-settle records at the transferred raw basis. -/
def HandoffStep (d m pL pS sub : Ptr) (md : UInt8) (q px cur : UInt64) (u t : SvmState) : Prop :=
  ∃ s1 s3 s4 s5 iL iS oiSide rMktSide rawXfer sx,
    HandoffPrefix d m pL pS sub u s1 s3 s4 s5 iL iS oiSide rMktSide ∧ iL.toNat < 8 ∧ iS.toNat < 8 ∧
    sideCapAndRedU64 oiSide rMktSide (Leg.read s5 (legPtrAt pL iL)).rawBasis q s5 = .ok rawXfer sx ∧
    SideCapOk oiSide rMktSide (Leg.read s5 (legPtrAt pL iL)).rawBasis q rawXfer ∧
    HandoffOk (TradeState.ofState s5 d m pL pS iL iS) md q px cur oiSide rawXfer ∧
    Reads t d m pL pS iL iS
      (freeL (handoffModel (TradeState.ofState s5 d m pL pS iL iS) md q px cur oiSide rawXfer)) ∧
    OtherLegs s5 t pL iL ∧ OtherLegs s5 t pS iS ∧ StackStep u t 1056

/-- The exact step of one `tradeCore` call in mode `md`. -/
def CoreStep (d m pL pS sub : Ptr) (md : UInt8) (q px cur : UInt64) (u t : SvmState) : Prop :=
  if md = 0 then OpenStep d m pL pS sub q px cur u t
  else if md = 1 then CloseStep d m pL pS sub q px cur u t
  else HandoffStep d m pL pS sub md q px cur u t

/-- The exact per-call relation: a `Call` record together with its `CoreStep`. -/
def ExactC (d m key : Ptr) (px fc cur : UInt64) (sub pL pS : Ptr) (md : UInt8) (q : UInt64)
    (s t : SvmState) : Prop :=
  ∃ u, Call d m pL pS sub key px fc cur md q s u t ∧ CoreStep d m pL pS sub md q px cur u t

variable {d m pL pS pB sub key args : Ptr} {px fc cur q : UInt64} {md : UInt8} {s u t s' : SvmState}

theorem CoreStep.open (h : CoreStep d m pL pS sub 0 q px cur u t) : OpenStep d m pL pS sub q px cur u t := h

theorem CoreStep.close (h : CoreStep d m pL pS sub 1 q px cur u t) : CloseStep d m pL pS sub q px cur u t := h

theorem CoreStep.handoff2 (h : CoreStep d m pL pS sub 2 q px cur u t) :
    HandoffStep d m pL pS sub 2 q px cur u t := h

theorem CoreStep.handoff3 (h : CoreStep d m pL pS sub 3 q px cur u t) :
    HandoffStep d m pL pS sub 3 q px cur u t := h

/-- Every `tradeCore` call of the netting satisfies the exact step of its mode. -/
theorem call_exact (qf : QuadFrame d m pL pS) (c : Call d m pL pS sub key px fc cur md q s u t)
    (hmd : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3) : CoreStep d m pL pS sub md q px cur u t := by
  rcases hmd with e | e | e | e
  · have x := tradeCore_open_exact qf c.room (c.mode.trans e) c.run
    rw [c.qty, c.pins.px, c.slot] at x
    subst e
    exact x
  · have x := tradeCore_close_exact qf c.room (c.mode.trans e) c.run
    rw [c.qty, c.pins.px, c.slot] at x
    subst e
    exact x
  · have x := tradeCore_handoff_exact qf c.room (Or.inl (c.mode.trans e)) c.run
    rw [c.qty, c.pins.px, c.slot, c.mode] at x
    subst e
    exact x
  · have x := tradeCore_handoff_exact qf c.room (Or.inr (c.mode.trans e)) c.run
    rw [c.qty, c.pins.px, c.slot, c.mode] at x
    subst e
    exact x

/-- Exact refinement of compiled `tradeNettedCore`, from the successful run alone: the netting decision
    is the `Netted` chain (close caps read, then the close, hand-off and open stages on quantities that
    add up to `qty` without wrapping), and every `tradeCore` call in it satisfies the exact per-mode model
    of its own post-settle records at the caller's exec price and slot. -/
theorem tradeNettedCore_exact (qf : QuadFrame d m pB pS) (room : StackRoom s 3368)
    (h : tradeNettedCore d m pB pS args s = .ok () s') :
    0 < s.readU64 (args + TradeArgs.qtyOff) ∧
    Netted (ExactC d m (s.readU64 (args + TradeArgs.mktKeyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot) m pB pS (s.readU64 (m + Market.marketIdOff))
      (s.readU64 (args + TradeArgs.qtyOff)) s s' ∧ StackStep s s' 3368 := by
  obtain ⟨hq, net, st⟩ := tradeNettedCore_split qf room h
  refine ⟨hq, net.imp (fun sub md q u t hmd ⟨v, c⟩ => ⟨v, c, call_exact qf c ?_⟩)
    (fun sub md q u t hmd ⟨v, c⟩ => ⟨v, c, call_exact qf.swap c ?_⟩), st⟩
  · exact hmd.elim Or.inl fun e => Or.inr (Or.inr (Or.inr e))
  · exact hmd.elim (fun e => Or.inr (Or.inl e)) fun e => Or.inr (Or.inr (Or.inl e))

end Percolator.Verify.AbstractExactCoreSpecNetted

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecNetted."
