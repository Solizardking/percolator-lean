import Percolator.Verify.AbstractOpenStepModes
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
import Percolator.Verify.AbstractWindDownBookTradeFrame

/-!
# `tradeCore` equity rule in modes 2 / 3 and for every mode

Mode 2 / 3 (hand-off) derives `TradeSides` from `tradeCore_handoff_split`, `handoffTail_exact` and
`freeL_exact`. `tradeCore_sides` then packages the three mode theorems with the wall frame of
`core_frame` and the stack bound of the exact specs, and `tradeCore_fill_both` restates it as
the one-step `TradeFillEquityRule` on both portfolios.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOpenStepHandoff

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeBilat
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
open Percolator.Verify.AbstractExactCoreSpecTradeOpenCore Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
open Percolator.Verify.AbstractExactCoreSpecTradeFree
open Percolator.Verify.AbstractOpenStepAlgebra Percolator.Verify.AbstractOpenStepModels
open Percolator.Verify.AbstractOpenStepSide Percolator.Verify.AbstractOpenStepModes

variable {d m pL pS args : Ptr} {iL iS : UInt64} {s t : SvmState}

/-- The clamp band of the `applyExecSpread` call inside a hand-off tail. -/
theorem handoff_band (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {mode : UInt8}
    {qty px fc cur oiSide rMktSide x : UInt64} {s1 : SvmState} {T : TradeState}
    (r : Reads s d m pL pS iL iS T) (room : StackRoom s 776)
    (hx : sideCapAndRedU64 oiSide rMktSide T.legL.rawBasis qty s = .ok x s1)
    (h : handoffTail d m pL pS mode iL iS qty px fc cur oiSide rMktSide s = .ok () t) :
    Band (debitL T x cur).mkt px := by
  unfold handoffTail at h
  dsimp only at h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rw [r.legL] at h
  obtain ⟨_, _, hy, h⟩ := (bind_ok_iff ..).mp h
  injection hx.symm.trans hy with e1 e2
  subst e1 e2
  obtain ⟨fx, st1⟩ := AbstractPoolBucketTradeRules.sideCap_rule (Nat.le_trans (by decide) room.1) room.2 hx
  have r1 := r.stackOnly qf hiL hiS (fx.to_memStackOr room.2)
  obtain ⟨s2, m2, st2, h⟩ := capCheck_skip (StackStep.room_after (need := 8) (room.mono (by omega)) st1) h
  have r2 := r1.stackOnly qf hiL hiS m2
  obtain ⟨_, s3, hd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c3, st3, -⟩ := debitLegRaw_exact qf.pfL hiL r2.ctxL
    (StackStep.room_after (need := 40) (room.mono (by omega)) (st1.trans st2)) hd
  have r3 : Reads s3 d m pL pS iL iS (debitL T x cur) := (r2.stepL qf hiL hiS c3).1
  have low : 8 ≤ s3.stackSp.toNat :=
    Nat.le_trans (by decide) (StackStep.room_after (need := 16) (room.mono (by omega)) ((st1.trans st2).trans st3)).1
  split at h
  all_goals
    obtain ⟨_, s4, hsp, -⟩ := (bind_ok_iff ..).mp h
    exact r3.mkt ▸ applyExecSpread_clamp_band _ _ _ _ _ _ _ low hsp

/-- Modes 2 / 3 (hand-off): the seller `pL` is debited, the buyer `pS` allocates and is credited. -/
theorem tradeCore_handoff_sides (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () t) :
    TradeSides m pL pS s t (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      true := by
  obtain ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, pre, tail⟩ := tradeCore_handoff_split room hm h
  have qpos : 0 < (s.readU64 (args + TradeArgs.qtyOff)).toNat := UInt64.lt_iff_toNat_lt.mp pre.qtyPos
  obtain ⟨kL1, kS1, m1⟩ := pure_kept qf (pre.clock.to_memStackOr room.2)
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have hmid : s1.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId m1
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slot
  obtain ⟨-, resL⟩ := findLegLoop_spec pL _ 0 iL s1 s1 pre.find
  have midL := (resL.elim (fun x => x.2.2.1.2) fun z => absurd (z.1 ▸ pre.slot) (by decide)).trans hmid
  obtain ⟨hiS, actS3, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ pre.alloc
  obtain ⟨kL3, m3, sp3⟩ := alloc_other qf.swap room1.2 pre.alloc
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  obtain ⟨stL, stS, mk5, room5⟩ := two_settles (n := 904) qf hiL hiS (StackRoom.of_sp_eq room1 sp3)
    (fun z => resL.active pre.slot ((congrArg Leg.active (kL3.2 iL hiL)).symm.trans z)) actS3 set1 set2
  obtain ⟨x, sx, u, hx, bnd, ru, stu, oL, oS, ok, hfree⟩ :=
    handoffTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  have roomU : StackRoom u 128 := StackStep.room_after (need := 128) room5 stu
  obtain ⟨rt, -, oLt, oSt⟩ := freeL_exact qf hiL hiS ru roomU.2 hfree
  obtain ⟨tL, tS⟩ := handoff_sideTail s.slot ok
    (handoff_band qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) hx tail)
  obtain ⟨dL, cS⟩ := handoff_legs s.slot bnd ok
  have mk1 : MktPriceBpsKEq (Market.read s1 m) (Market.read s m) := keq_of_eq m1 (.refl _)
  have mk3 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) := keq_of_eq (m3.trans m1) (.refl _)
  have mkD := debitedMkt_px (Market.read s5 m) (Leg.read s5 (legPtrAt pL iL)) x
  refine ⟨fun clL => ?_, fun clS => ?_, (keq_of_eq rt.mkt (handoff_px _ _ _ _ _ _ _)).trans (mk5.trans mk3)⟩
  · have r5 := stL s ((SideReady.same kL1 hiL (resL.active pre.slot) midL mk1 clL).other hiL kL3
      (keq_of_eq m3 (.refl _)))
    exact r5.debit hiL qpos (oL.trans oLt) rt.hdrL rt.legL tL (mkD.trans r5.mkt) dL
  · obtain ⟨-, r3⟩ := SideReady.alloc qf.pfS kS1 hmid mk1 clS pre.alloc
    have r5 := stS s r3
    exact r5.credit hiS qpos (oS.trans oSt) rt.hdrS rt.legS tS (mkD.trans r5.mkt) (Or.inr rfl) cS
      (mkD.trans r5.mkt)

/-- **One `tradeCore` run, any mode**: the two-sided sub-step rule (clamped unless a wide bilateral
close was requested), the wall frame and the stack bound. -/
theorem tradeCore_sides {fL fS : Ptr} (qf : QuadFrame d m fL fS) (room : StackRoom s 1056)
    (h : tradeCore d m fL fS args s = .ok () t) :
    TradeSides m fL fS s t (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      (if s.readU8 (args + TradeArgs.modeOff) = 1 then s.readU8 (args + TradeArgs.allowWideCloseOff) == 0
        else true) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  have wall := (AbstractWindDownBookTradeFrame.core_frame qf room h).to_memStackOr room.2
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_close_exact qf room h1 h
    rw [ite_eq_left h1]
    exact ⟨tradeCore_close_sides qf room h1 h, wall, st⟩
  rw [ite_eq_right h1]
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, st⟩ := tradeCore_open_exact qf room h0 h
    exact ⟨tradeCore_open_sides qf room h0 h, wall, st⟩
  by_cases h23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_handoff_exact qf room h23 h
    exact ⟨tradeCore_handoff_sides qf room h23 h, wall, st⟩
  exfalso
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨_, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp h8).2] at h
  simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne fun e => h23 (Or.inl e),
    beq_false_of_ne fun e => h23 (Or.inr e), Bool.or_self, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
  cases h

/-- The one-step `TradeFillEquityRule` on both portfolios, for any clamp flag `cl0` the run respects. -/
theorem tradeCore_fill_both {fL fS : Ptr} (qf : QuadFrame d m fL fS) (hSp : StackRoom s 1056) {cl0 : Bool}
    (hc : (if s.readU8 (args + TradeArgs.modeOff) = 1 then s.readU8 (args + TradeArgs.allowWideCloseOff) == 0
      else true) = true ∨ (if s.readU8 (args + TradeArgs.modeOff) = 1 then
        s.readU8 (args + TradeArgs.allowWideCloseOff) == 0 else true) = cl0)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice cl0 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice cl0 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  obtain ⟨sides, wall, st⟩ := tradeCore_sides qf hSp h
  exact ⟨fun c => ⟨TradeFillEquityRule.single hc (sides.1 c).1, (sides.1 c).2⟩,
    fun c => ⟨TradeFillEquityRule.single hc (sides.2.1 c).1, (sides.2.1 c).2⟩, sides.2.2, wall, st⟩

/-- `tradeCore_fill_both` at the trade's own clamp flag `allowWideClose == 0`. -/
theorem tradeCore_equity_both {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 1 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 1 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 :=
  tradeCore_fill_both qf hSp (by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl) h

end Percolator.Verify.AbstractOpenStepHandoff

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepHandoff."
