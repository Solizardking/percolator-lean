import Percolator.Verify.AbstractOpenStepSide
import Percolator.Verify.AbstractOpenStepModels
import Percolator.Verify.AbstractExactCoreSpecTradeOpenCore
import Percolator.Verify.AbstractExactCoreSpecTradeCloseCore

/-!
# `tradeCore` equity rules in modes 0 and 1, from the exact `Trade` specs

`TradeSides` is the two-sided sub-step equity rule of one `tradeCore` run. Mode 0 (open) and mode 1
(bilateral close) derive it from `tradeCore_open_split` / `tradeCore_close_split`, the exact tails
`openTail_exact` / `closeTail_exact`, and the record algebra of `AbstractOpenStepModels`. The only byte
level fact added here is the spread clamp band, read off the `applyExecSpread` call of the tail.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOpenStepModes

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractExactCoreSpecTradeOpen Percolator.Verify.AbstractExactCoreSpecTradeOpenTail
open Percolator.Verify.AbstractExactCoreSpecTradeOpenCore Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractExactCoreSpecTradeCloseCore Percolator.Verify.AbstractExactCoreSpecTradeBilat
open Percolator.Verify.AbstractExactCoreSpecTradeFree
open Percolator.Verify.AbstractOpenStepAlgebra Percolator.Verify.AbstractOpenStepModels
open Percolator.Verify.AbstractOpenStepSide

variable {d m pL pS args : Ptr} {iL iS : UInt64} {s a b c t : SvmState}

/-- Two-sided sub-step equity rule of one `tradeCore` run of `qty` at `px` with clamp flag `cl`. -/
def TradeSides (m pL pS : Ptr) (s t : SvmState) (qty px : UInt64) (cl : Bool) : Prop :=
  (InactiveLegsZeroPnl s pL → TradeSubStepEquityRule (Market.read s m) qty px cl
    (PortfolioSnap.ofState s pL) (PortfolioSnap.ofState t pL) ∧ InactiveLegsZeroPnl t pL) ∧
  (InactiveLegsZeroPnl s pS → TradeSubStepEquityRule (Market.read s m) qty px cl
    (PortfolioSnap.ofState s pS) (PortfolioSnap.ofState t pS) ∧ InactiveLegsZeroPnl t pS) ∧
  MktPriceBpsKEq (Market.read t m) (Market.read s m)

/-- A stack-only step keeps both portfolios and the market. -/
theorem pure_kept (qf : QuadFrame d m pL pS) (w : MemStackOr a b (fun _ => False)) :
    Kept a b pL ∧ Kept a b pS ∧ Market.read b m = Market.read a m :=
  ⟨Kept.of_wall qf.pfL.vp w fun _ _ z => z, Kept.of_wall qf.pfS.vp w fun _ _ z => z,
    Market.read_eq_of_memStackOr qf.pfL.vm w fun _ _ z => z⟩

/-- `findOrAllocLegSlot` on `pL` keeps `pS` and the market. -/
theorem alloc_other (qf : QuadFrame d m pL pS) {key mid : UInt64} (hHi : a.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot pL key mid a = .ok iL b) :
    Kept a b pS ∧ Market.read b m = Market.read a m ∧ b.stackSp = a.stackSp := by
  obtain ⟨-, -, -, -, -, mem, hsp, -⟩ := findOrAllocLegSlot_pres qf.pfL key mid h
  have w := mem.to_memStackOr hHi
  exact ⟨Kept.of_wall qf.pfS.vp w fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx,
    Market.read_eq_of_memStackOr qf.pfL.vm w fun _ hx =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx, hsp⟩

/-- `settleAndRefreshLeg` on `pL` keeps `pS`. -/
theorem settle_other (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) {cur sf : UInt64} (room : StackRoom a 56)
    (act : (Leg.read a (legPtrAt pL iL)).active ≠ 0)
    (h : settleAndRefreshLeg d m pL iL cur false a = .ok sf b) :
    Kept a b pS ∧ MktPriceBpsKEq (Market.read b m) (Market.read a m) ∧ StackStep a b 56 := by
  have pr := settleAndRefreshLeg_pres qf.pfL hiL cur act room h
  exact ⟨Kept.of_wall qf.pfS.vp (pr.2.2.2.2.2.1.to_memStackOr room.2) fun x hx hw =>
      hw.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) fun hw =>
        hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx),
    settle_px qf.pfL hiL room act h, pr.2.2.2.2.2.2.1⟩

/-- The two settles every `tradeCore` mode runs: each side goes from `SideReady` to `SideSettled`. -/
theorem two_settles (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {cur x y : UInt64}
    {n : Nat} (room : StackRoom a (n + 112)) (actL : (Leg.read a (legPtrAt pL iL)).active ≠ 0)
    (actS : (Leg.read a (legPtrAt pS iS)).active ≠ 0)
    (hL : settleAndRefreshLeg d m pL iL cur false a = .ok x b)
    (hS : settleAndRefreshLeg d m pS iS cur false b = .ok y c) :
    (∀ s, SideReady m pL iL s a → SideSettled m pL iL s c) ∧
    (∀ s, SideReady m pS iS s a → SideSettled m pS iS s c) ∧
    MktPriceBpsKEq (Market.read c m) (Market.read a m) ∧ StackRoom c n := by
  have roomA : StackRoom a 56 := room.mono (by omega)
  obtain ⟨kS, mkB, stB⟩ := settle_other qf hiL roomA actL hL
  have roomB : StackRoom b (n + 56) := StackStep.room_after (need := n + 56) (room.mono (by omega)) stB
  have actS' : (Leg.read b (legPtrAt pS iS)).active ≠ 0 := fun z =>
    actS ((congrArg Leg.active (kS.2 iS hiS)).symm.trans z)
  obtain ⟨kL, mkC, stC⟩ := settle_other qf.swap hiS (roomB.mono (by omega)) actS' hS
  exact ⟨fun _ r => (r.settle qf.pfL hiL roomA hL).other hiL kL mkC,
    fun _ r => (r.other hiS kS mkB).settle qf.pfS hiS (roomB.mono (by omega)) hS, mkC.trans mkB,
    StackStep.room_after (need := n) roomB stC⟩

/-- Mode 0 (open): both sides allocate, settle and are credited. -/
theorem tradeCore_open_sides (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore d m pL pS args s = .ok () t) :
    TradeSides m pL pS s t (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      true := by
  obtain ⟨s1, s2, s3, s4, s5, iL, iS, pre, tail⟩ := tradeCore_open_split room hm h
  have qpos : 0 < (s.readU64 (args + TradeArgs.qtyOff)).toNat := UInt64.lt_iff_toNat_lt.mp pre.qtyPos
  obtain ⟨kL1, kS1, m1⟩ := pure_kept qf (pre.clock.to_memStackOr room.2)
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have hmid : s1.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId m1
  obtain ⟨hiL, actL2, -⟩ := findOrAllocLegSlot_pres qf.pfL _ _ pre.allocL
  obtain ⟨kS2, m2, sp2⟩ := alloc_other qf room1.2 pre.allocL
  obtain ⟨hiS, actS3, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ pre.allocS
  obtain ⟨kL3, m3, sp3⟩ := alloc_other qf.swap (sp2 ▸ room1.2) pre.allocS
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  obtain ⟨stL, stS, mk5, room5⟩ := two_settles (n := 904) qf hiL hiS
    (StackRoom.of_sp_eq room1 (sp3.trans sp2))
    (fun z => actL2 ((congrArg Leg.active (kL3.2 iL hiL)).symm.trans z)) actS3 set1 set2
  have mk3 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) :=
    keq_of_eq (m3.trans (m2.trans m1)) (.refl _)
  have band : Band (Market.read s5 m) (s.readU64 (args + TradeArgs.execPriceOff)) := by
    unfold openTail at tail
    obtain ⟨_, s6, hSpr, _⟩ := (bind_ok_iff ..).mp tail
    exact applyExecSpread_clamp_band _ _ _ _ _ _ _ (Nat.le_trans (by decide) room5.1) hSpr
  obtain ⟨rd, -, oL, oS, ok⟩ :=
    openTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  obtain ⟨tL, tS⟩ := open_sideTail s.slot ok band
  obtain ⟨cL, cS⟩ := open_credited s.slot qpos ok
  refine ⟨fun clL => ?_, fun clS => ?_, (keq_of_eq rd.mkt (open_px _ _ _ _)).trans (mk5.trans mk3)⟩
  · obtain ⟨-, r2⟩ := SideReady.alloc qf.pfL kL1 hmid (keq_of_eq m1 (.refl _)) clL pre.allocL
    have r5 := stL s (r2.other hiL kL3 (keq_of_eq m3 (.refl _)))
    exact r5.credit hiL qpos oL rd.hdrL rd.legL tL r5.mkt (Or.inr rfl) cL r5.mkt
  · obtain ⟨-, r3⟩ := SideReady.alloc qf.pfS (kS1.trans kS2) hmid (keq_of_eq (m2.trans m1) (.refl _)) clS
      pre.allocS
    have r5 := stS s r3
    exact r5.credit hiS qpos oS rd.hdrS rd.legS tS r5.mkt (Or.inr rfl) cS r5.mkt

/-- The clamp band of the `applyExecSpread` call inside a clamped bilateral close. -/
theorem close_band (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {wide : UInt8}
    {qty px fc cur redL redS : UInt64} {k : SolanaM Unit} {s1 s2 : SvmState} {T : TradeState}
    (r : Reads s d m pL pS iL iS T) (room : StackRoom s 480) (hw : (wide == 0) = true)
    (hx1 : sideCapAndRedU64 T.mkt.oiLong T.mkt.rawBasisLong T.legL.rawBasis qty s = .ok redL s1)
    (hx2 : sideCapAndRedU64 T.mkt.oiShort T.mkt.rawBasisShort T.legS.rawBasis qty s1 = .ok redS s2)
    (h : closeTail m pL pS wide iL iS qty px fc cur k s = .ok () t) :
    Band (bilatModel T qty redL redS cur).mkt px := by
  unfold closeTail at h
  dsimp only at h
  replace h := HandlerStepAuto.step_get (Market.get_oiLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_oiShort_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisShort_ok_iff _) h
  rw [r.mkt, r.legL, r.legS] at h
  obtain ⟨_, _, hy1, h⟩ := (bind_ok_iff ..).mp h
  injection hx1.symm.trans hy1 with e1 e2
  subst e1 e2
  obtain ⟨_, _, hy2, h⟩ := (bind_ok_iff ..).mp h
  injection hx2.symm.trans hy2 with e1 e2
  subst e1 e2
  obtain ⟨f1, st1⟩ := TypedCoreLiveOpsDischarge.FinancialTrade.sideCap_rule
    (Nat.le_trans (by decide) room.1) room.2 hx1
  have room1 : StackRoom s1 464 := StackStep.room_after (need := 464) room st1
  obtain ⟨f2, st2⟩ := TypedCoreLiveOpsDischarge.FinancialTrade.sideCap_rule
    (Nat.le_trans (by decide) room1.1) room1.2 hx2
  have room2 : StackRoom s2 448 := StackStep.room_after (need := 448) room1 st2
  have r2 := (r.stackOnly qf hiL hiS (f1.to_memStackOr room.2)).stackOnly qf hiL hiS (f2.to_memStackOr room1.2)
  obtain ⟨_, s3, hb, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨r3, st3, -⟩ := bilateralReduceCore_exact qf hiL hiS r2 (room2.mono (by decide)) hb
  have room3 : StackRoom s3 336 := StackStep.room_after (need := 336) room2 st3
  obtain ⟨_, s4, hsp, -⟩ := (bind_ok_iff ..).mp h
  rw [hw] at hsp
  exact r3.mkt ▸ applyExecSpread_clamp_band _ _ _ _ _ _ _ (Nat.le_trans (by decide) room3.1) hsp

/-- Mode 1 (bilateral close): both sides settle, are debited and possibly freed. -/
theorem tradeCore_close_sides (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1) (h : tradeCore d m pL pS args s = .ok () t) :
    TradeSides m pL pS s t (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      (s.readU8 (args + TradeArgs.allowWideCloseOff) == 0) := by
  obtain ⟨s1, s4, s5, iL, iS, pre, tail⟩ := tradeCore_close_split room hm h
  have qpos : 0 < (s.readU64 (args + TradeArgs.qtyOff)).toNat := UInt64.lt_iff_toNat_lt.mp pre.qtyPos
  obtain ⟨kL1, kS1, m1⟩ := pure_kept qf (pre.clock.to_memStackOr room.2)
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room pre.clockStack
  have hmid : s1.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId m1
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slotL
  have hiS : iS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp pre.slotS
  obtain ⟨-, resL⟩ := findLegLoop_spec pL _ 0 iL s1 s1 pre.findL
  obtain ⟨-, resS⟩ := findLegLoop_spec pS _ 0 iS s1 s1 pre.findS
  have midL := (resL.elim (fun x => x.2.2.1.2) fun z => absurd (z.1 ▸ pre.slotL) (by decide)).trans hmid
  have midS := (resS.elim (fun x => x.2.2.1.2) fun z => absurd (z.1 ▸ pre.slotS) (by decide)).trans hmid
  obtain ⟨x4, set1⟩ := pre.settleL
  obtain ⟨x5, set2⟩ := pre.settleS
  obtain ⟨stL, stS, mk5, room5⟩ := two_settles (n := 904) qf hiL hiS room1 (resL.active pre.slotL)
    (resS.active pre.slotS) set1 set2
  obtain ⟨redL, redS, sa, sb, u, hx1, hx2, -, -, ru, stu, oL, oS, ok, hk⟩ :=
    closeTail_exact qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) tail
  obtain ⟨_, v, hf1, hf2⟩ := (bind_ok_iff ..).mp hk
  have roomU : StackRoom u 424 := StackStep.room_after (need := 424) room5 stu
  obtain ⟨rv, spv, oLv, oSv⟩ := freeL_exact qf hiL hiS ru roomU.2 hf1
  obtain ⟨rt, -, oLt, oSt⟩ := freeS_exact qf hiL hiS rv (spv ▸ roomU.2) hf2
  obtain ⟨tL, tS⟩ := close_sideTail s.slot ok fun hw =>
    close_band qf hiL hiS (Reads.init s5 d m pL pS iL iS) (room5.mono (by decide)) hw hx1 hx2 tail
  obtain ⟨dL, dS⟩ := close_debited (TradeState.ofState s5 d m pL pS iL iS)
    (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff)) s.slot redL redS
  have mk1 : MktPriceBpsKEq (Market.read s1 m) (Market.read s m) := keq_of_eq m1 (.refl _)
  refine ⟨fun clL => ?_, fun clS => ?_, (keq_of_eq rt.mkt (close_px _ _ _ _ _ _)).trans (mk5.trans mk1)⟩
  · have r5 := stL s (SideReady.same kL1 hiL (resL.active pre.slotL) midL mk1 clL)
    exact r5.debit hiL qpos (oL.trans (oLv.trans oLt)) rt.hdrL rt.legL tL ((bilat_px _ _ _ _ _).trans r5.mkt) dL
  · have r5 := stS s (SideReady.same kS1 hiS (resS.active pre.slotS) midS mk1 clS)
    exact r5.debit hiS qpos (oS.trans (oSv.trans oSt)) rt.hdrS rt.legS tS ((bilat_px _ _ _ _ _).trans r5.mkt) dS

end Percolator.Verify.AbstractOpenStepModes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepModes."
