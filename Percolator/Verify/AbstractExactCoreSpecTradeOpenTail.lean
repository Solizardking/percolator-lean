import Percolator.Verify.AbstractExactCoreSpecTradeOpen
import Percolator.Verify.AbstractExactCoreSpecTradeBilat

/-!
# Exact refinement of the `tradeCore` open tail (mode 0)

`openTail_exact`: from a successful `openTail` run alone, the six records read as `openModel`, every
other leg slot is untouched, and `OpenOk` holds on the post-settle records.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeOpenTail

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradePrims
open Percolator.Verify.AbstractExactCoreSpecTradeFee Percolator.Verify.AbstractExactCoreSpecTradeStack
open Percolator.Verify.AbstractExactCoreSpecTradeOpen

/-- Exact rule for the six-field market write shared by the open and the bilateral reduction. -/
theorem mkt6_rule {α : Type} {k : SolanaM α} {a : α} {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) {oiL oiS rL rS adlL adlS : UInt64}
    (h : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rL
      Market.set_rawBasisShort m rS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS
      k) s = .ok a t) :
    ∃ u, u.stackSp = s.stackSp ∧ k u = .ok a t ∧
      Ctx s0 u d m p lp D
        { M with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS, adlLong := adlL,
                 adlShort := adlS } H L := by
  ctx_peel h
  exact ⟨_, by mkt6_sp, h, c⟩

/-- Exact refinement of the `tradeCore` open tail (mode 0). -/
theorem openTail_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {qty px fc cur : UInt64} {s t : SvmState}
    {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 816)
    (h : openTail d m pL pS iL iS qty px fc cur s = .ok () t) :
    Reads t d m pL pS iL iS (openModel T qty px cur) ∧ StackStep s t 816 ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS ∧ OpenOk T qty px := by
  unfold openTail at h
  dsimp only at h
  bdn _ s1 hsp
  obtain ⟨r1, st1, oL1, oS1, okSp⟩ := applyExecSpread_exact qf hiL hiS r (room.mono (by omega)) hsp
  obtain ⟨-, em, eL, eS⟩ := spreadModel_frame T qty px
  have rm1 : Market.read s1 m = T.mkt := r1.mkt.trans em
  have room1 : StackRoom s1 800 := StackStep.room_after (need := 800) room st1
  replace h := HandlerStepAuto.step_get (Market.get_oiLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_oiShort_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisShort_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_maxOi_ok_iff _) h
  rw [rm1] at h
  obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨g1, h⟩ := SvmPeel.bind_require_ok h
  replace h := HandlerStepAuto.step_get (Market.get_markPrice_ok_iff _) h
  rw [rm1] at h
  obtain ⟨_, u2, k2, h⟩ := ceil_rule (room1.mono (by omega)) h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨u3, k3, v3, h⟩ := postAdl_rule (k2.room (need := 8) (room1.mono (by omega))) h
  have a3 := k2.trans k3
  obtain ⟨u4, k4, v4, h⟩ := postAdl_rule (a3.room (need := 8) (room1.mono (by omega))) h
  have a4 := a3.trans k4
  obtain ⟨n3, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨n4, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨g2, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g1 g2
  obtain ⟨u5, k5, h⟩ := adl_rule g2.1.2 (a4.room (need := 8) (room1.mono (by omega))) h
  have a5 := a4.trans k5
  obtain ⟨u6, k6, h⟩ := adl_rule g2.2 (a5.room (need := 8) (room1.mono (by omega))) h
  have a6 := a5.trans k6
  have r6 := r1.stackOnly qf hiL hiS a6.1
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨_, u7, k7, h⟩ := closeCap_rule (a6.room (need := 8) (room1.mono (by omega))) h
  have a7 := a6.trans k7
  obtain ⟨_, u8, k8, h⟩ := closeCap_rule (a7.room (need := 8) (room1.mono (by omega))) h
  have a8 := a7.trans k8
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  have r8 := r1.stackOnly qf hiL hiS a8.1
  replace h := HandlerStepAuto.step_get (Market.get_tradeFeeBps_ok_iff _) h
  rw [r8.mkt, em] at h
  obtain ⟨u9, k9, vfee, h⟩ := marginReq_rule (a8.room (need := 16) (room1.mono (by omega))) h
  have a9 := a8.trans k9
  have r9 := r1.stackOnly qf hiL hiS a9.1
  have room9 : StackRoom u9 728 := a9.room (need := 728) (room1.mono (by omega))
  obtain ⟨u10, r10, sp10, oL10, oS10, okFee, h⟩ :=
    feeBoth_rule qf hiL hiS r9 (congrArg Market.markPrice em).symm h
  have room10 : StackRoom u10 728 := StackRoom.of_sp_eq room9 sp10
  obtain ⟨w, spw, h, c⟩ := mkt6_rule (qf.pfL.leg hiL) r10.ctxL h
  have roomW : StackRoom w 728 := StackRoom.of_sp_eq room10 spw
  bdn _ u11 hc1
  obtain ⟨c11, st11, ok11⟩ := creditLegRaw_exact qf.pfL hiL c (roomW.mono (by omega)) hc1
  obtain ⟨r11, oL11, oS11⟩ := r10.stepL qf hiL hiS c11
  have room11 : StackRoom u11 688 := StackStep.room_after (need := 688) roomW st11
  bdn _ u12 hc2
  obtain ⟨c12, st12, ok12⟩ := creditLegRaw_exact qf.pfS hiS r11.ctxS (room11.mono (by omega)) hc2
  obtain ⟨r12, oL12, oS12⟩ := r11.stepS qf hiL hiS c12
  have room12 : StackRoom u12 648 := StackStep.room_after (need := 648) room11 st12
  obtain ⟨u13, k13, h⟩ := requireIm_rule (room12.mono (by omega)) h
  obtain ⟨m14, st14⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _
    (k13.room (need := 320) (room12.mono (by omega))) h
  have r14 := (r12.stackOnly qf hiL hiS k13.1).stackOnly qf hiL hiS m14
  have fL := qf.pfL
  have fS := qf.pfS
  have stA : StackStep s1 u11 (8 + 8 + 8 + 8 + 8 + 8 + 8 + 16 + 40) := by
    have x := a9.2
    have y := st11
    unfold StackStep at x y ⊢
    rw [spw, sp10] at y
    omega
  refine ⟨r14, ((st1.trans stA).trans (st12.trans (k13.2.trans st14))).mono (by omega), ?_, ?_,
    ⟨⟨n1, n2, g1.1, g1.2, n3, n4, g2.1.2, g2.2, v3, v4⟩, okSp, vfee, okFee, ok11, ok12⟩⟩
  · exact oL1.trans ((OtherLegs.of_stack fL iL a9.1).trans (oL10.trans (oL11.trans (oL12.trans
      ((OtherLegs.of_stack fL iL k13.1).trans (OtherLegs.of_stack fL iL m14))))))
  · exact oS1.trans ((OtherLegs.of_stack fS iS a9.1).trans (oS10.trans (oS11.trans (oS12.trans
      ((OtherLegs.of_stack fS iS k13.1).trans (OtherLegs.of_stack fS iS m14))))))

end Percolator.Verify.AbstractExactCoreSpecTradeOpenTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpenTail."
