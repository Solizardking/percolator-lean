import Percolator.Verify.TypedMode4BothImCore

/-!
Per-mode `tradeCore` IM and `LegNonIncreasing` theorems (`mode = 0, 1, 2, 3`) for Issue #159:
- `tradeCore_mode0_im`: mode 0 enforces `PortImOk` on BOTH `fL` and `fS` at `s.slot`.
- `tradeCore_mode1_nonInc`: mode 1 enforces `LegNonIncreasing` on BOTH `fL` and `fS`.
- `tradeCore_mode23_im_nonInc`: mode 2/3 enforces `PortImOk` on transferee `fS` at `s.slot`
  AND `LegNonIncreasing` on transferor `fL`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImModes

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepTradeCoreEq Percolator.Verify.TypedOpenStepTradeMode0Helpers
open Percolator.Verify.TypedOpenStepTradeMode23Helpers Percolator.Verify.TypedMode4BothImCore

private theorem postAdl_fr {q oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _)
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)

private theorem deriveAdl_fr {oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : deriveAdlU64 oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [deriveAdlU64]
  all_goals first
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _)
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)

theorem tradeCore_mode0_im {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m fL fS args s = .ok () t) :
    PortImOk t fL s.slot ∧ PortImOk t fS s.slot ∧ StackStep s t 1056 := by
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, _, _⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  rw [ite_eq_left (beq_iff_eq.mpr hMode)] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure m s.slot⟩) h
  obtain ⟨slotL, s1, hAlL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨slotS, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  have hP1 := findOrAllocLegSlot_pres qf.pfL _ _ hAlL
  have hP2 := findOrAllocLegSlot_pres qf.pfS _ _ hAlS
  have hiL : slotL.toNat < 8 := hP1.1
  have hiS : slotS.toNat < 8 := hP2.1
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq (StackRoom.of_sp_eq hRm0 hP1.2.2.2.2.2.2.1) hP2.2.2.2.2.2.2.1
  svm_symexec h 4
  obtain ⟨_, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hFrL := settleAndRefreshLeg_frame qf.pfL hiL (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hFrL.stack.room_after hRm2
  have hFrS := settleAndRefreshLeg_frame qf.pfS hiS (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hFrS.stack.room_after hRm3
  obtain ⟨_, s5, hSpr, h⟩ := (bind_ok_iff ..).mp h
  have hStk5 := (applyExecSpread_equity qf (hRm4.mono (by omega)) hSpr).2.2.2.2.2.2
  have hRm5 : StackRoom s5 856 := hStk5.room_after hRm4
  svm_symexec h 13 using [postAdl_fr]
  svm_symexec h 10 using [postAdl_fr, deriveAdl_fr]
  have hRm5a : StackRoom s5₅ 816 := hstack.room_after (need := 816) (hRm5.mono (by omega))
  obtain ⟨_, s5₆, hCL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStkCL⟩ := legCloseCap_frame (hRm5a.mono (by decide)).1 hRm5a.2 hCL
  have hRm5₆ : StackRoom s5₆ 808 := hStkCL.room_after hRm5a
  obtain ⟨_, s5₇, hCS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStkCS⟩ := legCloseCap_frame (hRm5₆.mono (by decide)).1 hRm5₆.2 hCS
  have hRm5₇ : StackRoom s5₇ 800 := hStkCS.room_after hRm5₆
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, sBps, hRdBps, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hSbps⟩ := (loadU64_ok_iff ..).mp hRdBps
  subst sBps
  obtain ⟨fee, s6, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStk6⟩ := marginReq_frame (hRm5₇.mono (by decide)).1 hRm5₇.2 hFeeC
  have hRm6 : StackRoom s6 784 := hStk6.room_after hRm5₇
  obtain ⟨s7, h, hStk7⟩ : ∃ s7, (do
      Market.set_oiLong m (s5.readU64 (m + Market.oiLongOff) + s.readU64 (args + TradeArgs.qtyOff))
      Market.set_oiShort m (s5.readU64 (m + Market.oiShortOff) + s.readU64 (args + TradeArgs.qtyOff))
      Market.set_rawBasisLong m (s5.readU64 (m + Market.rawBasisLongOff) + rawAddL)
      Market.set_rawBasisShort m (s5.readU64 (m + Market.rawBasisShortOff) + rawAddS)
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL s.slot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS s.slot
      requirePortfolioIm fL (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
      requirePortfolioIm fS (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot) s7 = .ok () t ∧
      StackStep s6 s7 48 := by
    by_cases hPos : fee > 0
    · rw [ite_eq_left hPos] at h
      obtain ⟨s7, hK, _, _, _, _, _, _, hSt, _, _⟩ := mode0_fee_pos_block qf (hRm6.mono (by omega)) h
      exact ⟨s7, hK, hSt⟩
    · rw [ite_eq_right hPos] at h
      exact ⟨s6, h, StackStep.refl _ _⟩
  have hRm7 : StackRoom s7 736 := hStk7.room_after hRm6
  obtain ⟨_, u1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, h6, h⟩ := (bind_ok_iff ..).mp h
  have hSp8 : s8.stackSp = s7.stackSp := by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong,
      Market.set_rawBasisShort, Market.set_adlLong, Market.set_adlShort,
      storeU64, rawStoreU64, SvmStep.ok.injEq, true_and] at h1 h2 h3 h4 h5 h6
    subst u1 u2 u3 u4 u5 s8
    rfl
  have hRm8 : StackRoom s8 736 := StackRoom.of_sp_eq hRm7 hSp8
  obtain ⟨_, s9, hCrL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s10, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s11, hImL, hImS⟩ := (bind_ok_iff ..).mp h
  have hStk9 := creditLegRaw_stack qf.pfL hiL s8 s9 (hRm8.mono (by omega)) hCrL
  have hRm9 : StackRoom s9 696 := hStk9.room_after hRm8
  have hStk10 := creditLegRaw_stack qf.pfS hiS s9 s10 (hRm9.mono (by omega)) hCrS
  have hRm10 : StackRoom s10 656 := hStk10.room_after hRm9
  obtain ⟨_, hStk11, hImOkL⟩ := requireIm_portImOk qf.pfL (hRm10.mono (by omega)) hImL
  have hRm11 : StackRoom s11 336 := hStk11.room_after hRm10
  obtain ⟨hFr12, hStk12, hImOkS⟩ := requireIm_portImOk qf.pfS (hRm11.mono (by omega)) hImS
  exact ⟨portImOk_of_symFrame qf.pfL.vp hRm11.2 hFr12 hImOkL, hImOkS,
    (hStk0.trans ((StackStep.of_sp_eq 0 (hP2.2.2.2.2.2.2.1.trans hP1.2.2.2.2.2.2.1)).trans
      (hFrL.stack.trans (hFrS.stack.trans (hStk5.trans (hstack.trans (hStkCL.trans (hStkCS.trans
        (hStk6.trans (hStk7.trans ((StackStep.of_sp_eq 0 hSp8).trans (hStk9.trans (hStk10.trans
          (hStk11.trans hStk12)))))))))))))).mono (by omega)⟩

theorem tradeCore_mode1_nonInc {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore d m fL fS args s = .ok () t) :
    LegNonIncreasing s t fL ∧ LegNonIncreasing s t fS ∧ StackStep s t 1056 ∧ t.slot = s.slot := by
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨_, _, _, _, _, _, hLL0, hLS0, _, _⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  simp only [hMode, show ((1 : UInt8) == 0) = false from by decide,
    show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨slotL, s1, hFL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hResL⟩ := findLegLoop_spec fL _ 0 slotL s0 s1 hFL
  subst s1
  obtain ⟨slotS, s2, hFS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hResS⟩ := findLegLoop_spec fS _ 0 slotS s0 s2 hFS
  subst s2
  obtain ⟨hLtB, h⟩ := SvmPeel.bind_require_ok h
  have hLts : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLtB
    exact hLtB
  have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.1
  have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.2
  have hActL0 : (Leg.read s0 (legPtrAt fL slotL)).active ≠ 0 := hResL.active hLts.1
  have hActS0 : (Leg.read s0 (legPtrAt fS slotS)).active ≠ 0 := hResS.active hLts.2
  svm_symexec h 5
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hNiL3 := legNonIncreasing_of_settle qf.pfL hiL hActL0 (hRm0.mono (by omega)) hSetL
  have hPrL3 := settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL0 (hRm0.mono (by omega)) hSetL
  have hLS3 := (pfl_unchanged_of_memBelowSpOr qf hRm0.2 hPrL3.2.2.2.2.2.1).2.1
  have hRm3 : StackRoom s3 960 := hPrL3.2.2.2.2.2.2.1.room_after hRm0
  have hActS3 : (Leg.read s3 (legPtrAt fS slotS)).active ≠ 0 := hLS3 slotS hiS ▸ hActS0
  have hNiS4 := legNonIncreasing_of_settle qf.pfS hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hPrS4 := settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS
  have hLL4 := (pfl_unchanged_of_memBelowSpOr qf.swap hRm3.2 hPrS4.2.2.2.2.2.1).2.1
  have hRm4 : StackRoom s4 904 := hPrS4.2.2.2.2.2.2.1.room_after hRm3
  svm_symexec h 8 using [sideCap_frame]
  obtain ⟨_, _, _, _, _, _, hLL5, hLS5, _, _⟩ := pure_of_symFrame qf hRm4.2 hframe
  have hRm5 : StackRoom s4₂ 872 := hstack.room_after (need := 872) (hRm4.mono (by omega))
  obtain ⟨_, s6, hBil, h⟩ := (bind_ok_iff ..).mp h
  have hActL5 : (Leg.read s4₂ (legPtrAt fL slotL)).active ≠ 0 :=
    hLL5 slotL hiL ▸ hLL4 slotL hiL ▸ hPrL3.2.2.2.1 ▸ hActL0
  have hActS5 : (Leg.read s4₂ (legPtrAt fS slotS)).active ≠ 0 :=
    hLS5 slotS hiS ▸ hPrS4.2.2.2.1 ▸ hActS3
  obtain ⟨hNiL6, hNiS6, hStk6, hSl6⟩ := bilat_nonInc qf hiL hiS hActL5 hActS5 (hRm5.mono (by omega)) hBil
  have hRm6 : StackRoom s6 760 := hStk6.room_after hRm5
  obtain ⟨_, s7, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLS7, hLL7⟩ := applyExecSpread_clean qf.swap (hRm6.mono (by omega)) hSpr
  have hStk7 := (applyExecSpread_equity qf.swap (hRm6.mono (by omega)) hSpr).2.2.2.2.2.2
  have hSl7 : s7.slot = s6.slot := applyExecSpread_slotEq (hRm6.mono (by omega)) hSpr
  have hRm7 : StackRoom s7 712 := hStk7.room_after hRm6
  svm_symexec h 1
  obtain ⟨s8, hFr, hLL8, hLS8, hStk8, hSl8⟩ : ∃ s8, (freeLegIfEmpty fL slotL >>= fun _ =>
      freeLegIfEmpty fS slotS) s8 = .ok () t ∧
      LegsEq s7 s8 fL ∧ LegsEq s7 s8 fS ∧ StackStep s7 s8 320 ∧ s8.slot = s7.slot := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, s8, hIm, hF⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hFr, hSt, _⟩ := requireIm_portImOk qf.pfS (hRm7.mono (by omega)) hIm
        obtain ⟨_, _, _, _, _, _, hLL, hLS, _, _⟩ := pure_of_symFrame qf hRm7.2 hFr
        exact ⟨s8, hF, hLL, hLS, hSt, hFr.slotEq⟩
      · obtain ⟨_, s8, hIm, hF⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hFr, hSt, _⟩ := requireIm_portImOk qf.pfL (hRm7.mono (by omega)) hIm
        obtain ⟨_, _, _, _, _, _, hLL, hLS, _, _⟩ := pure_of_symFrame qf hRm7.2 hFr
        exact ⟨s8, hF, hLL, hLS, hSt, hFr.slotEq⟩
    · exact ⟨s7, h, fun _ _ => rfl, fun _ _ => rfl, StackStep.refl _ _, rfl⟩
  obtain ⟨_, s9, hFrL, hFrS⟩ := (bind_ok_iff ..).mp hFr
  have hRm8 : StackRoom s8 392 := hStk8.room_after hRm7
  have hNiL9 := legNonIncreasing_of_free qf.pfL hiL hFrL
  have hPrL9 := freeLegIfEmpty_pres qf.pfL hiL hFrL
  have hLS9 := (pfl_unchanged_of_memBelowSpOr qf hRm8.2 (hPrL9.2.2.2.2.2.1.weaken (Nat.le_refl _)
    fun _ hx => Or.inr (Or.inr hx))).2.1
  have hNiS10 := legNonIncreasing_of_free qf.pfS hiS hFrS
  have hPrS10 := freeLegIfEmpty_pres qf.pfS hiS hFrS
  have hLL10 := (pfl_unchanged_of_memBelowSpOr qf.swap (hPrL9.2.2.2.2.2.2.1 ▸ hRm8.2)
    (hPrS10.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ hx => Or.inr (Or.inr hx))).2.1
  exact ⟨((((((LegNonIncreasing.of_legs_eq hLL0).trans hNiL3).trans
      (LegNonIncreasing.of_legs_eq hLL4)).trans (LegNonIncreasing.of_legs_eq hLL5)).trans
      hNiL6).trans ((LegNonIncreasing.of_legs_eq hLL7).trans (LegNonIncreasing.of_legs_eq hLL8))).trans
      (hNiL9.trans (LegNonIncreasing.of_legs_eq hLL10)),
    ((((((LegNonIncreasing.of_legs_eq hLS0).trans (LegNonIncreasing.of_legs_eq hLS3)).trans
      hNiS4).trans (LegNonIncreasing.of_legs_eq hLS5)).trans
      hNiS6).trans ((LegNonIncreasing.of_legs_eq hLS7).trans (LegNonIncreasing.of_legs_eq hLS8))).trans
      ((LegNonIncreasing.of_legs_eq hLS9).trans hNiS10),
    (hStk0.trans (hPrL3.2.2.2.2.2.2.1.trans (hPrS4.2.2.2.2.2.2.1.trans (hstack.trans (hStk6.trans
      (hStk7.trans (hStk8.trans ((StackStep.of_sp_eq 0 hPrL9.2.2.2.2.2.2.1).trans
        (StackStep.of_sp_eq 0 hPrS10.2.2.2.2.2.2.1))))))))).mono (by omega),
    hPrS10.2.2.2.2.2.2.2.trans (hPrL9.2.2.2.2.2.2.2.trans (hSl8.trans (hSl7.trans (hSl6.trans
      (hframe.slotEq.trans (hPrS4.2.2.2.2.2.2.2.trans (hPrL3.2.2.2.2.2.2.2.trans hSl0)))))))⟩

/-- Exact residual quantity `rem2` reaching mode 0 in `tradeNettedCore`. -/
def nettedRem2 (qty closeB closeS remS remB : UInt64) : UInt64 :=
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  let cHo := if remS > 0 then (if rem1 < remS then rem1 else remS)
             else if remB > 0 then (if rem1 < remB then rem1 else remB) else 0
  rem1 - cHo

/-- Exact bilateral-close phase (Step 1) of `tradeNettedCore`, binding `s3` deterministically. -/
def nettedBilateralClose (d m pBuyer pSeller args : Ptr) (cBoth : UInt64) (pre : SvmState) :
    SolanaM Unit := do
  let subArgs ← stackAlloc TradeArgs.size
  TradeArgs.set_mktKey subArgs (pre.readU64 (args + TradeArgs.mktKeyOff))
  TradeArgs.set_execPrice subArgs (pre.readU64 (args + TradeArgs.execPriceOff))
  TradeArgs.set_freshCtx subArgs (pre.readU64 (args + TradeArgs.freshCtxOff))
  if cBoth > 0 then
    TradeArgs.set_mode subArgs 1
    TradeArgs.set_allowWideClose subArgs (pre.readU8 (args + TradeArgs.allowWideCloseOff))
    TradeArgs.set_qty subArgs cBoth
    tradeCore d m pSeller pBuyer subArgs

theorem nettedBilateralClose_pos {d m pBuyer pSeller args subArgs : Ptr} {cBoth : UInt64}
    {pre s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s3 : SvmState} (hcPos : cBoth > 0)
    (hAlloc : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃)
    (hs₄ : s₄ = s₃.writeU64 (subArgs + TradeArgs.mktKeyOff) (pre.readU64 (args + TradeArgs.mktKeyOff)))
    (hs₅ : s₅ = s₄.writeU64 (subArgs + TradeArgs.execPriceOff) (pre.readU64 (args + TradeArgs.execPriceOff)))
    (hs₆ : s₆ = s₅.writeU64 (subArgs + TradeArgs.freshCtxOff) (pre.readU64 (args + TradeArgs.freshCtxOff)))
    (hs₇ : s₇ = s₆.writeU8 (subArgs + TradeArgs.modeOff) 1)
    (hs₈ : s₈ = s₇.writeU8 (subArgs + TradeArgs.allowWideCloseOff) (pre.readU8 (args + TradeArgs.allowWideCloseOff)))
    (hs₉ : s₉ = s₈.writeU64 (subArgs + TradeArgs.qtyOff) cBoth)
    (hPos : tradeCore d m pSeller pBuyer subArgs s₉ = .ok () s3) :
    nettedBilateralClose d m pBuyer pSeller args cBoth pre s₂ = .ok () s3 := by
  subst hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
  refine (bind_ok_iff ..).mpr ⟨subArgs, s₃, hAlloc, (bind_ok_iff ..).mpr ⟨(), _, rfl,
    (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl, ?_⟩⟩⟩⟩
  rw [ite_eq_left hcPos]
  exact (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl,
    (bind_ok_iff ..).mpr ⟨(), _, rfl, hPos⟩⟩⟩

theorem nettedBilateralClose_zero {d m pBuyer pSeller args subArgs : Ptr} {cBoth : UInt64}
    {pre s₂ s₃ s₄ s₅ s₆ : SvmState} (hcZ : ¬ (cBoth > 0))
    (hAlloc : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃)
    (hs₄ : s₄ = s₃.writeU64 (subArgs + TradeArgs.mktKeyOff) (pre.readU64 (args + TradeArgs.mktKeyOff)))
    (hs₅ : s₅ = s₄.writeU64 (subArgs + TradeArgs.execPriceOff) (pre.readU64 (args + TradeArgs.execPriceOff)))
    (hs₆ : s₆ = s₅.writeU64 (subArgs + TradeArgs.freshCtxOff) (pre.readU64 (args + TradeArgs.freshCtxOff))) :
    nettedBilateralClose d m pBuyer pSeller args cBoth pre s₂ = .ok () s₆ := by
  subst hs₄ hs₅ hs₆
  refine (bind_ok_iff ..).mpr ⟨subArgs, s₃, hAlloc, (bind_ok_iff ..).mpr ⟨(), _, rfl,
    (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl, ?_⟩⟩⟩⟩
  rw [ite_eq_right hcZ]
  rfl

end Percolator.Verify.TypedMode4BothImModes

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImModes."
