import Percolator.Verify.TypedMode4BothImModes

/-!
Mode 2/3 hand-off `tradeCore` IM + `LegNonIncreasing` theorem and unified `tradeCore_im_and_nonInc`
(Issue #159).
- Mode 2/3 (`hand-off`): `PortImOk t fS s.slot` (transferee) AND `LegNonIncreasing s t fL` (transferor).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImMode23

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepTradeCoreEq Percolator.Verify.TypedOpenStepTradeMode0Helpers
open Percolator.Verify.TypedOpenStepTradeMode23Helpers
open Percolator.Verify.TypedMode4BothImCore Percolator.Verify.TypedMode4BothImModes

private theorem fee_block_legs_slot {d m fL fS qty px markP oiSide fee : UInt64} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 48)
    (h : (do
      let cBuy ← PortfolioHeader.get_capital fS
      SolanaM.require (cBuy >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital fS (cBuy - fee)
      creditTradeFee d m fee
      updatePremiumEwma m qty px markP oiSide) s = .ok () t) :
    LegsEq s t fL ∧ LegsEq s t fS ∧ StackStep s t 48 ∧ t.slot = s.slot := by
  have hBind : (do
      let cBuy ← PortfolioHeader.get_capital fS
      SolanaM.require (cBuy >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital fS (cBuy - fee)
      creditTradeFee d m fee
      updatePremiumEwma m qty px markP oiSide
      (pure () : SolanaM Unit)) s = .ok () t := by
    obtain ⟨c, a1, hc, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, a2, hr, h1⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨_, a3, hs, h1⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨_, a4, hcf, hu⟩ := (bind_ok_iff ..).mp h1
    exact (bind_ok_iff ..).mpr ⟨c, a1, hc, (bind_ok_iff ..).mpr ⟨(), a2, hr, (bind_ok_iff ..).mpr ⟨(), a3, hs,
      (bind_ok_iff ..).mpr ⟨(), a4, hcf, (bind_ok_iff ..).mpr ⟨(), t, hu, rfl⟩⟩⟩⟩⟩
  obtain ⟨s1, hP, _, _, _, _, _, _, hSt, hLL, hLS⟩ :=
    mode23_fee_pos_block (k := fun _ => (pure () : SolanaM Unit)) qf hSp hBind
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
  have hSl : t.slot = s.slot := by
    unfold creditTradeFee updatePremiumEwma at h
    svm_symexec +split h
    all_goals first | exact congrArg SvmState.slot hpost | exact hframe.slotEq
  exact ⟨hLL, hLS, hSt, hSl⟩

theorem tradeCore_mode23_im_nonInc {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m fL fS args s = .ok () t) :
    PortImOk t fS s.slot ∧ LegNonIncreasing s t fL ∧ StackStep s t 1056 ∧ t.slot = s.slot := by
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨_, _, _, _, _, _, hLL0, _, _, _⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  have hM23 : ((s.readU8 (args + TradeArgs.modeOff) == 0) = false) ∧
      ((s.readU8 (args + TradeArgs.modeOff) == 1) = false) ∧
      (((s.readU8 (args + TradeArgs.modeOff) == 2) || (s.readU8 (args + TradeArgs.modeOff) == 3)) = true) := by
    rcases hMode with hm | hm
    all_goals
      rw [hm]
      decide
  simp only [hM23.1, hM23.2.1, hM23.2.2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := oracle_ite_ok h
  svm_symexec h 3
  obtain ⟨slotSell, s1, hFL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hResL⟩ := findLegLoop_spec fL _ 0 slotSell s0 s1 hFL
  subst s1
  obtain ⟨hLtB, h⟩ := SvmPeel.bind_require_ok h
  have hLtL : slotSell < MAX_LEGS := of_decide_eq_true hLtB
  have hiL : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLtL
  have hActL0 : (Leg.read s0 (legPtrAt fL slotSell)).active ≠ 0 := hResL.active hLtL
  svm_symexec h 3
  obtain ⟨slotBuy, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  have hP2 := findOrAllocLegSlot_pres qf.pfS _ _ hAlS
  have hiS : slotBuy.toNat < 8 := hP2.1
  have hActS2 : (Leg.read s2 (legPtrAt fS slotBuy)).active ≠ 0 := hP2.2.1
  have hLL2 := (pfl_unchanged_of_memBelowSpOr qf.swap hRm0.2 (hP2.2.2.2.2.2.1.weaken (Nat.le_refl _)
    fun _ hx => Or.inr (Or.inr hx))).2.1
  have hActL2 : (Leg.read s2 (legPtrAt fL slotSell)).active ≠ 0 := hLL2 slotSell hiL ▸ hActL0
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 hP2.2.2.2.2.2.2.1
  svm_symexec h 2
  obtain ⟨_, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hNiL3 := legNonIncreasing_of_settle qf.pfL hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hPrL3 := settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL
  have hLS3 := (pfl_unchanged_of_memBelowSpOr qf hRm2.2 hPrL3.2.2.2.2.2.1).2.1
  have hRm3 : StackRoom s3 960 := hPrL3.2.2.2.2.2.2.1.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotBuy)).active ≠ 0 := hLS3 slotBuy hiS ▸ hActS2
  have hPrS4 := settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS
  have hLL4 := (pfl_unchanged_of_memBelowSpOr qf.swap hRm3.2 hPrS4.2.2.2.2.2.1).2.1
  have hRm4 : StackRoom s4 904 := hPrS4.2.2.2.2.2.2.1.room_after hRm3
  obtain ⟨rSell, s4a, hRS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hS4a⟩ := (pure_ok_iff ..).mp hRS
  subst s4a
  obtain ⟨rawXfer, s4₁, hSC, h⟩ := (bind_ok_iff ..).mp h
  have hRawLe : rawXfer ≤ (Leg.read s4 (legPtrAt fL slotSell)).rawBasis :=
    sideCap_le (hRm4.mono (by decide)).1 hRm4.2 hSC
  obtain ⟨hFr4₁, hStk4₁⟩ := sideCap_frame (hRm4.mono (by decide)).1 hRm4.2 hSC
  obtain ⟨_, _, _, _, _, _, hLL4₁, hLS4₁, _, _⟩ := pure_of_symFrame qf hRm4.2 hFr4₁
  have hRm4₁ : StackRoom s4₁ 888 := hStk4₁.room_after hRm4
  obtain ⟨s5, h, hLL5, hLS5, hStk5, hSl5⟩ : ∃ s5,
      (debitLegRaw m fL slotSell rawXfer s.slot >>= fun _ => do
        if s.readU8 (args + TradeArgs.modeOff) == 2 then
          applyExecSpread m fS fL (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
        else
          applyExecSpread m fL fS (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
        let markP ← Market.get_markPrice m
        let fee ← computeMarginReq (s.readU64 (args + TradeArgs.qtyOff)) markP (← Market.get_tradeFeeBps m)
        if fee > 0 then
          let cBuy ← PortfolioHeader.get_capital fS
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital fS (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
            markP (s0.readU64 (m + if (s.readU8 (args + TradeArgs.modeOff) == 2) = true
              then Market.oiLongOff else Market.oiShortOff))
        creditLegRaw m fS slotBuy
          (if (s.readU8 (args + TradeArgs.modeOff) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer s.slot
        requirePortfolioIm fS (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
        if s.readU64 (args + TradeArgs.execPriceOff) != 0 && s.readU64 (args + TradeArgs.execPriceOff) != markP then
          let sellerPaid := (s.readU8 (args + TradeArgs.modeOff) == 2 &&
              s.readU64 (args + TradeArgs.execPriceOff) < markP) ||
            (s.readU8 (args + TradeArgs.modeOff) == 3 && s.readU64 (args + TradeArgs.execPriceOff) > markP)
          if sellerPaid then
            requirePortfolioIm fL (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
        freeLegIfEmpty fL slotSell) s5 = .ok () t ∧
      LegsEq s4₁ s5 fL ∧ LegsEq s4₁ s5 fS ∧ StackStep s4₁ s5 8 ∧ s5.slot = s4₁.slot := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, s5, hCap, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨hFr, hSt⟩ := legCloseCap_frame (hRm4₁.mono (by decide)).1 hRm4₁.2 hCap
      obtain ⟨_, _, _, _, _, _, hLL, hLS, _, _⟩ := pure_of_symFrame qf hRm4₁.2 hFr
      exact ⟨s5, h, hLL, hLS, hSt, hFr.slotEq⟩
    · exact ⟨s4₁, h, fun _ _ => rfl, fun _ _ => rfl, StackStep.refl _ _, rfl⟩
  have hRm5 : StackRoom s5 880 := hStk5.room_after hRm4₁
  obtain ⟨_, s6, hDeb, h⟩ := (bind_ok_iff ..).mp h
  have hActL5 : (Leg.read s5 (legPtrAt fL slotSell)).active ≠ 0 :=
    hLL5 slotSell hiL ▸ hLL4₁ slotSell hiL ▸ hLL4 slotSell hiL ▸ hPrL3.2.2.2.1 ▸ hActL2
  have hLeL5 : rawXfer ≤ (Leg.read s5 (legPtrAt fL slotSell)).rawBasis :=
    hLL5 slotSell hiL ▸ hLL4₁ slotSell hiL ▸ hRawLe
  have hNiL6 := legNonIncreasing_of_debit qf.pfL hiL hActL5 hLeL5 (hRm5.mono (by omega)) hDeb
  have hPrL6 := debitLegRaw_pres qf.pfL hiL rawXfer s.slot hActL5 (hRm5.mono (by omega)) hDeb
  have hLS6 := (pfl_unchanged_of_memBelowSpOr qf hRm5.2 (hPrL6.2.2.2.2.2.1.weaken (Nat.le_refl _)
    fun _ hx => Or.inr hx)).2.1
  have hRm6 : StackRoom s6 840 := hPrL6.2.2.2.2.2.2.1.room_after hRm5
  obtain ⟨s7, h, hLL7, hLS7, hStk7, hSl7⟩ : ∃ s7, (do
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq (s.readU64 (args + TradeArgs.qtyOff)) markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital fS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
          markP (s0.readU64 (m + if (s.readU8 (args + TradeArgs.modeOff) == 2) = true
            then Market.oiLongOff else Market.oiShortOff))
      creditLegRaw m fS slotBuy
        (if (s.readU8 (args + TradeArgs.modeOff) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer s.slot
      requirePortfolioIm fS (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
      if s.readU64 (args + TradeArgs.execPriceOff) != 0 && s.readU64 (args + TradeArgs.execPriceOff) != markP then
        let sellerPaid := (s.readU8 (args + TradeArgs.modeOff) == 2 &&
            s.readU64 (args + TradeArgs.execPriceOff) < markP) ||
          (s.readU8 (args + TradeArgs.modeOff) == 3 && s.readU64 (args + TradeArgs.execPriceOff) > markP)
        if sellerPaid then
          requirePortfolioIm fL (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
      freeLegIfEmpty fL slotSell) s7 = .ok () t ∧
      LegsEq s6 s7 fL ∧ LegsEq s6 s7 fS ∧ StackStep s6 s7 48 ∧ s7.slot = s6.slot := by
    by_cases hm2 : (s.readU8 (args + TradeArgs.modeOff) == 2) = true
    · rw [ite_eq_left hm2] at h
      obtain ⟨_, s7, hSpr, hK⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hLS, hLL⟩ := applyExecSpread_clean qf.swap (hRm6.mono (by omega)) hSpr
      exact ⟨s7, hK, hLL, hLS, (applyExecSpread_equity qf.swap (hRm6.mono (by omega)) hSpr).2.2.2.2.2.2,
        applyExecSpread_slotEq (hRm6.mono (by omega)) hSpr⟩
    · rw [ite_eq_right hm2] at h
      obtain ⟨_, s7, hSpr, hK⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hLL, hLS⟩ := applyExecSpread_clean qf (hRm6.mono (by omega)) hSpr
      exact ⟨s7, hK, hLL, hLS, (applyExecSpread_equity qf (hRm6.mono (by omega)) hSpr).2.2.2.2.2.2,
        applyExecSpread_slotEq (hRm6.mono (by omega)) hSpr⟩
  have hRm7 : StackRoom s7 792 := hStk7.room_after hRm6
  svm_symexec h 2
  obtain ⟨fee, s8, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFr8, hStk8⟩ := marginReq_frame (hRm7.mono (by decide)).1 hRm7.2 hFeeC
  obtain ⟨_, _, _, _, _, _, hLL8, hLS8, _, _⟩ := pure_of_symFrame qf hRm7.2 hFr8
  have hRm8 : StackRoom s8 776 := hStk8.room_after hRm7
  obtain ⟨s9, h, hLL9, hLS9, hStk9, hSl9⟩ : ∃ s9, (do
      creditLegRaw m fS slotBuy
        (if (s.readU8 (args + TradeArgs.modeOff) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer s.slot
      requirePortfolioIm fS (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
      if s.readU64 (args + TradeArgs.execPriceOff) != 0 &&
          s.readU64 (args + TradeArgs.execPriceOff) != s7.readU64 (m + Market.markPriceOff) then
        let sellerPaid := (s.readU8 (args + TradeArgs.modeOff) == 2 &&
            s.readU64 (args + TradeArgs.execPriceOff) < s7.readU64 (m + Market.markPriceOff)) ||
          (s.readU8 (args + TradeArgs.modeOff) == 3 &&
            s.readU64 (args + TradeArgs.execPriceOff) > s7.readU64 (m + Market.markPriceOff))
        if sellerPaid then
          requirePortfolioIm fL (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot
      freeLegIfEmpty fL slotSell) s9 = .ok () t ∧
      LegsEq s8 s9 fL ∧ LegsEq s8 s9 fS ∧ StackStep s8 s9 48 ∧ s9.slot = s8.slot := by
    by_cases hPos : fee > 0
    · rw [ite_eq_left hPos] at h
      obtain ⟨c, a1, hc, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, a2, hr, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, a3, hs, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, a4, hcf, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, s9, hu, hK⟩ := (bind_ok_iff ..).mp h
      have hFee : (do
          let cBuy ← PortfolioHeader.get_capital fS
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital fS (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
            (s7.readU64 (m + Market.markPriceOff))
            (s0.readU64 (m + if (s.readU8 (args + TradeArgs.modeOff) == 2) = true
              then Market.oiLongOff else Market.oiShortOff))) s8 = .ok () s9 :=
        (bind_ok_iff ..).mpr ⟨c, a1, hc, (bind_ok_iff ..).mpr ⟨(), a2, hr, (bind_ok_iff ..).mpr ⟨(), a3, hs,
          (bind_ok_iff ..).mpr ⟨(), a4, hcf, hu⟩⟩⟩⟩
      obtain ⟨hLL, hLS, hSt, hSl⟩ := fee_block_legs_slot qf (hRm8.mono (by omega)) hFee
      exact ⟨s9, hK, hLL, hLS, hSt, hSl⟩
    · rw [ite_eq_right hPos] at h
      exact ⟨s8, h, fun _ _ => rfl, fun _ _ => rfl, StackStep.refl _ _, rfl⟩
  have hRm9 : StackRoom s9 728 := hStk9.room_after hRm8
  obtain ⟨_, s10, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s11, hImS, h⟩ := (bind_ok_iff ..).mp h
  have hActS9 : (Leg.read s9 (legPtrAt fS slotBuy)).active ≠ 0 :=
    hLS9 slotBuy hiS ▸ hLS8 slotBuy hiS ▸ hLS7 slotBuy hiS ▸ hLS6 slotBuy hiS ▸
      hLS5 slotBuy hiS ▸ hLS4₁ slotBuy hiS ▸ hPrS4.2.2.2.1 ▸ hActS3
  have hPrS10 := creditLegRaw_pres qf.pfS hiS _ rawXfer s.slot hActS9 (hRm9.mono (by omega)) hCrS
  have hLL10 := (pfl_unchanged_of_memBelowSpOr qf.swap hRm9.2 (hPrS10.2.2.2.2.2.1.weaken (Nat.le_refl _)
    fun _ hx => Or.inr hx)).2.1
  have hRm10 : StackRoom s10 688 := hPrS10.2.2.2.2.2.2.1.room_after hRm9
  obtain ⟨hFr11, hStk11, hImOkS⟩ := requireIm_portImOk qf.pfS (hRm10.mono (by omega)) hImS
  obtain ⟨_, _, _, _, _, _, hLL11, _, _, _⟩ := pure_of_symFrame qf hRm10.2 hFr11
  have hRm11 : StackRoom s11 368 := hStk11.room_after hRm10
  obtain ⟨s12, hFrL, hImOkS12, hLL12, hStk12, hSl12⟩ : ∃ s12, freeLegIfEmpty fL slotSell s12 = .ok () t ∧
      PortImOk s12 fS s.slot ∧ LegsEq s11 s12 fL ∧ StackStep s11 s12 320 ∧ s12.slot = s11.slot := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, s12, hImL, hF⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hFr, hSt, _⟩ := requireIm_portImOk qf.pfL (hRm11.mono (by omega)) hImL
        obtain ⟨_, _, _, _, _, _, hLL, _, _, _⟩ := pure_of_symFrame qf hRm11.2 hFr
        exact ⟨s12, hF, portImOk_of_symFrame qf.pfS.vp hRm11.2 hFr hImOkS, hLL, hSt, hFr.slotEq⟩
      · exact ⟨s11, h, hImOkS, fun _ _ => rfl, StackStep.refl _ _, rfl⟩
    · exact ⟨s11, h, hImOkS, fun _ _ => rfl, StackStep.refl _ _, rfl⟩
  have hHi12 : s12.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStk12.2 hRm11.2
  have hImFinal := portImOk_of_freeLegIfEmpty_other qf hiL hHi12 hFrL hImOkS12
  have hNiFinal := legNonIncreasing_of_free qf.pfL hiL hFrL
  have hPrFr := freeLegIfEmpty_pres qf.pfL hiL hFrL
  exact ⟨hImFinal,
    ((((((((((LegNonIncreasing.of_legs_eq hLL0).trans (LegNonIncreasing.of_legs_eq hLL2)).trans
      hNiL3).trans (LegNonIncreasing.of_legs_eq hLL4)).trans (LegNonIncreasing.of_legs_eq hLL4₁)).trans
      (LegNonIncreasing.of_legs_eq hLL5)).trans hNiL6).trans (LegNonIncreasing.of_legs_eq hLL7)).trans
      ((LegNonIncreasing.of_legs_eq hLL8).trans (LegNonIncreasing.of_legs_eq hLL9))).trans
      (((LegNonIncreasing.of_legs_eq hLL10).trans (LegNonIncreasing.of_legs_eq hLL11)).trans
        (LegNonIncreasing.of_legs_eq hLL12))).trans hNiFinal,
    (hStk0.trans ((StackStep.of_sp_eq 0 hP2.2.2.2.2.2.2.1).trans (hPrL3.2.2.2.2.2.2.1.trans
      (hPrS4.2.2.2.2.2.2.1.trans (hStk4₁.trans (hStk5.trans (hPrL6.2.2.2.2.2.2.1.trans
        (hStk7.trans (hStk8.trans (hStk9.trans (hPrS10.2.2.2.2.2.2.1.trans
          (hStk11.trans (hStk12.trans (StackStep.of_sp_eq 0 hPrFr.2.2.2.2.2.2.1)))))))))))))).mono (by omega),
    hPrFr.2.2.2.2.2.2.2.trans (hSl12.trans (hFr11.slotEq.trans (hPrS10.2.2.2.2.2.2.2.trans (hSl9.trans
      (hFr8.slotEq.trans (hSl7.trans (hPrL6.2.2.2.2.2.2.2.trans (hSl5.trans (hFr4₁.slotEq.trans
        (hPrS4.2.2.2.2.2.2.2.trans (hPrL3.2.2.2.2.2.2.2.trans (hP2.2.2.2.2.2.2.2.trans hSl0))))))))))))⟩

end Percolator.Verify.TypedMode4BothImMode23

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImMode23."
