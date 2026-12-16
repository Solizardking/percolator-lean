import Percolator.Verify.TypedOpenStepTradeMode23Helpers

namespace Percolator.Verify.TypedOpenStepTradeMode23
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01
open Percolator.Verify.TypedOpenStepTradeMode23Helpers

theorem tradeCore_mode23_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 2 ∨ (TradeArgs.read s args).mode = 3)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  unfold tradeCore at h
  svm_symexec h 8
  have hQtyPos : 0 < (TradeArgs.read s args).qty.toNat := UInt64.lt_iff_toNat_lt.mp hreq
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨hEqL0, hEqS0, hLgL0, hLgS0, hM0, hW0, hLL0, hLS0, _, hHdr0S⟩ :=
    pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  have hM23 : ((s.readU8 (args + TradeArgs.modeOff) == 0) = false) ∧
      ((s.readU8 (args + TradeArgs.modeOff) == 1) = false) ∧
      (((s.readU8 (args + TradeArgs.modeOff) == 2) || (s.readU8 (args + TradeArgs.modeOff) == 3)) = true) := by
    rcases hMode with hm | hm
    all_goals
      have hm' : s.readU8 (args + TradeArgs.modeOff) = _ := hm
      rw [hm']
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
  have hMidEq : s0.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId hM0
  have hMidL0 : (Leg.read s0 (legPtrAt fL slotSell)).marketId = (Market.read s m).marketId := by
    have hM := hResL.elim (fun x => x.2.2.1.2) fun b => absurd (b.1 ▸ hLtL) (by decide)
    exact hM.trans hMidEq
  svm_symexec h 3
  obtain ⟨slotBuy, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, hActS2, hP2S, hEqL2, hLgL2, hM2, hW2s, hSp2, hCL2fn, hMidS2, hOthS2, hBrS2⟩ :=
    alloc_quad_equity qf.swap hRm0.2 hAlS
  have hLL02 : LegsEq s0 s2 fL := by
    have hMemS : MemStackOr s0 s2 (inSpan fS PflOff.size) :=
      (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.2.2.2.1.to_memStackOr hRm0.2
    exact (equity_eq_of_memStackOr qf.pfL.vp hiL hMemS
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)).2.1
  have hActL2 : (Leg.read s2 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL02 slotSell hiL]
    exact hActL0
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 hSp2
  svm_symexec h 2
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRL3, hRLg3, hEqS3, hLgS3, hLS3, hM3, hW3, hStk3, hOthL3, hMidL3, hSideL3, _, hEkL3⟩ :=
    settle_quad_equity qf hiL (hRm2.mono (by omega)) hActL2 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL).2.2.2.1 ▸ hActL2
  have hC3 := settle_quad_clean qf hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotBuy)).active ≠ 0 := by
    rw [hLS3 slotBuy hiS]
    exact hActS2
  obtain ⟨hRS4, hRLgS4, hEqL4, hLgL4, hLL4, hM4, hW4s, hStk4, hOthS4, hMidS4, hSideS4, _, hEkS4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL4 slotSell hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  obtain ⟨s7, hSprL, hSprS, hSprLL, hSprSL, hEqL8, hEqSF, hLgL8, hLgSF, hM8, hW8, hStk8,
      hCL8, hCS8, hPostL, hOthL8, hCrS8⟩ :=
    mode23_post_settle qf hiL hiS hActL4 hActS4 hRm4 h
  have hM02 : Market.read s2 m = Market.read s m := hM2.trans hM0
  have hM30 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) := hM02 ▸ hM3
  have hM40 : MktPriceBpsKEq (Market.read s4 m) (Market.read s m) := hM4.trans hM30
  have hWall : MemStackOr s t (QuadWall d m fL fS) :=
    (((hW0.trans_same (quadWall_swap hW2s)).trans_same hW3).trans_same (quadWall_swap hW4s)).trans_same hW8
  have hStk : StackStep s t 1056 :=
    (hStk0.trans ((StackStep.of_sp_eq 0 hSp2).trans (hStk3.trans (hStk4.trans hStk8)))).mono (by omega)
  refine ⟨fun hCL => ?_, fun hCS => ?_, hM8.trans hM40, hWall, hStk⟩
  · have hSubL := mkTradeSubStep_close_base (m := m) (p := fL) (slot := slotSell)
      (s := s) (sSettleIn := s2) (sSettleOut := s3) (sSprIn := s4) (sSprOut := s7) (t := t)
      hiL hQtyPos (hM02 ▸ MktPriceBpsKEq.refl _) hM40 ((hLL02 slotSell hiL).trans (hLL0 slotSell hiL)).symm
      hActL2 (by rw [hLL02 slotSell hiL, hMidL0]) (by rw [hEqL2, hEqL0])
      (by rw [hLgL2 slotSell hiL, hLgL0 slotSell hiL]) hEqL4 (hLgL4 slotSell hiL)
      hRL3 hRLg3 hSprL hSprLL hEqL8 hLgL8
      (hPostL.elim Or.inl fun ⟨_, hEkT, hSdT⟩ => hSdT.elim (fun hSdEq =>
        if hNf : (Leg.read s2 (legPtrAt fL slotSell)).side = SIDE_FLAT then
          Or.inr (Or.inl (by rw [hSdEq, hLL4 slotSell hiL, hSideL3, hNf]))
        else Or.inr (Or.inr (Or.inr (by
          have hRnz := fun hr => hNf ((hCL2fn (hCL.of_legs_eq hLL0)).2 slotSell hiL hActL2 hr)
          rw [hEkT, hLL4 slotSell hiL, hSdEq, hLL4 slotSell hiL, hSideL3, hEkL3 hNf hRnz, hM02]))))
        (Or.inr ∘ Or.inl))
      (fun hAnz => hPostL.elim (fun hA0 => absurd hA0 hAnz) fun ⟨hMidT, _, _⟩ => by
        rw [hMidT, hLL4 slotSell hiL, hMidL3, hLL02 slotSell hiL, hMidL0])
      (fun j hj hne => by rw [hOthL8 _ hj hne, hLL4 _ hj, hOthL3 _ hj hne, hLL02 _ hj, hLL0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubL, hCL8 (hC4.2 (hC3.1 (hCL2fn (hCL.of_legs_eq hLL0))))⟩
  · obtain ⟨hEqS2, hCS2⟩ := hP2S (hCS.of_legs_eq hLS0)
    have hSubS := mkTradeSubStep_allocCredit (m := m) (p := fS) (slot := slotBuy)
      (side := if (TradeArgs.read s args).mode == 2 then SIDE_LONG else SIDE_SHORT)
      (s := s) (sAllocIn := s0) (sSettleIn := s3) (sSettleOut := s4) (sSprIn := s4) (sSprOut := s7) (t := t)
      hiS hQtyPos hMidEq.symm hM30 hM40 hM40 (hLS0 slotBuy hiS).symm
      (congrArg (fun x => x.hdr.capital) hHdr0S)
      (hBrS2.imp (fun ⟨a, b, c, _⟩ => ⟨a, by rw [hLgS3 slotBuy hiS, b], by rw [hLS3 slotBuy hiS, c]⟩)
        (fun ⟨a, b, c⟩ => ⟨a, by rw [hLS3 slotBuy hiS, b], c⟩))
      (by rw [hEqS3, hEqS2, hEqS0])
      (fun hAnz => by
        have hLeg2 := (hBrS2.resolve_left (fun h => hAnz h.1)).2.1
        have hHdr2 := (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.1
        rw [hLgS3 slotBuy hiS, show legEquityState s2 fS slotBuy = legEquityState s0 fS slotBuy by
          unfold legEquityState
          rw [hHdr2, hLeg2], hLgS0 slotBuy hiS])
      rfl rfl hRS4 hRLgS4 hSprS hSprSL hEqSF hLgSF (hC3.2 hCS2) hActS3 hSideS4 hEkS4 hCrS8
      (by rw [hCrS8.2.1, hMidS4, hLS3 slotBuy hiS, hMidS2, hMidEq])
      (fun j hj hne => by rw [hCrS8.2.2.2.2 _ hj hne, hOthS4 _ hj hne, hLS3 _ hj, hOthS2 _ hj hne, hLS0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubS, hCS8 (hC4.1 (hC3.2 hCS2))⟩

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
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  by_cases h0 : (TradeArgs.read s args).mode = 0
  · obtain ⟨hL, hS, hR⟩ := tradeCore_mode0_equity qf hSp h0 h
    exact ⟨fun hc => ⟨TradeFillEquityRule.of_clamp_true (hL hc).1, (hL hc).2⟩,
      fun hc => ⟨TradeFillEquityRule.of_clamp_true (hS hc).1, (hS hc).2⟩, hR⟩
  by_cases h1 : (TradeArgs.read s args).mode = 1
  · exact tradeCore_mode1_equity qf hSp h1 h
  by_cases h23 : (TradeArgs.read s args).mode = 2 ∨ (TradeArgs.read s args).mode = 3
  · obtain ⟨hL, hS, hR⟩ := tradeCore_mode23_equity qf hSp h23 h
    exact ⟨fun hc => ⟨TradeFillEquityRule.of_clamp_true (hL hc).1, (hL hc).2⟩,
      fun hc => ⟨TradeFillEquityRule.of_clamp_true (hS hc).1, (hS hc).2⟩, hR⟩
  exfalso
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨_, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp h8).2] at h
  have hB0 : (s.readU8 (args + TradeArgs.modeOff) == 0) = false := beq_false_of_ne h0
  have hB1 : (s.readU8 (args + TradeArgs.modeOff) == 1) = false := beq_false_of_ne h1
  have hB2 : (s.readU8 (args + TradeArgs.modeOff) == 2) = false := beq_false_of_ne (fun e => h23 (Or.inl e))
  have hB3 : (s.readU8 (args + TradeArgs.modeOff) == 3) = false := beq_false_of_ne (fun e => h23 (Or.inr e))
  simp only [hB0, hB1, hB2, hB3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
  cases h

#print axioms tradeCore_mode23_equity
#print axioms tradeCore_equity_both
end Percolator.Verify.TypedOpenStepTradeMode23

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode23."
