import Percolator.Verify.TypedOpenStepTradeMode0Helpers

namespace Percolator.Verify.TypedOpenStepTradeMode01
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepTradeCoreEq Percolator.Verify.TypedOpenStepTradeMode0Helpers

theorem fin8_u64_eq {i : UInt64} (hi : i.toNat < 8) : UInt64.ofNat (⟨i.toNat, hi⟩ : Fin 8).val = i :=
  UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])

theorem fin8_u64_ne {i : UInt64} (hi : i.toNat < 8) {j : Fin 8} (hne : j ≠ ⟨i.toNat, hi⟩) :
    UInt64.ofNat j.val ≠ i := fun heq =>
  hne (Fin.ext (by
    have h1 := congrArg UInt64.toNat heq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
    exact h1))

theorem settled_of_credit {m0 m1 : Market} {sA sB sC : SvmState} {p slot : Ptr} {side : UInt8}
    (hi : slot.toNat < 8) (hm : MktPriceBpsKEq m1 m0)
    (hClean : InactiveLegsZeroPnl sA p)
    (hAct : (Leg.read sA (legPtrAt p slot)).active ≠ 0)
    (hSetSide : (Leg.read sB (legPtrAt p slot)).side = (Leg.read sA (legPtrAt p slot)).side)
    (hSetEk : (Leg.read sA (legPtrAt p slot)).side ≠ SIDE_FLAT →
      (Leg.read sA (legPtrAt p slot)).rawBasis ≠ 0 →
      (Leg.read sB (legPtrAt p slot)).entryK =
        if (Leg.read sA (legPtrAt p slot)).side = SIDE_LONG then m0.kLong else m0.kShort)
    (hCr : CreditLegPost m1 sB sC p slot side) :
    LegSettledAt m0 (Leg.read sC (legPtrAt p slot)) := by
  by_cases hFl : (Leg.read sB (legPtrAt p slot)).side = SIDE_FLAT
  · obtain ⟨hSd, hEk⟩ := hCr.2.2.1 hFl
    right
    right
    right
    rw [hSd, hEk, hm.2.2.2.2.1, hm.2.2.2.2.2.1]
  · obtain ⟨hSd, hEk⟩ := hCr.2.2.2.1 hFl
    have hNfA : (Leg.read sA (legPtrAt p slot)).side ≠ SIDE_FLAT := fun e => hFl (hSetSide.trans e)
    have hRnz : (Leg.read sA (legPtrAt p slot)).rawBasis ≠ 0 := fun hr => hNfA (hClean.2 slot hi hAct hr)
    right
    right
    right
    rw [hSd, hSetSide, hEk, hSetEk hNfA hRnz]

theorem mkTradeSubStep_allocCredit {m p slot : Ptr} {qty px : UInt64} {side : UInt8}
    {mFee : Market} {s sAllocIn sSettleIn sSettleOut sSprIn sSprOut t : SvmState}
    (hi : slot.toNat < 8) (hQtyPos : 0 < qty.toNat)
    (hMidEq : (Market.read s m).marketId = (Market.read sAllocIn m).marketId)
    (hMSettle : MktPriceBpsKEq (Market.read sSettleIn m) (Market.read s m))
    (hMSpr : MktPriceBpsKEq (Market.read sSprIn m) (Market.read s m))
    (hMFee : MktPriceBpsKEq mFee (Market.read s m))
    (hLegPre : Leg.read s (legPtrAt p slot) = Leg.read sAllocIn (legPtrAt p slot))
    (hHdrPre : (PortfolioHeader.read sAllocIn p).capital = (PortfolioHeader.read s p).capital)
    (hBr : ((Leg.read sAllocIn (legPtrAt p slot)).active = 0 ∧
        legEquityState sSettleIn p slot = (PortfolioHeader.read sAllocIn p).capital.toNat ∧
        (Leg.read sSettleIn (legPtrAt p slot)).side = SIDE_FLAT) ∨
      ((Leg.read sAllocIn (legPtrAt p slot)).active ≠ 0 ∧
        Leg.read sSettleIn (legPtrAt p slot) = Leg.read sAllocIn (legPtrAt p slot) ∧
        (Leg.read sAllocIn (legPtrAt p slot)).marketId = (Market.read sAllocIn m).marketId))
    (hEqPre : portfolioEquityState sSettleIn p = portfolioEquityState s p)
    (hLgPre : (Leg.read sAllocIn (legPtrAt p slot)).active ≠ 0 →
      legEquityState sSettleIn p slot = legEquityState s p slot)
    (hEqMid : portfolioEquityState sSprIn p = portfolioEquityState sSettleOut p)
    (hLgMid : legEquityState sSprIn p slot = legEquityState sSettleOut p slot)
    (hRL : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (portfolioEquityState sSettleIn p) (portfolioEquityState sSettleOut p))
    (hRLg : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (legEquityState sSettleIn p slot) (legEquityState sSettleOut p slot))
    (hSprP : SpreadDelta (Market.read sSprIn m) qty px true
      (portfolioEquityState sSprIn p) (portfolioEquityState sSprOut p))
    (hSprL : SpreadDelta (Market.read sSprIn m) qty px true
      (legEquityState sSprIn p slot) (legEquityState sSprOut p slot))
    (hFeeP : portfolioEquityState t p + tradeFeeNat qty mFee.markPrice mFee.tradeFeeBps =
      portfolioEquityState sSprOut p)
    (hFeeL : legEquityState t p slot + tradeFeeNat qty mFee.markPrice mFee.tradeFeeBps =
      legEquityState sSprOut p slot)
    (hCleanSettle : InactiveLegsZeroPnl sSettleIn p)
    (hActSettle : (Leg.read sSettleIn (legPtrAt p slot)).active ≠ 0)
    (hSetSide : (Leg.read sSettleOut (legPtrAt p slot)).side = (Leg.read sSettleIn (legPtrAt p slot)).side)
    (hSetEk : (Leg.read sSettleIn (legPtrAt p slot)).side ≠ SIDE_FLAT →
      (Leg.read sSettleIn (legPtrAt p slot)).rawBasis ≠ 0 →
      (Leg.read sSettleOut (legPtrAt p slot)).entryK =
        if (Leg.read sSettleIn (legPtrAt p slot)).side = SIDE_LONG then (Market.read sSettleIn m).kLong
        else (Market.read sSettleIn m).kShort)
    (hCr : CreditLegPost mFee sSettleOut t p slot side)
    (hMidPost : (Leg.read t (legPtrAt p slot)).marketId = (Market.read s m).marketId)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    TradeSubStepEquityRule (Market.read s m) qty px true
      (PortfolioSnap.ofState s p) (PortfolioSnap.ofState t p) := by
  refine ⟨hQtyPos, ⟨slot.toNat, hi⟩, portfolioEquityState sSprIn p, portfolioEquityState sSprOut p,
    legEquityState sSprIn p slot, legEquityState sSprOut p slot,
    tradeFeeNat qty (Market.read s m).markPrice (Market.read s m).tradeFeeBps,
    ?_, ?_, ?_, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hS0Eq : (PortfolioSnap.ofState s p).legs ⟨slot.toNat, hi⟩ = Leg.read sAllocIn (legPtrAt p slot) := by
      change Leg.read s (legPtrAt p (UInt64.ofNat slot.toNat)) = _
      rw [fin8_u64_eq hi, hLegPre]
    rw [hS0Eq, PortfolioSnap.ofState_portfolioEquity, PortfolioSnap.ofState_legEquity, fin8_u64_eq hi]
    rcases hBr with ⟨hA0, hLgCap, hFl⟩ | ⟨hAnz, hSEq, hMid0⟩
    · left
      refine ⟨hA0, ?_, ?_⟩
      · rw [hEqMid]
        unfold MarkSettleEquityRule at hRL
        rw [hFl] at hRL
        simp only [true_or, ↓reduceIte] at hRL
        rw [hRL, hEqPre]
      · rw [hLgMid]
        unfold MarkSettleEquityRule at hRLg
        rw [hFl] at hRLg
        simp only [true_or, ↓reduceIte] at hRLg
        rw [hRLg, hLgCap, hHdrPre]
        rfl
    · right
      refine ⟨hAnz, hMid0.trans hMidEq.symm, ?_, ?_⟩
      · rw [hEqMid]
        rw [hSEq, hEqPre] at hRL
        unfold MarkSettleEquityRule at hRL ⊢
        rw [← hMSettle.2.2.2.2.1, ← hMSettle.2.2.2.2.2.1]
        exact hRL
      · rw [hLgMid]
        rw [hSEq, hLgPre hAnz] at hRLg
        unfold MarkSettleEquityRule at hRLg ⊢
        rw [← hMSettle.2.2.2.2.1, ← hMSettle.2.2.2.2.2.1]
        exact hRLg
  · unfold SpreadDelta at hSprP ⊢
    rw [← hMSpr.1, ← hMSpr.2.1, ← hMSpr.2.2.1]
    exact hSprP
  · unfold SpreadDelta at hSprL ⊢
    rw [← hMSpr.1, ← hMSpr.2.1, ← hMSpr.2.2.1]
    exact hSprL
  · rw [PortfolioSnap.ofState_portfolioEquity, ← hMFee.1, ← hMFee.2.2.2.1]
    exact hFeeP
  · rw [PortfolioSnap.ofState_legEquity, fin8_u64_eq hi, ← hMFee.1, ← hMFee.2.2.2.1]
    exact hFeeL
  · change LegSettledAt (Market.read s m) (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat)))
    rw [fin8_u64_eq hi]
    exact settled_of_credit hi hMFee hCleanSettle hActSettle hSetSide
      (fun hnf hr => by rw [hSetEk hnf hr, hMSettle.2.2.2.2.1, hMSettle.2.2.2.2.2.1]) hCr
  · change (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat))).active ≠ 0 →
      (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat))).marketId = (Market.read s m).marketId
    rw [fin8_u64_eq hi]
    intro _
    exact hMidPost
  · intro j hjne
    change Leg.read t (legPtrAt p (UInt64.ofNat j.val)) = Leg.read s (legPtrAt p (UInt64.ofNat j.val))
    exact hOth _ (Specs.ofNat_lt8 j.isLt) (fin8_u64_ne hi hjne)

theorem mkTradeSubStep_close_base {m p slot : Ptr} {qty px : UInt64} {clamp : Bool}
    {s sSettleIn sSettleOut sSprIn sSprOut t : SvmState}
    (hi : slot.toNat < 8) (hQtyPos : 0 < qty.toNat)
    (hMSettle : MktPriceBpsKEq (Market.read sSettleIn m) (Market.read s m))
    (hMSpr : MktPriceBpsKEq (Market.read sSprIn m) (Market.read s m))
    (hLegPre : Leg.read s (legPtrAt p slot) = Leg.read sSettleIn (legPtrAt p slot))
    (hAct : (Leg.read sSettleIn (legPtrAt p slot)).active ≠ 0)
    (hMidPre : (Leg.read sSettleIn (legPtrAt p slot)).marketId = (Market.read s m).marketId)
    (hEqPre : portfolioEquityState sSettleIn p = portfolioEquityState s p)
    (hLgPre : legEquityState sSettleIn p slot = legEquityState s p slot)
    (hEqMid : portfolioEquityState sSprIn p = portfolioEquityState sSettleOut p)
    (hLgMid : legEquityState sSprIn p slot = legEquityState sSettleOut p slot)
    (hRL : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (portfolioEquityState sSettleIn p) (portfolioEquityState sSettleOut p))
    (hRLg : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (legEquityState sSettleIn p slot) (legEquityState sSettleOut p slot))
    (hSprP : SpreadDelta (Market.read sSprIn m) qty px clamp
      (portfolioEquityState sSprIn p) (portfolioEquityState sSprOut p))
    (hSprL : SpreadDelta (Market.read sSprIn m) qty px clamp
      (legEquityState sSprIn p slot) (legEquityState sSprOut p slot))
    (hEqPost : portfolioEquityState t p = portfolioEquityState sSprOut p)
    (hLgPost : legEquityState t p slot = legEquityState sSprOut p slot)
    (hSettled : LegSettledAt (Market.read s m) (Leg.read t (legPtrAt p slot)))
    (hMidPost : (Leg.read t (legPtrAt p slot)).active ≠ 0 →
      (Leg.read t (legPtrAt p slot)).marketId = (Market.read s m).marketId)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    TradeSubStepEquityRule (Market.read s m) qty px clamp
      (PortfolioSnap.ofState s p) (PortfolioSnap.ofState t p) := by
  refine ⟨hQtyPos, ⟨slot.toNat, hi⟩, portfolioEquityState sSprIn p, portfolioEquityState sSprOut p,
    legEquityState sSprIn p slot, legEquityState sSprOut p slot, 0,
    ?_, ?_, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · right
    have hLegEq : (PortfolioSnap.ofState s p).legs ⟨slot.toNat, hi⟩ = Leg.read sSettleIn (legPtrAt p slot) := by
      change Leg.read s (legPtrAt p (UInt64.ofNat slot.toNat)) = _
      rw [fin8_u64_eq hi, hLegPre]
    rw [hLegEq, PortfolioSnap.ofState_portfolioEquity, PortfolioSnap.ofState_legEquity, fin8_u64_eq hi]
    refine ⟨hAct, hMidPre, ?_, ?_⟩
    · rw [hEqMid, ← hEqPre]
      unfold MarkSettleEquityRule at hRL ⊢
      rw [← hMSettle.2.2.2.2.1, ← hMSettle.2.2.2.2.2.1]
      exact hRL
    · rw [hLgMid, ← hLgPre]
      unfold MarkSettleEquityRule at hRLg ⊢
      rw [← hMSettle.2.2.2.2.1, ← hMSettle.2.2.2.2.2.1]
      exact hRLg
  · unfold SpreadDelta at hSprP ⊢
    rw [← hMSpr.1, ← hMSpr.2.1, ← hMSpr.2.2.1]
    exact hSprP
  · unfold SpreadDelta at hSprL ⊢
    rw [← hMSpr.1, ← hMSpr.2.1, ← hMSpr.2.2.1]
    exact hSprL
  · rw [PortfolioSnap.ofState_portfolioEquity, hEqPost, Nat.add_zero]
  · rw [PortfolioSnap.ofState_legEquity, fin8_u64_eq hi, hLgPost, Nat.add_zero]
  · change LegSettledAt (Market.read s m) (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat)))
    rwa [fin8_u64_eq hi]
  · change (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat))).active ≠ 0 →
      (Leg.read t (legPtrAt p (UInt64.ofNat slot.toNat))).marketId = (Market.read s m).marketId
    rwa [fin8_u64_eq hi]
  · intro j hjne
    change Leg.read t (legPtrAt p (UInt64.ofNat j.val)) = Leg.read s (legPtrAt p (UInt64.ofNat j.val))
    exact hOth _ (Specs.ofNat_lt8 j.isLt) (fin8_u64_ne hi hjne)

theorem mkTradeSubStep_close {m p slot : Ptr} {qty px : UInt64} {clamp : Bool}
    {s sSettleIn sSettleOut sDebOut sSprOut t : SvmState}
    (hi : slot.toNat < 8) (hQtyPos : 0 < qty.toNat)
    (hMSettle : MktPriceBpsKEq (Market.read sSettleIn m) (Market.read s m))
    (hMSpr : MktPriceBpsKEq (Market.read sDebOut m) (Market.read s m))
    (hLegPre : Leg.read s (legPtrAt p slot) = Leg.read sSettleIn (legPtrAt p slot))
    (hAct : (Leg.read sSettleIn (legPtrAt p slot)).active ≠ 0)
    (hMidPre : (Leg.read sSettleIn (legPtrAt p slot)).marketId = (Market.read s m).marketId)
    (hSideNonFlat : (Leg.read sSettleIn (legPtrAt p slot)).side ≠ SIDE_FLAT)
    (hEqPre : portfolioEquityState sSettleIn p = portfolioEquityState s p)
    (hLgPre : legEquityState sSettleIn p slot = legEquityState s p slot)
    (hEqMid : portfolioEquityState sDebOut p = portfolioEquityState sSettleOut p)
    (hLgMid : legEquityState sDebOut p slot = legEquityState sSettleOut p slot)
    (hRL : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (portfolioEquityState sSettleIn p) (portfolioEquityState sSettleOut p))
    (hRLg : MarkSettleEquityRule (Market.read sSettleIn m) (Leg.read sSettleIn (legPtrAt p slot)) 0
      (legEquityState sSettleIn p slot) (legEquityState sSettleOut p slot))
    (hSprP : SpreadDelta (Market.read sDebOut m) qty px clamp
      (portfolioEquityState sDebOut p) (portfolioEquityState sSprOut p))
    (hSprL : SpreadDelta (Market.read sDebOut m) qty px clamp
      (legEquityState sDebOut p slot) (legEquityState sSprOut p slot))
    (hEqPost : portfolioEquityState t p = portfolioEquityState sSprOut p)
    (hLgPost : legEquityState t p slot = legEquityState sSprOut p slot)
    (hCleanSettle : InactiveLegsZeroPnl sSettleIn p)
    (hSetSide : (Leg.read sSettleOut (legPtrAt p slot)).side = (Leg.read sSettleIn (legPtrAt p slot)).side)
    (hSetEk : (Leg.read sSettleIn (legPtrAt p slot)).side ≠ SIDE_FLAT →
      (Leg.read sSettleIn (legPtrAt p slot)).rawBasis ≠ 0 →
      (Leg.read sSettleOut (legPtrAt p slot)).entryK =
        if (Leg.read sSettleIn (legPtrAt p slot)).side = SIDE_LONG then (Market.read sSettleIn m).kLong
        else (Market.read sSettleIn m).kShort)
    (hDebSide : (Leg.read sDebOut (legPtrAt p slot)).rawBasis ≠ 0 →
      (Leg.read sDebOut (legPtrAt p slot)).side = (Leg.read sSettleOut (legPtrAt p slot)).side)
    (hDebEk : (Leg.read sDebOut (legPtrAt p slot)).entryK = (Leg.read sSettleOut (legPtrAt p slot)).entryK)
    (hDebMid : (Leg.read sDebOut (legPtrAt p slot)).marketId = (Market.read s m).marketId)
    (hSprLeg : Leg.read sSprOut (legPtrAt p slot) = Leg.read sDebOut (legPtrAt p slot))
    (hPostSlot : (Leg.read t (legPtrAt p slot)).active = 0 ∨
      Leg.read t (legPtrAt p slot) = Leg.read sSprOut (legPtrAt p slot))
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    TradeSubStepEquityRule (Market.read s m) qty px clamp
      (PortfolioSnap.ofState s p) (PortfolioSnap.ofState t p) :=
  mkTradeSubStep_close_base hi hQtyPos hMSettle hMSpr hLegPre hAct hMidPre hEqPre hLgPre hEqMid hLgMid
    hRL hRLg hSprP hSprL hEqPost hLgPost
    (hPostSlot.elim Or.inl fun hEq7 =>
      if hR0 : (Leg.read t (legPtrAt p slot)).rawBasis = 0 then Or.inr (Or.inr (Or.inl hR0))
      else Or.inr (Or.inr (Or.inr (by
        have hRnz6 : (Leg.read sDebOut (legPtrAt p slot)).rawBasis ≠ 0 := by rwa [hEq7, hSprLeg] at hR0
        have hRnz0 : (Leg.read sSettleIn (legPtrAt p slot)).rawBasis ≠ 0 := fun hr0 =>
          hSideNonFlat (hCleanSettle.2 slot hi hAct hr0)
        rw [hEq7, hSprLeg, hDebSide hRnz6, hDebEk, hSetSide, hSetEk hSideNonFlat hRnz0,
          hMSettle.2.2.2.2.1, hMSettle.2.2.2.2.2.1]))))
    (fun hAnz => hPostSlot.elim (fun hA0 => absurd hA0 hAnz) fun hEq7 => by rw [hEq7, hSprLeg, hDebMid])
    hOth

theorem tradeCore_mode0_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 0)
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
  obtain ⟨hEqL0, hEqS0, hLgL0, hLgS0, hM0, hW0, hLL0, hLS0, _, _⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  have hModeB : (s.readU8 (args + TradeArgs.modeOff) == 0) = true := beq_iff_eq.mpr hMode
  rw [ite_eq_left hModeB] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure m s.slot⟩) h
  obtain ⟨slotL, s1, hAlL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨slotS, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiL, hActL1, hP1L, hEqS1, hLgS1, hM1, hW1, hSp1, hCS1fn, hMidL1, hOthL1, hBrL1⟩ :=
    alloc_quad_equity qf hRm0.2 hAlL
  obtain ⟨hiS, hActS2, hP2S, hEqL2, hLgL2, hM2, hW2s, hSp2, hCL2fn, hMidS2, hOthS2, hBrS2⟩ :=
    alloc_quad_equity qf.swap (hSp1 ▸ hRm0.2) hAlS
  have hMemS12 : MemStackOr s1 s2 (inSpan fS PflOff.size) :=
    (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.2.2.2.1.to_memStackOr (hSp1 ▸ hRm0.2)
  have hLL12 : LegsEq s1 s2 fL := (equity_eq_of_memStackOr qf.pfL.vp hiL hMemS12
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)).2.1
  have hMemL01 : MemStackOr s0 s1 (inSpan fL PflOff.size) :=
    (findOrAllocLegSlot_pres qf.pfL _ _ hAlL).2.2.2.2.2.1.to_memStackOr hRm0.2
  have hLS01 : LegsEq s0 s1 fS := (equity_eq_of_memStackOr qf.pfS.vp hiS hMemL01
    (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)).2.1
  have hActL2 : (Leg.read s2 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL12 slotL hiL]
    exact hActL1
  obtain ⟨_, uG1, hG1, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hG1).2] at h
  obtain ⟨_, uG2, hG2, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hG2).2] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 (hSp2.trans hSp1)
  obtain ⟨hRL3, hRLg3, hEqS3, hLgS3, hLS3, hM3, hW3, hStk3, hOthL3, hMidL3, hSideL3, _, hEkL3⟩ :=
    settle_quad_equity qf hiL (hRm2.mono (by omega)) hActL2 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL).2.2.2.1 ▸ hActL2
  have hC3 := settle_quad_clean qf hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS3 slotS hiS]
    exact hActS2
  obtain ⟨hRS4, hRLgS4, hEqL4, hLgL4, hLL4, hM4, hW4s, hStk4, hOthS4, hMidS4, hSideS4, _, hEkS4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL4 slotL hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  obtain ⟨_, s5, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSprL, hSprS, hSprLL, hSprSL, hM5, hW5, hStk5⟩ := applyExecSpread_equity qf (hRm4.mono (by omega)) hSpr
  obtain ⟨hLL5, hLS5⟩ := applyExecSpread_clean qf (hRm4.mono (by omega)) hSpr
  have hRm5 : StackRoom s5 856 := hStk5.room_after hRm4
  have hActL5 : (Leg.read s5 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL5 slotL hiL]
    exact hActL4
  have hActS5 : (Leg.read s5 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS5 slotS hiS]
    exact hActS4
  obtain ⟨hEqLF, hEqSF, hLgLF, hLgSF, hM8, hW8, hStk8, hCL8, hCS8, hCrL8, hCrS8⟩ :=
    mode0_mid_fee qf hiL hiS hActL5 hActS5 hRm5 h
  have hM02 : Market.read s2 m = Market.read s m := (hM2.trans hM1).trans hM0
  have hM30 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) := hM02 ▸ hM3
  have hM40 : MktPriceBpsKEq (Market.read s4 m) (Market.read s m) := hM4.trans hM30
  have hM50 : MktPriceBpsKEq (Market.read s5 m) (Market.read s m) := hM5 ▸ hM40
  have hMT0 : MktPriceBpsKEq (Market.read t m) (Market.read s m) := hM8.trans hM50
  have hWall : MemStackOr s t (QuadWall d m fL fS) :=
    ((((((hW0.trans_same hW1).trans_same (quadWall_swap hW2s)).trans_same hW3).trans_same
      (quadWall_swap hW4s)).trans_same (hW5.weaken fun _ hw => Or.inr (Or.inr hw))).trans_same hW8)
  have hStk : StackStep s t 1056 :=
    (hStk0.trans ((StackStep.of_sp_eq 0 (hSp2.trans hSp1)).trans
      (hStk3.trans (hStk4.trans (hStk5.trans hStk8))))).mono (by omega)
  have hMidEq : s0.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId hM0
  have hHdr0L : PortfolioHeader.read s0 fL = PortfolioHeader.read s fL :=
    (equity_eq_of_memStackOr qf.pfL.vp hiL (hMem0.to_memStackOr hSp.2) (fun _ _ b => b)).1
  have hHdr1S : PortfolioHeader.read s1 fS = PortfolioHeader.read s fS :=
    (equity_eq_of_memStackOr qf.pfS.vp hiS hMemL01 (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)).1.trans
      (equity_eq_of_memStackOr qf.pfS.vp hiS (hMem0.to_memStackOr hSp.2) (fun _ _ b => b)).1
  refine ⟨fun hCL => ?_, fun hCS => ?_, hMT0, hWall, hStk⟩
  · obtain ⟨hEqL1, hCL1⟩ := hP1L (hCL.of_legs_eq hLL0)
    have hSubL := mkTradeSubStep_allocCredit (m := m) (p := fL) (slot := slotL) (side := SIDE_LONG)
      (s := s) (sAllocIn := s0) (sSettleIn := s2) (sSettleOut := s3) (sSprIn := s4) (sSprOut := s5) (t := t)
      hiL hQtyPos hMidEq.symm (hM02 ▸ MktPriceBpsKEq.refl _) hM40 hM50 (hLL0 slotL hiL).symm
      (congrArg PortfolioHeader.capital hHdr0L)
      (hBrL1.imp (fun ⟨a, b, c, _⟩ => ⟨a, by rw [hLgL2 slotL hiL, b], by rw [hLL12 slotL hiL, c]⟩)
        (fun ⟨a, b, c⟩ => ⟨a, by rw [hLL12 slotL hiL, b], by
          rw [hM0]
          exact c.trans hMidEq⟩))
      (by rw [hEqL2, hEqL1, hEqL0])
      (fun hAnz => by
        have hLeg1 := (hBrL1.resolve_left (fun h => hAnz h.1)).2.1
        have hHdr1 := (findOrAllocLegSlot_pres qf.pfL _ _ hAlL).2.2.1
        rw [hLgL2 slotL hiL, show legEquityState s1 fL slotL = legEquityState s0 fL slotL by
          unfold legEquityState
          rw [hHdr1, hLeg1], hLgL0 slotL hiL])
      hEqL4 (hLgL4 slotL hiL) hRL3 hRLg3 hSprL (hSprLL slotL hiL) hEqLF hLgLF
      (hCL2fn hCL1) hActL2 hSideL3 hEkL3
      (creditPost_congr (MktPriceBpsKEq.refl _) (fun j hj => (hLL5 j hj).trans (hLL4 j hj))
        (fun _ _ => rfl) hiL hCrL8)
      (by rw [hCrL8.2.1, hLL5 slotL hiL, hLL4 slotL hiL, hMidL3, hLL12 slotL hiL, hMidL1, hMidEq])
      (fun j hj hne => by
        rw [hCrL8.2.2.2.2 _ hj hne, hLL5 _ hj, hLL4 _ hj, hOthL3 _ hj hne, hLL12 _ hj, hOthL1 _ hj hne, hLL0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubL, hCL8 ((hC4.2 (hC3.1 (hCL2fn hCL1))).of_legs_eq hLL5)⟩
  · obtain ⟨hEqS2, hCS2⟩ := hP2S (hCS1fn (hCS.of_legs_eq hLS0))
    have hSubS := mkTradeSubStep_allocCredit (m := m) (p := fS) (slot := slotS) (side := SIDE_SHORT)
      (s := s) (sAllocIn := s1) (sSettleIn := s3) (sSettleOut := s4) (sSprIn := s4) (sSprOut := s5) (t := t)
      hiS hQtyPos (by rw [hM1, hM0]) hM30 hM40 hM50
      ((hLS01 slotS hiS).trans (hLS0 slotS hiS)).symm (congrArg PortfolioHeader.capital hHdr1S)
      (hBrS2.imp (fun ⟨a, b, c, _⟩ => ⟨a, by rw [hLgS3 slotS hiS, b], by rw [hLS3 slotS hiS, c]⟩)
        (fun ⟨a, b, c⟩ => ⟨a, by rw [hLS3 slotS hiS, b], by
          rw [hM1, hM0]
          exact c.trans hMidEq⟩))
      (by rw [hEqS3, hEqS2, hEqS1, hEqS0])
      (fun hAnz => by
        have hLeg2 := (hBrS2.resolve_left (fun h => hAnz h.1)).2.1
        have hHdr2 := (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.1
        rw [hLgS3 slotS hiS, show legEquityState s2 fS slotS = legEquityState s1 fS slotS by
          unfold legEquityState
          rw [hHdr2, hLeg2], hLgS1 slotS hiS, hLgS0 slotS hiS])
      rfl rfl hRS4 hRLgS4 hSprS (hSprSL slotS hiS) hEqSF hLgSF
      (hC3.2 hCS2) hActS3 hSideS4 hEkS4
      (creditPost_congr (MktPriceBpsKEq.refl _) hLS5 (fun _ _ => rfl) hiS hCrS8)
      (by rw [hCrS8.2.1, hLS5 slotS hiS, hMidS4, hLS3 slotS hiS, hMidS2, hMidEq])
      (fun j hj hne => by
        rw [hCrS8.2.2.2.2 _ hj hne, hLS5 _ hj, hOthS4 _ hj hne, hLS3 _ hj, hOthS2 _ hj hne, hLS01 _ hj, hLS0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubS, hCS8 ((hC4.1 (hC3.2 hCS2)).of_legs_eq hLS5)⟩

private theorem mode1_tail_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS px markP freshCtx curSlot : UInt64} {s t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (hRm : StackRoom s 320)
    (h : (do
      if px != 0 && px != markP then
        if px > markP then requirePortfolioIm fS freshCtx curSlot
        else requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotL
      freeLegIfEmpty fS slotS) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    legEquityState t fL slotL = legEquityState s fL slotL ∧
    legEquityState t fS slotS = legEquityState s fS slotS ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 320 ∧
    (InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl t fS) ∧
    ((Leg.read t (legPtrAt fL slotL)).active = 0 ∨
      Leg.read t (legPtrAt fL slotL) = Leg.read s (legPtrAt fL slotL)) ∧
    ((Leg.read t (legPtrAt fS slotS)).active = 0 ∨
      Leg.read t (legPtrAt fS slotS) = Leg.read s (legPtrAt fS slotS)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt fL j) = Leg.read s (legPtrAt fL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt fS j) = Leg.read s (legPtrAt fS j)) := by
  have hIm : ∃ s1, (do freeLegIfEmpty fL slotL
                       freeLegIfEmpty fS slotS) s1 = .ok () t ∧
      portfolioEquityState s1 fL = portfolioEquityState s fL ∧
      portfolioEquityState s1 fS = portfolioEquityState s fS ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fL j = legEquityState s fL j) ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fS j = legEquityState s fS j) ∧
      Market.read s1 m = Market.read s m ∧
      MemStackOr s s1 (QuadWall d m fL fS) ∧ StackStep s s1 320 ∧
      LegsEq s s1 fL ∧ LegsEq s s1 fS := by
    by_cases h1 : (px != 0 && px != markP) = true
    · rw [ite_eq_left h1] at h
      by_cases h2 : px > markP
      · rw [ite_eq_left h2] at h
        obtain ⟨_, s1, hImS, hK⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hL, hS, hLgL, hLgS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf qf.pfS hRm hImS
        exact ⟨s1, hK, hL, hS, hLgL, hLgS, hM, hW, hStk, hLL, hLS⟩
      · rw [ite_eq_right h2] at h
        obtain ⟨_, s1, hImL, hK⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hL, hS, hLgL, hLgS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf qf.pfL hRm hImL
        exact ⟨s1, hK, hL, hS, hLgL, hLgS, hM, hW, hStk, hLL, hLS⟩
    · rw [ite_eq_right h1] at h
      exact ⟨s, h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _,
        fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s1, hFr, hL1, hS1, hLgL1, hLgS1, hM1, hW1, hStk1, hLL1, hLS1⟩ := hIm
  have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStk1.2 hRm.2
  obtain ⟨_, s2, hFL, hFS⟩ := (bind_ok_iff ..).mp hFr
  obtain ⟨hL2, hS2, hLgL2, hLgS2, hM2, hW2, hSp2, hCL2, hCS2, hSlL2, hOthL2, hLS2⟩ :=
    freeLegIfEmpty_quad_equity qf hiL hHi1 hFL
  obtain ⟨hS3, hL3, hLgS3, hLgL3, hM3, hW3s, hSp3, hCS3, hCL3, hSlS3, hOthS3, hLL3⟩ :=
    freeLegIfEmpty_quad_equity qf.swap hiS (hSp2 ▸ hHi1) hFS
  exact ⟨by rw [hL3, hL2, hL1], by rw [hS3, hS2, hS1],
    by rw [hLgL3 slotL hiL, hLgL2, hLgL1 slotL hiL], by rw [hLgS3, hLgS2 slotS hiS, hLgS1 slotS hiS],
    (hM3.trans hM2).trans hM1,
    (hW1.trans_same hW2).trans_same (quadWall_swap hW3s),
    ⟨(hSp3.trans hSp2) ▸ hStk1.1, (hSp3.trans hSp2) ▸ hStk1.2⟩,
    fun hCL => hCL3 (hCL2 (hCL.of_legs_eq hLL1)), fun hCS => hCS3 (hCS2 (hCS.of_legs_eq hLS1)),
    hSlL2.imp (fun h0 => by
      rw [hLL3 slotL hiL]
      exact h0) (fun heq => by rw [hLL3 slotL hiL, heq, hLL1 slotL hiL]),
    hSlS3.imp id (fun heq => by rw [heq, hLS2 slotS hiS, hLS1 slotS hiS]),
    fun j hj hne => by rw [hLL3 j hj, hOthL2 j hj hne, hLL1 j hj],
    fun j hj hne => by rw [hOthS3 j hj hne, hLS2 j hj, hLS1 j hj]⟩

theorem tradeCore_mode1_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 1)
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
  unfold tradeCore at h
  svm_symexec h 8
  have hQtyPos : 0 < (TradeArgs.read s args).qty.toNat := UInt64.lt_iff_toNat_lt.mp hreq
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨hEqL0, hEqS0, hLgL0, hLgS0, hM0, hW0, hLL0, hLS0, _, _⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  have hM1b : s.readU8 (args + TradeArgs.modeOff) = 1 := hMode
  simp only [hM1b, show ((1 : UInt8) == 0) = false from by decide,
    show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨slotL, s1, hFL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS1Eq, hResL⟩ := findLegLoop_spec fL _ 0 slotL s0 s1 hFL
  subst s1
  obtain ⟨slotS, s2, hFS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS2Eq, hResS⟩ := findLegLoop_spec fS _ 0 slotS s0 s2 hFS
  subst s2
  obtain ⟨hLtB, h⟩ := SvmPeel.bind_require_ok h
  have hLts : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLtB
    exact hLtB
  have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.1
  have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.2
  have hActL0 : (Leg.read s0 (legPtrAt fL slotL)).active ≠ 0 := hResL.active hLts.1
  have hActS0 : (Leg.read s0 (legPtrAt fS slotS)).active ≠ 0 := hResS.active hLts.2
  have hMidL0 : (Leg.read s0 (legPtrAt fL slotL)).marketId = (Market.read s m).marketId := by
    have hM := hResL.elim (fun x => x.2.2.1.2) fun b => absurd (b.1 ▸ hLts.1) (by decide)
    exact hM.trans (congrArg Market.marketId hM0)
  have hMidS0 : (Leg.read s0 (legPtrAt fS slotS)).marketId = (Market.read s m).marketId := by
    have hM := hResS.elim (fun x => x.2.2.1.2) fun b => absurd (b.1 ▸ hLts.2) (by decide)
    exact hM.trans (congrArg Market.marketId hM0)
  svm_symexec h 5
  have hSideL0 : (Leg.read s0 (legPtrAt fL slotL)).side = SIDE_LONG := hreq_1.1
  have hSideS0 : (Leg.read s0 (legPtrAt fS slotS)).side = SIDE_SHORT := hreq_1.2
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRL3, hRLg3, hEqS3, hLgS3, hLS3, hM3, hW3, hStk3, hOthL3, hMidL3, hSideL3, _, hEkL3⟩ :=
    settle_quad_equity qf hiL (hRm0.mono (by omega)) hActL0 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL0 (hRm0.mono (by omega)) hSetL).2.2.2.1 ▸ hActL0
  have hC3 := settle_quad_clean qf hiL hActL0 (hRm0.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm0
  have hActS3 : (Leg.read s3 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS3 slotS hiS]
    exact hActS0
  obtain ⟨hRS4, hRLgS4, hEqL4, hLgL4, hLL4, hM4, hW4s, hStk4, hOthS4, hMidS4, hSideS4, _, hEkS4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL4 slotL hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  svm_symexec h 8 using [sideCap_frame]
  obtain ⟨hEqL5, hEqS5, hLgL5, hLgS5, hM5, hW5, hLL5, hLS5, _, _⟩ := pure_of_symFrame qf hRm4.2 hframe
  have hRm5 : StackRoom s4₂ 872 := hstack.room_after (need := 872) (hRm4.mono (by omega))
  obtain ⟨_, s6, hBil, h⟩ := (bind_ok_iff ..).mp h
  have hActL5 : (Leg.read s4₂ (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL5 slotL hiL]
    exact hActL4
  have hActS5 : (Leg.read s4₂ (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS5 slotS hiS]
    exact hActS4
  obtain ⟨hEqL6, hEqS6, hLgL6, hLgS6, hM6, hW6, hStk6, hLegL6, hLegS6⟩ :=
    bilateralReduceCore_equity qf hiL hiS hActL5 hActS5 (hRm5.mono (by omega)) hBil
  have hRm6 : StackRoom s6 760 := hStk6.room_after hRm5
  obtain ⟨_, s7, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSprS, hSprL, hSprSL, hSprLL, hM7, hW7s, hStk7⟩ := applyExecSpread_equity qf.swap (hRm6.mono (by omega)) hSpr
  obtain ⟨hLS7, hLL7⟩ := applyExecSpread_clean qf.swap (hRm6.mono (by omega)) hSpr
  have hRm7 : StackRoom s7 712 := hStk7.room_after hRm6
  obtain ⟨_, uM, hGM, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hGM).2] at h
  have hCL6fn : InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl s6 fL := fun hCL =>
    inactiveZero_of_single_slot hLegL6.2.2.2.2.2 (fun ha => absurd ha hLegL6.1) (fun _ hr => hLegL6.2.2.2.1 hr)
      ((hC4.2 (hC3.1 (hCL.of_legs_eq hLL0))).of_legs_eq hLL5)
  have hCS6fn : InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl s6 fS := fun hCS =>
    inactiveZero_of_single_slot hLegS6.2.2.2.2.2 (fun ha => absurd ha hLegS6.1) (fun _ hr => hLegS6.2.2.2.1 hr)
      ((hC4.1 (hC3.2 (hCS.of_legs_eq hLS0))).of_legs_eq hLS5)
  obtain ⟨hEqL8, hEqS8, hLgL8, hLgS8, hM8, hW8, hStk8, hCL8, hCS8, hSlL8, hSlS8, hOthL8, hOthS8⟩ :=
    mode1_tail_equity qf hiL hiS (hRm7.mono (by omega)) h
  have hM30 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) := hM0 ▸ hM3
  have hM60 : MktPriceBpsKEq (Market.read s6 m) (Market.read s m) := hM6.trans (hM5 ▸ hM4.trans hM30)
  refine ⟨fun hCL => ?_, fun hCS => ?_, hM8 ▸ hM7 ▸ hM60,
    ((((((hW0.trans_same hW3).trans_same (quadWall_swap hW4s)).trans_same hW5).trans_same hW6).trans_same
      (quadWall_swap (hW7s.weaken fun _ hw => Or.inr (Or.inr hw)))).trans_same hW8),
    (hStk0.trans (hStk3.trans (hStk4.trans (hstack.trans (hStk6.trans (hStk7.trans hStk8)))))).mono (by omega)⟩
  · have hSubL := mkTradeSubStep_close (m := m) (p := fL) (slot := slotL)
      (s := s) (sSettleIn := s0) (sSettleOut := s3) (sDebOut := s6) (sSprOut := s7) (t := t)
      hiL hQtyPos (hM0 ▸ MktPriceBpsKEq.refl _) hM60 (hLL0 slotL hiL).symm hActL0 hMidL0
      (hSideL0 ▸ by decide) hEqL0 (hLgL0 slotL hiL) (by rw [hEqL6, hEqL5, hEqL4])
      (by rw [hLgL6, hLgL5 slotL hiL, hLgL4 slotL hiL]) hRL3 hRLg3 hSprL (hSprLL slotL hiL) hEqL8 hLgL8
      (hCL.of_legs_eq hLL0) hSideL3 hEkL3
      (fun hr => by rw [hLegL6.2.2.2.2.1 hr, hLL5 slotL hiL, hLL4 slotL hiL])
      (by rw [hLegL6.2.2.1, hLL5 slotL hiL, hLL4 slotL hiL])
      (by rw [hLegL6.2.1, hLL5 slotL hiL, hLL4 slotL hiL, hMidL3, hMidL0])
      (hLL7 slotL hiL) hSlL8
      (fun j hj hne => by
        rw [hOthL8 _ hj hne, hLL7 _ hj, hLegL6.2.2.2.2.2 _ hj hne, hLL5 _ hj, hLL4 _ hj, hOthL3 _ hj hne, hLL0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inr rfl) hSubL, hCL8 ((hCL6fn hCL).of_legs_eq hLL7)⟩
  · have hSubS := mkTradeSubStep_close (m := m) (p := fS) (slot := slotS)
      (s := s) (sSettleIn := s3) (sSettleOut := s4) (sDebOut := s6) (sSprOut := s7) (t := t)
      hiS hQtyPos hM30 hM60 ((hLS0 slotS hiS).symm.trans (hLS3 slotS hiS).symm) hActS3
      ((congrArg Leg.marketId (hLS3 slotS hiS)).trans hMidS0)
      (by
        rw [hLS3 slotS hiS, hSideS0]
        decide)
      (by rw [hEqS3, hEqS0]) (by rw [hLgS3 slotS hiS, hLgS0 slotS hiS])
      (by rw [hEqS6, hEqS5]) (by rw [hLgS6, hLgS5 slotS hiS]) hRS4 hRLgS4 hSprS (hSprSL slotS hiS) hEqS8 hLgS8
      (hC3.2 (hCS.of_legs_eq hLS0)) hSideS4 hEkS4
      (fun hr => by rw [hLegS6.2.2.2.2.1 hr, hLS5 slotS hiS])
      (by rw [hLegS6.2.2.1, hLS5 slotS hiS])
      (by rw [hLegS6.2.1, hLS5 slotS hiS, hMidS4, hLS3 slotS hiS, hMidS0])
      (hLS7 slotS hiS) hSlS8
      (fun j hj hne => by
        rw [hOthS8 _ hj hne, hLS7 _ hj, hLegS6.2.2.2.2.2 _ hj hne, hLS5 _ hj, hOthS4 _ hj hne, hLS3 _ hj, hLS0 _ hj])
    exact ⟨TradeFillEquityRule.single (Or.inr rfl) hSubS, hCS8 ((hCS6fn hCS).of_legs_eq hLS7)⟩

#print axioms tradeCore_mode0_equity
#print axioms tradeCore_mode1_equity
end Percolator.Verify.TypedOpenStepTradeMode01

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode01."
