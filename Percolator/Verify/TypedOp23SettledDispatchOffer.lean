import Percolator.Verify.TypedOp23SettledNettedCore

/-!
Unified post-ADL multi-leg Core execution (`dispatchOfferCore_settled_exists`) for BOTH
reducing modes (`mode = 1` and `mode = 4`) and BOTH taker directions WITHOUT `entryK = kSide`
or `posPnl = 0`, returning exact `SettledTradeOutcome`, sibling-leg preservation, and `SpMeta`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledDispatchOffer

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledTradeCore
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23SettledCoreSpMeta
open Percolator.Verify.TypedOp23SettledNettedCore

/-- Unified post-ADL multi-leg Core execution for `mode ∈ {1, 4}` and both taker directions,
    WITHOUT `entryK = kSide` or `posPnl = 0`, returning `SettledTradeOutcome`, sibling-leg
    preservation, and `SpMeta s sPost`. -/
theorem dispatchOfferCore_settled_exists {d m taker lp args : Ptr} {mode takerIsLong : UInt8}
    {s : SvmState} (hMode : mode = 1 ∨ mode = 4)
    (qf : QuadFrame d m (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong))
    (H : SettledMultiHyps 752 mode d m (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong) args s) :
    let pL := offerLongPfl taker lp mode takerIsLong
    let pS := offerShortPfl taker lp mode takerIsLong
    ∃ sPost, dispatchOfferCore d m taker lp args mode takerIsLong s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Below s sPost (QuadWall d m pL pS) ∧
      StackStep s sPost 752 ∧
      SpMeta s sPost ∧
      SettledTradeOutcome d m pL pS H.qty H.execPrice s.slot H.D H.M H.HL H.HS H.LL H.LS
        H.slotL H.slotS sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read sPost (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read sPost (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  rcases hMode with rfl | rfl
  · let hM1 : SettledMultiMode1Hyps d m (offerLongPfl taker lp 1 takerIsLong)
        (offerShortPfl taker lp 1 takerIsLong) args s :=
      { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS,
        slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty,
        execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide,
        hiL := H.hiL, hiS := H.hiS, room := H.room.mono (by decide), align := H.align,
        modeRead := H.modeRead, argsRead := H.argsRead, cL := H.cL, cS := H.cS,
        statusOk := H.statusOk, findL := H.findL, findS := H.findS,
        mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid,
        mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS,
        sideL := H.sideL, sideS := H.sideS, oiLPos := H.oiLPos, oiSPos := H.oiSPos,
        adlL := H.adlL, adlS := H.adlS, mktL := H.mktL, mktS := H.mktS,
        qtyPos := H.qtyPos, leL := H.leL, leS := H.leS,
        remPosL := H.remPosL, remPosS := H.remPosS, cntL := H.cntL, cntS := H.cntS,
        settleL := H.settleL, settleS := H.settleS,
        fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS,
        fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk,
        sprBound := H.sprBound, payS := H.payS, recvL := H.recvL,
        payL := H.payL, recvS := H.recvS, freshNz := H.freshNz,
        multiGateL := H.multiGateL, multiGateS := H.multiGateS }
    obtain ⟨sPost, hRun, hMem, hBel, hSp, hOut, hSibL, hSibS⟩ :=
      tradeCore_mode1_settled_exists qf hM1
    have hSp752 : StackStep s sPost 752 :=
      ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSp.1, hSp.2⟩
    have hMeta := tradeCore_mode1_spMeta (H.modeRead rfl) hRun
    simpa only [dispatchOfferCore, show ((1 : UInt8) == 4) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] using
      ⟨sPost, hRun, hMem, hBel, hSp752, hMeta, hOut, hSibL, hSibS⟩
  · obtain ⟨sPost, hRun, hMem, hBel, hSp, hMeta, hOut, hSibL, hSibS⟩ :=
      tradeNettedCore_settled_exists qf H
    simpa only [dispatchOfferCore, show ((4 : UInt8) == 4) = true from rfl, ↓reduceIte] using
      ⟨sPost, hRun, hMem, hBel, hSp, hMeta, hOut, hSibL, hSibS⟩

end Percolator.Verify.TypedOp23SettledDispatchOffer

#print axioms Percolator.Verify.TypedOp23SettledDispatchOffer.dispatchOfferCore_settled_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledDispatchOffer."
