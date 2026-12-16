import Percolator.Verify.AbstractReduceOnlyNetted

/-! #104: constructive off-mark matcher/Core auto-netted reducing execution (`tradeNettedCore`, mode 4). -/

namespace Percolator.Verify.AbstractReduceOnlyNettedOffMark

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm
open Percolator.Verify.AbstractReduceOnlyTradeBase AbstractReduceOnlyTradeGates AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlyOffMark AbstractReduceOnlyNettedPrims AbstractReduceOnlyNetted

theorem tradeNettedCore_reducing_offMark_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : NettedOffMarkHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeNettedCore_reducing_of_mode1 (by decide) qf H.hiL H.hiS H.room H.align H.argsRead H.cL H.cS
    H.findL H.findS H.mktKeyValid H.sideL H.sideS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
    (fun subArgs s7 hRoom7 hAlign7 hSlot7 hSp7le hMem07 hMemB07 hRdMd hArgs7 cL7 cS7 hFL7 hFS7 hMk7 =>
      tradeCore_mode1_offMark_exists qf
        { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
          slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
          execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
          hiL := H.hiL, hiS := H.hiS, room := hRoom7, align := hAlign7
          modeRead := fun _ => hRdMd, argsRead := hArgs7, cL := cL7, cS := cS7
          statusOk := H.statusOk, findL := hFL7, findS := hFS7
          mktKeyL := hMk7.symm ▸ H.mktKeyL, mktKeyS := hMk7.symm ▸ H.mktKeyS
          mktKeyValid := H.mktKeyValid, mktKeyNotStack := H.mktKeyNotStack
          actL := H.actL, actS := H.actS, sideL := H.sideL, sideS := H.sideS
          entryL := H.entryL, entryS := H.entryS, pnlL := H.pnlL, pnlS := H.pnlS
          noAdlL := H.noAdlL, noAdlS := H.noAdlS, qtyPos := H.qtyPos, leL := H.leL, leS := H.leS
          mktL := H.mktL, mktS := H.mktS, cntL := H.cntL, cntS := H.cntS
          fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
          fullMmL := hSlot7 ▸ H.fullMmL, fullImL := hSlot7 ▸ H.fullImL
          fullMmS := hSlot7 ▸ H.fullMmS, fullImS := hSlot7 ▸ H.fullImS
          fitsRedL := hSlot7 ▸ H.fitsRedL, fitsRedS := hSlot7 ▸ H.fitsRedS
          clampOk := H.clampOk, sprBound := H.sprBound
          payS := hSlot7 ▸ H.payS, recvL := hSlot7 ▸ H.recvL
          payL := hSlot7 ▸ H.payL, recvS := hSlot7 ▸ H.recvS
          otherFlatL := fun h0 hLt j hj hNe =>
            (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h).symm ▸
              H.otherFlatL h0 hLt j hj hNe
          otherFlatS := fun h0 hGt j hj hNe =>
            (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h).symm ▸
              H.otherFlatS h0 hGt j hj hNe
          freshNz := H.freshNz, singleImL := H.singleImL, singleImS := H.singleImS
          fitCapFullL := hSlot7 ▸ H.fitCapFullL, fitCapFullS := hSlot7 ▸ H.fitCapFullS
          partialGateL := fun h0 hLt hQty =>
            let ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateL h0 hLt hQty
            ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt =>
              hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt⟩
          partialGateS := fun h0 hGt hQty =>
            let ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateS h0 hGt hQty
            ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt =>
              hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt⟩ })
theorem oracleAmm_and_tradeNettedCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      4 takerIsLong isRamping sM st k feedP feedC)
    (dCtxCore dCore mCore pBuyer pSeller argsCore : Ptr)
    (qf : QuadFrame dCore mCore pSeller pBuyer) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      ∃ HC : NettedOffMarkHyps dCore mCore pBuyer pSeller argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.allowWide = 0 ∧ HC.M.markPrice = markP ∧
        HC.M.imBps = imBps ∧ HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        (takerIsLong ≠ 0 → fData = pSeller ∧ HC.slotL = k) ∧
        (takerIsLong = 0 → fData = pBuyer ∧ HC.slotS = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty 0
        (if takerIsLong != 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeNettedCore dCore mCore pBuyer pSeller argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pSeller pBuyer) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun h => absurd h (by decide))
  obtain ⟨hFillPos, hFillMax, hFillInv⟩ := matcher_fill_bounds HM hFillEq
  obtain ⟨HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := 0) (takerIsBuying := if takerIsLong != 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ (fun h => absurd rfl h)
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeNettedCore_reducing_offMark_exists qf HC
  have hOi := reducedMkt_oi HC.M HC.LL HC.LS HC.qty
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.1
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.2
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyNettedOffMark."

end Percolator.Verify.AbstractReduceOnlyNettedOffMark
