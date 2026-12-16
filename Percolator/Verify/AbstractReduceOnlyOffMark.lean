import Percolator.Verify.AbstractReduceOnlyTradeGates
import Percolator.Verify.AbstractReduceOnlyMultiFresh

/-! #104: constructive off-mark matcher/Core reducing execution (`tradeCore`, mode 1). -/

namespace Percolator.Verify.AbstractReduceOnlyOffMark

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

structure OffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : reqMode = 1 → s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  otherFlatL : execPrice ≠ 0 → execPrice < M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      (Leg.read s (legPtrAt pL j)).active = 0 ∨ (Leg.read s (legPtrAt pL j)).side = SIDE_FLAT
  otherFlatS : execPrice ≠ 0 → execPrice > M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      (Leg.read s (legPtrAt pS j)).active = 0 ∨ (Leg.read s (legPtrAt pS j)).side = SIDE_FLAT
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  singleImL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty → HL.totalIm ≤ LL.cachedIm
  singleImS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty → HS.totalIm ≤ LS.cachedIm
  fitCapFullL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty →
    let HL' := reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty
    (HL'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HL'.totalLockedMm.toNat < 2 ^ 64
  fitCapFullS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty →
    let HS' := reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty
    (HS'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HS'.totalLockedMm.toNat < 2 ^ 64
  partialGateL : execPrice ≠ 0 → execPrice < M.markPrice → qty < LL.rawBasis →
    let HL' := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LL' := reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LL'.cachedMm.toNat ≤ LL'.lockedMm.toNat ∧
    HL'.capital.toNat + HL'.totalLockedMm.toNat < 2 ^ 64 ∧
    HL'.totalIm.toNat ≤ HL'.capital.toNat + HL'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = HL' → Leg.read t (legPtrAt pL slotL) = LL' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pL (legPtrAt pL slotL) freshCtx s.slot t,
        LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps
  partialGateS : execPrice ≠ 0 → execPrice > M.markPrice → qty < LS.rawBasis →
    let HS' := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LS' := reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LS'.cachedMm.toNat ≤ LS'.lockedMm.toNat ∧
    HS'.capital.toNat + HS'.totalLockedMm.toNat < 2 ^ 64 ∧
    HS'.totalIm.toNat ≤ HS'.capital.toNat + HS'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = HS' → Leg.read t (legPtrAt pS slotS) = LS' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pS (legPtrAt pS slotS) freshCtx s.slot t,
        LS'.cachedIm.toNat = newMarginNat LS' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps
abbrev Mode1OffMarkHyps (d m pL pS args : Ptr) (s : SvmState) :=
  OffMarkHyps 256 1 d m pL pS args s
abbrev NettedOffMarkHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  OffMarkHyps 296 4 d m pSeller pBuyer args s
theorem tradeCore_mode1_offMark_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : Mode1OffMarkHyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeCore_mode1_of_imGates (Nat.le_refl 256) qf
    { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
      slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
      execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
      hiL := H.hiL, hiS := H.hiS, room := H.room, align := H.align
      modeRead := H.modeRead rfl, argsRead := H.argsRead, cL := H.cL, cS := H.cS
      statusOk := H.statusOk, findL := H.findL, findS := H.findS
      mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS
      sideL := H.sideL, sideS := H.sideS, entryL := H.entryL, entryS := H.entryS
      pnlL := H.pnlL, pnlS := H.pnlS, noAdlL := H.noAdlL, noAdlS := H.noAdlS
      qtyPos := H.qtyPos, leL := H.leL, leS := H.leS, mktL := H.mktL, mktS := H.mktS
      cntL := H.cntL, cntS := H.cntS, fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
      fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS
      fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk, sprBound := H.sprBound
      payS := H.payS, recvL := H.recvL, payL := H.payL, recvS := H.recvS, freshNz := H.freshNz }
    (fun s5 h0 hGt' hNz room5 hBel05 c5S' hOtherS5 =>
      offMark_payingImStep qf.pfS H.hiS c5S' room5 hNz H.actS
        (by simp [H.sideS, SIDE_SHORT, SIDE_FLAT]) H.leS H.sprBound (H.payS h0 hGt')
        (fun j hj hneJ => hOtherS5 j hj hneJ ▸ H.otherFlatS h0 hGt' j hj hneJ)
        (H.singleImS h0 hGt') (H.fitCapFullS h0 hGt')
        (fun hPart => let hPG := H.partialGateS h0 hGt' hPart
          ⟨hPG.1, hPG.2.1, hPG.2.2.1, fun hp hl hm => hPG.2.2.2 s5 hBel05.1 hp hl hm⟩))
    (fun s5 h0 hLt' hNz room5 hBel05 c5L' hOtherL5 =>
      offMark_payingImStep qf.pfL H.hiL c5L' room5 hNz H.actL
        (by simp [H.sideL, SIDE_LONG, SIDE_FLAT]) H.leL H.sprBound (H.payL h0 hLt')
        (fun j hj hneJ => hOtherL5 j hj hneJ ▸ H.otherFlatL h0 hLt' j hj hneJ)
        (H.singleImL h0 hLt') (H.fitCapFullL h0 hLt')
        (fun hPart => let hPG := H.partialGateL h0 hLt' hPart
          ⟨hPG.1, hPG.2.1, hPG.2.2.1, fun hp hl hm => hPG.2.2.2 s5 hBel05.1 hp hl hm⟩))
/-- **#104, end-to-end compiled matcher + compiled Core off-mark reducing close (`mode = 1`).** Compiled
    `oracleAmmQuoteBody` succeeds against AMM inventory with positive `fillQty ≤ maxQty` and an off-mark
    `execPrice` within Core's divergence guard. Compiled `validateMatcherHeader`/`validateMatcherLeg` accept the
    quote, and compiled `tradeCore` executes the reducing close at exactly `(execPrice, fillQty)`. Core success
    is proved (`tradeCore_mode1_offMark_exists`, full closes read back `zeroLeg`), never assumed. -/
theorem oracleAmm_and_tradeCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed limitPrice : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      1 takerIsLong isRamping sM st k feedP feedC)
    (hMode1 : let buying := isBuyingB 1 takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (sM.readU64 (dCtx + AmmOff.confMultBps)))
      let ammInv := sM.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := sM.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := sM.readU64 (dCtx + AmmOff.maxSkewBps)
      let redSp := sM.readU64 (dCtx + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat)
    (dCtxCore dCore mCore pL pS argsCore : Ptr) (qf : QuadFrame dCore mCore pL pS) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      (limitPrice ≠ 0 →
        ((if takerIsLong == 0 then (1 : UInt8) else 0) ≠ 0 → px ≤ limitPrice) ∧
        ((if takerIsLong == 0 then (1 : UInt8) else 0) = 0 → limitPrice ≤ px)) ∧
      ∃ HC : Mode1OffMarkHyps dCore mCore pL pS argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.M.markPrice = markP ∧ HC.M.imBps = imBps ∧
        HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        HC.allowWide = (if limitPrice != 0 then 1 else 0) ∧
        (takerIsLong ≠ 0 → fData = pS ∧ HC.slotS = k) ∧
        (takerIsLong = 0 → fData = pL ∧ HC.slotL = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty limitPrice
        (if takerIsLong == 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeCore dCore mCore pL pS argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pL pS) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun _ => hMode1)
  obtain ⟨hFillPos, hFillMax, hFillInv⟩ := matcher_fill_bounds HM hFillEq
  obtain ⟨hLim, HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := limitPrice) (takerIsBuying := if takerIsLong == 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ hLim
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeCore_mode1_offMark_exists qf HC
  have hOi := reducedMkt_oi HC.M HC.LL HC.LS HC.qty
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.1
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.2
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyOffMark."

end Percolator.Verify.AbstractReduceOnlyOffMark
