import Percolator.Verify.AbstractOp23LpGrowPrims

/-!
Hypothesis bundles for `tradeCore` hand-off modes (`mode = 2` Long->Long, `mode = 3` Short->Short)
and `tradeNettedCore` (`mode = 4`) covering Case A (LP open from flat/unallocated), Case B (LP grow
same-side), and Case C (LP flip across zero), on post-ADL (`0 < oiSide ≤ rawSide`), multi-leg
portfolios with arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowHyps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadWall)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractOp23LpGrowModel

/-- Complete post-ADL, multi-leg, arbitrary-unsettled-PnL hypotheses for `tradeCore` hand-off
    (`mode = 2` Long->Long or `mode = 3` Short->Short) covering Case A (`kind = .unalloc | .flat`)
    and Case B (`kind = .sameSide`). -/
structure LpGrowCoreHyps (needRoom : Nat) (kind : LpStartKind) (reqMode : UInt8)
    (d m pSell pBuy args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HSell : PortfolioHeader
  HBuy : PortfolioHeader
  LSell : Leg
  LBuy : Leg
  slotSell : UInt64
  slotBuy : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  modeValid : reqMode = 2 ∨ reqMode = 3
  hiSell : slotSell.toNat < 8
  hiBuy : slotBuy.toNat < 8
  room : StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : needRoom = 960 → s.readU8 (args + TradeArgs.modeOff) = reqMode
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cSell : Ctx s s d m pSell (legPtrAt pSell slotSell) D M HSell LSell
  cBuy : Ctx s s d m pBuy (legPtrAt pBuy slotBuy) D M HBuy LBuy
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  oracleFresh : M.status = STATUS_ACTIVE →
    (if s.slot ≥ M.lastOracleSlot then s.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  findSell : findLegLoop pSell M.marketId 0 s = .ok slotSell s
  mktKeySell : LSell.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  mktKeyDisjBuy : spansDisjoint mktKey 32 pBuy PflOff.size
  actSell : LSell.active ≠ 0
  sideSell : LSell.side = hoTargetSide reqMode
  lpAlloc : kind = .unalloc →
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt pBuy j)).active = 0 ∨
      (Leg.read s (legPtrAt pBuy j)).marketId ≠ M.marketId) ∧
    (∀ j : UInt64, j.toNat < slotBuy.toNat → (Leg.read s (legPtrAt pBuy j)).active ≠ 0) ∧
    LBuy.active = 0
  lpHit : kind ≠ .unalloc →
    findLegLoop pBuy M.marketId 0 s = .ok slotBuy s ∧ LBuy.market = readPubkey s mktKey ∧
    LBuy.active = 1
  lpSide : match kind with
    | .unalloc => True
    | .flat => LBuy.side = SIDE_FLAT
    | .sameSide => LBuy.side = hoTargetSide reqMode ∧ 0 < LBuy.rawBasis.toNat
  oiPos : 0 < (hoOiSide M reqMode).toNat
  adlOk : hoOiSide M reqMode ≤ hoRawSide M reqMode
  mktSell : LSell.rawBasis ≤ hoRawSide M reqMode
  qtyPos : 0 < qty.toNat
  qtyLeCap : qty ≤ sideCapVal (hoOiSide M reqMode) (hoRawSide M reqMode) LSell.rawBasis
  remPos : LSell.rawBasis - hoRawXfer M LSell reqMode qty > 0 →
    0 < (legCloseCapVal (LSell.rawBasis - hoRawXfer M LSell reqMode qty)
      (hoOiSide M reqMode) (hoRawSide M reqMode)).toNat
  cntSell : LSell.rawBasis = hoRawXfer M LSell reqMode qty →
    1 ≤ (lpSettleM kind (settleFullM M HSell LSell) HBuy
      (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))).activeLegs.toNat
  settleSell : SettleFits D M HSell LSell
  settleBuy : LpSettleFits kind (settleFullD D M HSell LSell) (settleFullM M HSell LSell)
    HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
  fullMmSell : LSell.rawBasis = hoRawXfer M LSell reqMode qty →
    (if (settleFullH M HSell LSell).totalMm ≥ (settleFullL M HSell LSell s.slot).cachedMm
      then (settleFullH M HSell LSell).totalMm - (settleFullL M HSell LSell s.slot).cachedMm
      else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImSell : LSell.rawBasis = hoRawXfer M LSell reqMode qty →
    (if (settleFullH M HSell LSell).totalIm ≥ (settleFullL M HSell LSell s.slot).cachedIm
      then (settleFullH M HSell LSell).totalIm - (settleFullL M HSell LSell s.slot).cachedIm
      else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsDebSell : SyncFits (debitedLeg (settleFullL M HSell LSell s.slot)
      (hoRawXfer M LSell reqMode qty))
    (hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty)
    (settleFullH M HSell LSell)
  clampOk : execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  sprPayBuy : execPrice ≠ 0 →
    ((reqMode = 2 ∧ execPrice > M.markPrice) ∨ (reqMode = 3 ∧ execPrice < M.markPrice)) →
    let M1 := settleFullM M HSell LSell
    let HBuy2 := lpSettleH kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HBuy2.capital.toNat
  sprRecvSell : execPrice ≠ 0 →
    ((reqMode = 2 ∧ execPrice > M.markPrice) ∨ (reqMode = 3 ∧ execPrice < M.markPrice)) →
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
    let HSell3 := reducedHdrAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty)
    HSell3.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  sprPaySell : execPrice ≠ 0 →
    ((reqMode = 2 ∧ execPrice < M.markPrice) ∨ (reqMode = 3 ∧ execPrice > M.markPrice)) →
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
    let HSell3 := reducedHdrAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty)
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HSell3.capital.toNat
  sprRecvBuy : execPrice ≠ 0 →
    ((reqMode = 2 ∧ execPrice < M.markPrice) ∨ (reqMode = 3 ∧ execPrice > M.markPrice)) →
    let M1 := settleFullM M HSell LSell
    let HBuy2 := lpSettleH kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
    HBuy2.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  feeNotBound : ceilMulDiv qty.toNat M.markPrice.toNat POS_SCALE.toNat < 2 ^ 64
  feeValBound : ceilMulDiv (ceilMulDiv qty.toNat M.markPrice.toNat POS_SCALE.toNat)
    M.tradeFeeBps.toNat BPS_DEN.toNat < 2 ^ 64
  feeOk : hoFeeVal qty M.markPrice M.tradeFeeBps > 0 →
    let fee := hoFeeVal qty M.markPrice M.tradeFeeBps
    let D2 := lpSettleD kind (settleFullD D M HSell LSell) (settleFullM M HSell LSell)
      HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
    let HBuy4 := hoSpreadBuyH
      (lpSettleH kind (settleFullM M HSell LSell) HBuy
        (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey)))
      reqMode qty execPrice M.markPrice
    fee.toNat ≤ HBuy4.capital.toNat ∧
    fee.toNat ≤ D2.totalCapital.toNat ∧
    M3.rewardAccrued.toNat + fee.toNat < 2 ^ 64 ∧
    D2.totalRewards.toNat + fee.toNat < 2 ^ 64
  cntBuy : kind ≠ .sameSide →
    (hoPostMktPreCred kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
      execPrice).activeLegs.toNat + 1 < 2 ^ 64
  rawBuyOvf :
    (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey)).rawBasis.toNat +
      (hoRawXfer M LSell reqMode qty).toNat < 2 ^ 64
  fitsCredBuy :
    let mk := readPubkey s mktKey
    let M5 := hoPostMktPreCred kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let M6 := hoCreditedMkt kind M5
    let LBuy2 := lpSettleL kind (settleFullM M HSell LSell) HBuy
      (lpAfterAlloc kind LBuy M.marketId mk) s.slot
    let HBuy5 := hoPostHdrBuyPreCred kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    SyncFits (hoCreditedLeg kind LBuy2 M5 reqMode (hoRawXfer M LSell reqMode qty)) M6 HBuy5
  freshNz : freshCtx ≠ 0
  multiGateBuy :
    let mk := readPubkey s mktKey
    let M6 := hoPostMkt kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let Hpost := hoPostHdrBuy kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    let Lpost := hoPostLegBuy kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    ∀ t : SvmState, Below s t (QuadWall d m pSell pBuy) →
      PortfolioHeader.read t pBuy = Hpost →
      Leg.read t (legPtrAt pBuy slotBuy) = Lpost →
      Market.read t m = M6 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotBuy →
        Leg.read t (legPtrAt pBuy j) = Leg.read s (legPtrAt pBuy j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pBuy freshCtx s.slot t
  multiGateSell : execPrice ≠ 0 → execPrice ≠ M.markPrice →
    hoSellerPaid reqMode execPrice M.markPrice = true →
    let mk := readPubkey s mktKey
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mk reqMode qty
    let M6 := hoPostMkt kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let Hpost := hoPostHdrSell kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    let Lpost := reducedLegAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty) s.slot
    ∀ t : SvmState, Below s t (QuadWall d m pSell pBuy) →
      PortfolioHeader.read t pSell = Hpost →
      Leg.read t (legPtrAt pSell slotSell) = Lpost →
      Market.read t m = M6 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotSell →
        Leg.read t (legPtrAt pSell j) = Leg.read s (legPtrAt pSell j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pSell freshCtx s.slot t

abbrev LpGrowMode23Hyps (kind : LpStartKind) (reqMode : UInt8) := LpGrowCoreHyps 960 kind reqMode

end Percolator.Verify.AbstractOp23LpGrowHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowHyps."
