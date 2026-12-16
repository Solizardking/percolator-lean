import Percolator.Verify.TypedOp23LpGrowHyps
import Percolator.Verify.TypedOp23LpGrowMatcher

/-!
Pre-CPI Core hypothesis bundle `LpGrowMatcherPreCoreHyps` for Op 23 `mode = 4` trades where the
taker closes/reduces Long (`takerIsLong = 0`, `hoMode = 2`) or Short (`takerIsLong ≠ 0`,
`hoMode = 3`) while the AMM LP opens from flat/unallocated (`kind = .unalloc | .flat`) OR grows an
existing same-side leg (`kind = .sameSide`), on post-ADL multi-leg markets with arbitrary unsettled
PnL. Uses Astra-safe non-vacuous stack bounds (`t.stackSp.toNat ≤ freshCtx.toNat`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowPreHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowHyps

/-- Hand-off `tradeCore` mode (`2` for close-Long, `3` for close-Short) selected by `tradeNettedCore`. -/
def lpGrowHoMode (takerIsLong : UInt8) : UInt8 :=
  if takerIsLong == 0 then 2 else 3

theorem lpGrowHoMode_valid (takerIsLong : UInt8) :
    lpGrowHoMode takerIsLong = 2 ∨ lpGrowHoMode takerIsLong = 3 := by
  unfold lpGrowHoMode
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Quote range established by compiled `OracleAmmMatcher` on a `mode = 4` LP-open/grow fill. -/
def LpGrowQuoteRange (M : Market) (maxQty limitPrice qty px : UInt64) (takerIsLong : UInt8) :
    Prop :=
  0 < qty.toNat ∧ qty.toNat ≤ maxQty.toNat ∧ 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
    offerLimitOk px limitPrice 4 takerIsLong ∧
    absDiffNat px.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat

/-- Pre-CPI Core data for a post-ADL, multi-leg, arbitrary-unsettled-PnL `mode = 4` trade where the
    taker reduces Long (`takerIsLong = 0`) or Short (`takerIsLong ≠ 0`) while the LP opens from
    flat/unallocated or grows the same side. Both `multiGateBuy` and `multiGateSell` enforce the
    strong non-vacuous stack bound `t.stackSp.toNat ≤ freshCtx.toNat`. -/
structure LpGrowMatcherPreCoreHyps (kind : LpStartKind)
    (d m pTaker pLp mktKey freshCtx ctx : Ptr)
    (maxQty limitPrice : UInt64) (takerIsLong : UInt8) (f : MatcherFront) (s : SvmState) where
  D : Dex
  M : Market
  HSell : PortfolioHeader
  HBuy : PortfolioHeader
  LSell : Leg
  LBuy : Leg
  slotSell : UInt64
  slotBuy : UInt64
  hiSell : slotSell.toNat < 8
  hiBuy : slotBuy.toNat < 8
  cSell : Ctx s s d m pTaker (legPtrAt pTaker slotSell) D M HSell LSell
  cBuy : Ctx s s d m pLp (legPtrAt pLp slotBuy) D M HBuy LBuy
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  oracleFresh : M.status = STATUS_ACTIVE →
    (if s.slot ≥ M.lastOracleSlot then s.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  findSell : findLegLoop pTaker M.marketId 0 s = .ok slotSell s
  mktKeySell : LSell.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  mktKeyDisjBuy : spansDisjoint mktKey 32 pLp PflOff.size
  actSell : LSell.active ≠ 0
  sideSell : LSell.side = hoTargetSide (lpGrowHoMode takerIsLong)
  lpAlloc : kind = .unalloc →
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt pLp j)).active = 0 ∨
      (Leg.read s (legPtrAt pLp j)).marketId ≠ M.marketId) ∧
    (∀ j : UInt64, j.toNat < slotBuy.toNat → (Leg.read s (legPtrAt pLp j)).active ≠ 0) ∧
    LBuy.active = 0
  lpHit : kind ≠ .unalloc →
    findLegLoop pLp M.marketId 0 s = .ok slotBuy s ∧ LBuy.market = readPubkey s mktKey ∧
    LBuy.active = 1
  lpSide : match kind with
    | .unalloc => True
    | .flat => LBuy.side = SIDE_FLAT
    | .sameSide => LBuy.side = hoTargetSide (lpGrowHoMode takerIsLong) ∧ 0 < LBuy.rawBasis.toNat
  oiPos : 0 < (hoOiSide M (lpGrowHoMode takerIsLong)).toNat
  adlOk : hoOiSide M (lpGrowHoMode takerIsLong) ≤ hoRawSide M (lpGrowHoMode takerIsLong)
  mktSell : LSell.rawBasis ≤ hoRawSide M (lpGrowHoMode takerIsLong)
  settleSell : SettleFits D M HSell LSell
  settleBuy : LpSettleFits kind (settleFullD D M HSell LSell) (settleFullM M HSell LSell)
    HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
  qtyLeCap : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    qty ≤ sideCapVal (hoOiSide M (lpGrowHoMode takerIsLong))
      (hoRawSide M (lpGrowHoMode takerIsLong)) LSell.rawBasis
  remPos : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    let reqMode := lpGrowHoMode takerIsLong
    LSell.rawBasis - hoRawXfer M LSell reqMode qty > 0 →
    0 < (legCloseCapVal (LSell.rawBasis - hoRawXfer M LSell reqMode qty)
      (hoOiSide M reqMode) (hoRawSide M reqMode)).toNat
  cntSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    LSell.rawBasis = hoRawXfer M LSell (lpGrowHoMode takerIsLong) qty →
    1 ≤ (lpSettleM kind (settleFullM M HSell LSell) HBuy
      (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))).activeLegs.toNat
  fullMmSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    LSell.rawBasis = hoRawXfer M LSell (lpGrowHoMode takerIsLong) qty →
    (if (settleFullH M HSell LSell).totalMm ≥ (settleFullL M HSell LSell s.slot).cachedMm
      then (settleFullH M HSell LSell).totalMm - (settleFullL M HSell LSell s.slot).cachedMm
      else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    LSell.rawBasis = hoRawXfer M LSell (lpGrowHoMode takerIsLong) qty →
    (if (settleFullH M HSell LSell).totalIm ≥ (settleFullL M HSell LSell s.slot).cachedIm
      then (settleFullH M HSell LSell).totalIm - (settleFullL M HSell LSell s.slot).cachedIm
      else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsDebSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    let reqMode := lpGrowHoMode takerIsLong
    SyncFits (debitedLeg (settleFullL M HSell LSell s.slot) (hoRawXfer M LSell reqMode qty))
      (hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty)
      (settleFullH M HSell LSell)
  sprBound : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  sprPayBuy : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execPrice ≠ 0 →
    let reqMode := lpGrowHoMode takerIsLong
    ((reqMode = 2 ∧ execPrice > M.markPrice) ∨ (reqMode = 3 ∧ execPrice < M.markPrice)) →
    let M1 := settleFullM M HSell LSell
    let HBuy2 := lpSettleH kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HBuy2.capital.toNat
  sprRecvSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execPrice ≠ 0 →
    let reqMode := lpGrowHoMode takerIsLong
    ((reqMode = 2 ∧ execPrice > M.markPrice) ∨ (reqMode = 3 ∧ execPrice < M.markPrice)) →
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
    let HSell3 := reducedHdrAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty)
    HSell3.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  sprPaySell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execPrice ≠ 0 →
    let reqMode := lpGrowHoMode takerIsLong
    ((reqMode = 2 ∧ execPrice < M.markPrice) ∨ (reqMode = 3 ∧ execPrice > M.markPrice)) →
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy (readPubkey s mktKey) reqMode qty
    let HSell3 := reducedHdrAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty)
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HSell3.capital.toNat
  sprRecvBuy : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execPrice ≠ 0 →
    let reqMode := lpGrowHoMode takerIsLong
    ((reqMode = 2 ∧ execPrice < M.markPrice) ∨ (reqMode = 3 ∧ execPrice > M.markPrice)) →
    let M1 := settleFullM M HSell LSell
    let HBuy2 := lpSettleH kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey))
    HBuy2.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  feeNotBound : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    ceilMulDiv qty.toNat M.markPrice.toNat POS_SCALE.toNat < 2 ^ 64
  feeValBound : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    ceilMulDiv (ceilMulDiv qty.toNat M.markPrice.toNat POS_SCALE.toNat)
      M.tradeFeeBps.toNat BPS_DEN.toNat < 2 ^ 64
  feeOk : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    hoFeeVal qty M.markPrice M.tradeFeeBps > 0 →
    let reqMode := lpGrowHoMode takerIsLong
    let fee := hoFeeVal qty M.markPrice M.tradeFeeBps
    let mk := readPubkey s mktKey
    let D2 := lpSettleD kind (settleFullD D M HSell LSell) (settleFullM M HSell LSell)
      HBuy (lpAfterAlloc kind LBuy M.marketId mk)
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mk reqMode qty
    let HBuy4 := hoSpreadBuyH
      (lpSettleH kind (settleFullM M HSell LSell) HBuy (lpAfterAlloc kind LBuy M.marketId mk))
      reqMode qty execPrice M.markPrice
    fee.toNat ≤ HBuy4.capital.toNat ∧ fee.toNat ≤ D2.totalCapital.toNat ∧
    M3.rewardAccrued.toNat + fee.toNat < 2 ^ 64 ∧ D2.totalRewards.toNat + fee.toNat < 2 ^ 64
  cntBuy : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    kind ≠ .sameSide →
    (hoPostMktPreCred kind M HSell HBuy LSell LBuy (readPubkey s mktKey)
      (lpGrowHoMode takerIsLong) qty execPrice).activeLegs.toNat + 1 < 2 ^ 64
  rawBuyOvf : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    (lpAfterAlloc kind LBuy M.marketId (readPubkey s mktKey)).rawBasis.toNat +
      (hoRawXfer M LSell (lpGrowHoMode takerIsLong) qty).toNat < 2 ^ 64
  fitsCredBuy : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    let reqMode := lpGrowHoMode takerIsLong
    let mk := readPubkey s mktKey
    let M5 := hoPostMktPreCred kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let M6 := hoCreditedMkt kind M5
    let LBuy2 := lpSettleL kind (settleFullM M HSell LSell) HBuy
      (lpAfterAlloc kind LBuy M.marketId mk) s.slot
    let HBuy5 := hoPostHdrBuyPreCred kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    SyncFits (hoCreditedLeg kind LBuy2 M5 reqMode (hoRawXfer M LSell reqMode qty)) M6 HBuy5
  multiGateBuy : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    let reqMode := lpGrowHoMode takerIsLong
    let mk := readPubkey s mktKey
    let M6 := hoPostMkt kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let Hpost := hoPostHdrBuy kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    let Lpost := hoPostLegBuy kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pTaker pLp x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ freshCtx.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pLp = Hpost → Leg.read t (legPtrAt pLp slotBuy) = Lpost →
      Market.read t m = M6 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotBuy →
        Leg.read t (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pLp freshCtx s.slot t
  multiGateSell : ∀ (qty execPrice : UInt64),
    LpGrowQuoteRange M maxQty limitPrice qty execPrice takerIsLong →
    execPrice ≠ 0 → execPrice ≠ M.markPrice →
    let reqMode := lpGrowHoMode takerIsLong
    hoSellerPaid reqMode execPrice M.markPrice = true →
    let mk := readPubkey s mktKey
    let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mk reqMode qty
    let M6 := hoPostMkt kind M HSell HBuy LSell LBuy mk reqMode qty execPrice
    let Hpost := hoPostHdrSell kind M HSell HBuy LSell LBuy mk reqMode qty execPrice s.slot
    let Lpost := reducedLegAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell s.slot) M3
      (hoRawXfer M LSell reqMode qty) s.slot
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pTaker pLp x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ freshCtx.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pTaker = Hpost → Leg.read t (legPtrAt pTaker slotSell) = Lpost →
      Market.read t m = M6 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotSell →
        Leg.read t (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pTaker freshCtx s.slot t
  arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat
  arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat
  arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat
  freshNz : freshCtx ≠ 0
  disjoint : ∀ x, QuadWall d m pTaker pLp x → ¬ inSpan ctx AmmOff.size x
  keyDisjoint : ∀ x, inSpan mktKey 32 x → ¬ inSpan ctx AmmOff.size x

end Percolator.Verify.TypedOp23LpGrowPreHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowPreHyps."
