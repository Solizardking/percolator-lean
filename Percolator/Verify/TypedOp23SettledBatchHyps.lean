import Percolator.Verify.TypedOp23SettledBatchMktFrame

/-! Step-0-only hypothesis bundle (`BatchStep0Hyps f sLoop`) for multi-offer (`1 ≤ k ≤ 8`) Op 23
    reducing-close batches without `entryK = kSide`, `posPnl = 0`, or assumed `BatchStepReady`. -/
set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledBatchModel
open Percolator.Verify.TypedOp23SettledBatchMktFrame

/-- Static step-0 data for offer `i : Fin f.k.toNat` read solely from `sLoop`. -/
structure BatchStep0Offer (f : MatcherFront) (sLoop : SvmState) (i : Fin f.k.toNat) where
  o : MatcherOffer
  read0 : matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sLoop = .ok o sLoop
  count0 : o.k = f.k
  ctx0 : o.mcData = f.mcData
  mktArr0 : o.mktArr = f.mktArr
  modeOk : o.mode = 1 ∨ o.mode = 4
  argsAbove : sLoop.stackSp.toNat ≤ o.argsBuf.toNat
  argsBound : o.argsBuf.toNat + 40 ≤ f.ctxBuf.toNat
  freshCtx : Ptr
  freshRd0 : sLoop.readU64 (o.argsBuf + TradeArgs.freshCtxOff) = freshCtx
  freshNz : freshCtx ≠ 0
  freshAbove : o.argsBuf.toNat + 40 ≤ freshCtx.toNat
  freshHi : freshCtx.toNat + 40 ≤ f.ctxBuf.toNat
  pxRange0 : 0 < (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)).toNat ∧
    (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)).toNat ≤ MAX_PRICE.toNat
  fqRange0 : 0 < (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)).toNat ∧
    (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)).toNat ≤ o.maxQty.toNat
  limitOk0 : offerLimitOk (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)) o.limitPrice o.mode o.takerIsLong
  quad : QuadFrame f.dData (AccountView.dataPtr o.mkt) (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong)
    (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong)
  M0 : Market
  LL0 : Leg
  LS0 : Leg
  slotL : UInt64
  slotS : UInt64
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  mRd0 : Market.read sLoop (AccountView.dataPtr o.mkt) = M0
  lRd0 : Leg.read sLoop (legPtrAt (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong) slotL) = LL0
  sRd0 : Leg.read sLoop (legPtrAt (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong) slotS) = LS0
  findL0 : findLegLoop (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong) M0.marketId 0 sLoop = .ok slotL sLoop
  findS0 : findLegLoop (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong) M0.marketId 0 sLoop = .ok slotS sLoop
  statusOk : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN
  actL : LL0.active ≠ 0
  actS : LS0.active ≠ 0
  sideL : LL0.side = SIDE_LONG
  sideS : LS0.side = SIDE_SHORT
  oiLPos : 0 < M0.oiLong.toNat
  oiSPos : 0 < M0.oiShort.toNat
  adlL : M0.oiLong ≤ M0.rawBasisLong
  adlS : M0.oiShort ≤ M0.rawBasisShort
  mktL : LL0.rawBasis ≤ M0.rawBasisLong
  mktS : LS0.rawBasis ≤ M0.rawBasisShort
  leL : sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8) ≤
    sideCapVal M0.oiLong M0.rawBasisLong LL0.rawBasis
  leS : sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8) ≤
    sideCapVal M0.oiShort M0.rawBasisShort LS0.rawBasis
  remPosL :
    let fq := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)
    let redL := sideRedVal M0.oiLong M0.rawBasisLong LL0.rawBasis fq
    LL0.rawBasis - redL > 0 → 0 < (legCloseCapVal (LL0.rawBasis - redL) (M0.oiLong - fq) (M0.rawBasisLong - redL)).toNat
  remPosS :
    let fq := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)
    let redS := sideRedVal M0.oiShort M0.rawBasisShort LS0.rawBasis fq
    LS0.rawBasis - redS > 0 →
    0 < (legCloseCapVal (LS0.rawBasis - redS) (M0.oiShort - fq) (M0.rawBasisShort - redS)).toNat
  cntL : LL0.rawBasis = sideRedVal M0.oiLong M0.rawBasisLong LL0.rawBasis
    (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)) → 1 ≤ M0.activeLegs.toNat
  cntS :
    let fq := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)
    LS0.rawBasis = sideRedVal M0.oiShort M0.rawBasisShort LS0.rawBasis fq →
    1 ≤ (debitedMkt M0 LL0 (sideRedVal M0.oiLong M0.rawBasisLong LL0.rawBasis fq)).activeLegs.toNat
  mktKeyL0 : LL0.market = readPubkey sLoop (AccountView.keyPtr o.mkt)
  mktKeyS0 : LS0.market = readPubkey sLoop (AccountView.keyPtr o.mkt)
  mktKeyValid : SpanValid (AccountView.keyPtr o.mkt) 32
  mktKeyNotStack : ∀ x, inSpan (AccountView.keyPtr o.mkt) 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  ixValid : SpanValid (o.ixPtr + (2 + UInt64.ofNat i.val * 18)) 18
  ixNotStack : ∀ x, inSpan (o.ixPtr + (2 + UInt64.ofNat i.val * 18)) 18 x → STACK_MEM_HI.toNat ≤ x.toNat
  mcValid : SpanValid (f.mcData + 16 + UInt64.ofNat i.val * 16) 16
  mcNotStack : ∀ x, inSpan (f.mcData + 16 + UInt64.ofNat i.val * 16) 16 x → STACK_MEM_HI.toNat ≤ x.toNat
  clampOk : o.limitPrice = 0 →
    let px := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)
    px ≠ 0 → px ≠ M0.markPrice → M0.mmBps ≤ M0.imBps ∧
    floorMulDiv M0.markPrice.toNat (M0.imBps - M0.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat px.toNat M0.markPrice.toNat ≤ coreMaxSlipNat M0.markPrice.toNat M0.imBps.toNat M0.mmBps.toNat
  sprBound : execSpreadNat (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)).toNat
    (sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)).toNat M0.markPrice.toNat < 2 ^ 64

def BatchStep0Offer.px0 {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (_ : BatchStep0Offer f sLoop i) : UInt64 := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16)
def BatchStep0Offer.fq0 {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (_ : BatchStep0Offer f sLoop i) : UInt64 := sLoop.readU64 (f.mcData + 16 + UInt64.ofNat i.val * 16 + 8)
def BatchStep0Offer.takerSlot {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (O : BatchStep0Offer f sLoop i) : UInt64 := if offerTakerBuys O.o.mode O.o.takerIsLong then O.slotS else O.slotL
def BatchStep0Offer.lpSlot {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (O : BatchStep0Offer f sLoop i) : UInt64 := if offerTakerBuys O.o.mode O.o.takerIsLong then O.slotL else O.slotS
def BatchStep0Offer.toFold {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (O : BatchStep0Offer f sLoop i) : BatchFoldOffer := ⟨O.M0, O.LL0, O.LS0, O.o.mode, O.o.takerIsLong, O.fq0, O.px0⟩

private abbrev satSub (a b : UInt64) : UInt64 := if a ≥ b then a - b else 0

/-- Pure step-0 batch invariants (`1 ≤ k ≤ 8`), deriving every intermediate step constructively. -/
structure BatchStep0Hyps (f : MatcherFront) (sLoop : SvmState) where
  hkPos : 1 ≤ f.k.toNat
  hkMax : f.k.toNat ≤ 8
  room0 : StackRoom sLoop (752 * f.k.toNat)
  align0 : sLoop.stackSp.toNat % 8 = 0
  ctxAbove : sLoop.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat
  kInit : sLoop.readU64 (f.ctxBuf + 24) = f.k
  mktArrAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat
  mktArrHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat
  D0 : Dex
  Ht0 : PortfolioHeader
  Hlp0 : PortfolioHeader
  dRd0 : Dex.read sLoop f.dData = D0
  htRd0 : PortfolioHeader.read sLoop f.takerData = Ht0
  hlpRd0 : PortfolioHeader.read sLoop f.lpData = Hlp0
  off : (i : Fin f.k.toNat) → BatchStep0Offer f sLoop i
  mktDisj : ∀ i j : Fin f.k.toNat, i ≠ j →
    spansDisjoint (AccountView.dataPtr (off i).o.mkt) MktOff.size (AccountView.dataPtr (off j).o.mkt) MktOff.size
  midDisj : ∀ i j : Fin f.k.toNat, i ≠ j → (off i).M0.marketId ≠ (off j).M0.marketId
  slotDisjTaker : ∀ i j : Fin f.k.toNat, i ≠ j → (off i).takerSlot ≠ (off j).takerSlot
  slotDisjLp : ∀ i j : Fin f.k.toNat, i ≠ j → (off i).lpSlot ≠ (off j).lpSlot
  ixNotWall : ∀ i : Fin f.k.toNat, ∀ x, inSpan ((off i).o.ixPtr + (2 + UInt64.ofNat i.val * 18)) 18 x →
    ¬ BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (off r).o.mkt) x
  mcNotWall : ∀ i : Fin f.k.toNat, ∀ x, inSpan (f.mcData + 16 + UInt64.ofNat i.val * 16) 16 x →
    ¬ BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (off r).o.mkt) x
  mktKeyNotWall : ∀ i : Fin f.k.toNat, ∀ x, inSpan (AccountView.keyPtr (off i).o.mkt) 32 x →
    ¬ BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (off r).o.mkt) x
  settleL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    SettleFits st.1 (off i).M0 (batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong) (off i).LL0
  settleS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    SettleFits (settleFullD st.1 (off i).M0 HL (off i).LL0) (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0
  fullMmL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let O := off i
    O.LL0.rawBasis = sideRedVal O.M0.oiLong O.M0.rawBasisLong O.LL0.rawBasis O.fq0 →
    (satSub (settleFullH O.M0 HL O.LL0).totalMm
      (settleFullL O.M0 HL O.LL0 sLoop.slot).cachedMm).toNat + O.M0.minMm.toNat < 2 ^ 64
  fullImL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let O := off i
    O.LL0.rawBasis = sideRedVal O.M0.oiLong O.M0.rawBasisLong O.LL0.rawBasis O.fq0 →
    (satSub (settleFullH O.M0 HL O.LL0).totalIm
      (settleFullL O.M0 HL O.LL0 sLoop.slot).cachedIm).toNat + O.M0.minMm.toNat < 2 ^ 64
  fullMmS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let M1 := settleFullM (off i).M0 (batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong) (off i).LL0
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).LS0.rawBasis = sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0 →
    (satSub (settleFullH M1 HS (off i).LS0).totalMm
      (settleFullL M1 HS (off i).LS0 sLoop.slot).cachedMm).toNat + (off i).M0.minMm.toNat < 2 ^ 64
  fullImS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let M1 := settleFullM (off i).M0 (batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong) (off i).LL0
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).LS0.rawBasis = sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0 →
    (satSub (settleFullH M1 HS (off i).LS0).totalIm
      (settleFullL M1 HS (off i).LS0 sLoop.slot).cachedIm).toNat + (off i).M0.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let redL := sideRedVal (off i).M0.oiLong (off i).M0.rawBasisLong (off i).LL0.rawBasis (off i).fq0
    let redS := sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0
    SyncFits (debitedLeg (settleFullL (off i).M0 HL (off i).LL0 sLoop.slot) redL)
      (debitedMkt (baseRedMktAdl (settleFullM (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0)
        (off i).fq0 redL redS) (settleFullL (off i).M0 HL (off i).LL0 sLoop.slot) redL)
      (settleFullH (off i).M0 HL (off i).LL0)
  fitsRedS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let M1 := settleFullM (off i).M0 HL (off i).LL0
    SyncFits (debitedLeg (settleFullL M1 HS (off i).LS0 sLoop.slot)
      (sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0))
      (postTradeMkt (off i).M0 HL HS (off i).LL0 (off i).LS0 (off i).fq0) (settleFullH M1 HS (off i).LS0)
  payS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).px0 ≠ 0 → (off i).px0 > (off i).M0.markPrice →
    execSpreadNat (off i).fq0.toNat (off i).px0.toNat (off i).M0.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0)
        (settleFullL (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0 sLoop.slot)
        (postTradeMkt (off i).M0 HL HS (off i).LL0 (off i).LS0 (off i).fq0)
        (sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0)).capital.toNat
  recvL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).px0 ≠ 0 → (off i).px0 > (off i).M0.markPrice →
    (reducedHdrAdl (settleFullH (off i).M0 HL (off i).LL0) (settleFullL (off i).M0 HL (off i).LL0 sLoop.slot)
      (postTradeMkt (off i).M0 HL HS (off i).LL0 (off i).LS0 (off i).fq0)
      (sideRedVal (off i).M0.oiLong (off i).M0.rawBasisLong (off i).LL0.rawBasis (off i).fq0)).capital.toNat +
      execSpreadNat (off i).fq0.toNat (off i).px0.toNat (off i).M0.markPrice.toNat < 2 ^ 64
  payL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).px0 ≠ 0 → (off i).px0 < (off i).M0.markPrice →
    execSpreadNat (off i).fq0.toNat (off i).px0.toNat (off i).M0.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH (off i).M0 HL (off i).LL0) (settleFullL (off i).M0 HL (off i).LL0 sLoop.slot)
        (postTradeMkt (off i).M0 HL HS (off i).LL0 (off i).LS0 (off i).fq0)
        (sideRedVal (off i).M0.oiLong (off i).M0.rawBasisLong (off i).LL0.rawBasis (off i).fq0)).capital.toNat
  recvS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let HL := batchHdrL st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 (off i).o.mode (off i).o.takerIsLong
    (off i).px0 ≠ 0 → (off i).px0 < (off i).M0.markPrice →
    (reducedHdrAdl (settleFullH (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0)
      (settleFullL (settleFullM (off i).M0 HL (off i).LL0) HS (off i).LS0 sLoop.slot)
      (postTradeMkt (off i).M0 HL HS (off i).LL0 (off i).LS0 (off i).fq0)
      (sideRedVal (off i).M0.oiShort (off i).M0.rawBasisShort (off i).LS0.rawBasis (off i).fq0)).capital.toNat +
      execSpreadNat (off i).fq0.toNat (off i).px0.toNat (off i).M0.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let O := off i
    let HL := batchHdrL st.2.1 st.2.2 O.o.mode O.o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 O.o.mode O.o.takerIsLong
    let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let M3 := postTradeMkt O.M0 HL HS O.LL0 O.LS0 O.fq0
    let Hpost := postTradeHdrL O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot
    O.px0 ≠ 0 → O.px0 < O.M0.markPrice → ∀ t : SvmState,
    t.stackSp.toNat ≤ O.freshCtx.toNat →
    (∀ c : UInt64, c.toNat + 8 ≤ 40 → t.readU64 (O.freshCtx + c) = sLoop.readU64 (O.freshCtx + c)) →
    MemBelowBoundOr f.ctxBuf.toNat sLoop t
      (BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (off r).o.mkt)) →
    PortfolioHeader.read t pL = Hpost →
    Leg.read t (legPtrAt pL O.slotL) = reducedLegAdl (settleFullH O.M0 HL O.LL0)
      (settleFullL O.M0 HL O.LL0 sLoop.slot) M3
      (sideRedVal O.M0.oiLong O.M0.rawBasisLong O.LL0.rawBasis O.fq0) sLoop.slot →
    Market.read t (AccountView.dataPtr O.o.mkt) = M3 →
    BatchOtherMkts sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) (fun r => AccountView.dataPtr (off r).o.mkt) i t →
    (∀ r : Fin f.k.toNat, r.val < i.val →
      Leg.read t (legPtrAt pL (if offerTakerBuys O.o.mode O.o.takerIsLong then (off r).lpSlot else (off r).takerSlot)) =
        if offerTakerBuys O.o.mode O.o.takerIsLong then
          batchPostLpLeg sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) r
        else batchPostTakerLeg sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) r) →
    (∀ j : UInt64, j.toNat < 8 →
      (∀ r : Fin f.k.toNat, r.val ≤ i.val →
        (if offerTakerBuys O.o.mode O.o.takerIsLong then (off r).lpSlot else (off r).takerSlot) ≠ j) →
      Leg.read t (legPtrAt pL j) = Leg.read sLoop (legPtrAt pL j)) →
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
    Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
    LockedPortfolio pL O.freshCtx sLoop.slot t
  multiGateS : ∀ i : Fin f.k.toNat,
    let st := batchFold sLoop.slot D0 Ht0 Hlp0 (fun r => (off r).toFold) i.val (Nat.le_of_lt i.isLt)
    let O := off i
    let HL := batchHdrL st.2.1 st.2.2 O.o.mode O.o.takerIsLong
    let HS := batchHdrS st.2.1 st.2.2 O.o.mode O.o.takerIsLong
    let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let M1 := settleFullM O.M0 HL O.LL0
    let M3 := postTradeMkt O.M0 HL HS O.LL0 O.LS0 O.fq0
    let Hpost := postTradeHdrS O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot
    O.px0 ≠ 0 → O.px0 > O.M0.markPrice → ∀ t : SvmState,
    t.stackSp.toNat ≤ O.freshCtx.toNat →
    (∀ c : UInt64, c.toNat + 8 ≤ 40 → t.readU64 (O.freshCtx + c) = sLoop.readU64 (O.freshCtx + c)) →
    MemBelowBoundOr f.ctxBuf.toNat sLoop t
      (BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (off r).o.mkt)) →
    PortfolioHeader.read t pS = Hpost →
    Leg.read t (legPtrAt pS O.slotS) = reducedLegAdl (settleFullH M1 HS O.LS0)
      (settleFullL M1 HS O.LS0 sLoop.slot) M3
      (sideRedVal O.M0.oiShort O.M0.rawBasisShort O.LS0.rawBasis O.fq0) sLoop.slot →
    Market.read t (AccountView.dataPtr O.o.mkt) = M3 →
    BatchOtherMkts sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) (fun r => AccountView.dataPtr (off r).o.mkt) i t →
    (∀ r : Fin f.k.toNat, r.val < i.val →
      Leg.read t (legPtrAt pS (if offerTakerBuys O.o.mode O.o.takerIsLong then (off r).takerSlot else (off r).lpSlot)) =
        if offerTakerBuys O.o.mode O.o.takerIsLong then
          batchPostTakerLeg sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) r
        else batchPostLpLeg sLoop.slot D0 Ht0 Hlp0 (fun q => (off q).toFold) r) →
    (∀ j : UInt64, j.toNat < 8 →
      (∀ r : Fin f.k.toNat, r.val ≤ i.val →
        (if offerTakerBuys O.o.mode O.o.takerIsLong then (off r).takerSlot else (off r).lpSlot) ≠ j) →
      Leg.read t (legPtrAt pS j) = Leg.read sLoop (legPtrAt pS j)) →
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
    Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
    LockedPortfolio pS O.freshCtx sLoop.slot t

end Percolator.Verify.TypedOp23SettledBatchHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchHyps."
