import Percolator.Verify.TypedOp23OracleAmmQuote
import Percolator.Verify.TypedOp23SettledDispatchOffer

/-!
Pre-CPI Core data bundle (`SettledMatcherPreCoreHyps`) and tail bundle (`SettledMatcherTailReady`)
for post-ADL Op 23 reducing closes (`oi ≤ rawBasis`) WITHOUT `entryK = kSide` or `posPnl = 0`
assumptions, covering arbitrary unsettled gains/losses, both reducing modes (`mode ∈ {1, 4}`),
both taker directions, and any satisfied `limitPrice`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledOracleAmmHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23SettledMath

/-- Caller stack setup, offer decoding, and argument stores for a single-offer (`k = 1`) Oracle AMM
    reducing close with arbitrary unsettled PnL (`StackRoom sLoop 752`). -/
structure SettledMatcherTailReady (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  modeOk : offer.mode = 1 ∨ offer.mode = 4
  context : offer.mcData = f.mcData
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt)
    (offerLongPfl f.takerData f.lpData offer.mode offer.takerIsLong)
    (offerShortPfl f.takerData f.lpData offer.mode offer.takerIsLong)
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop 752
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat

/-- Pre-CPI Core data for a post-ADL reducing close (`oi ≤ rawBasis`) WITHOUT `entryK = kSide`
    or `posPnl = 0` assumptions (supports arbitrary unsettled gains/losses, including winning
    longs with `kLong > entryK` and non-zero pending `posPnl`). -/
structure SettledMatcherPreCoreHyps (d m pL pS mktKey freshCtx ctx : Ptr)
    (maxQty limitPrice : UInt64) (mode takerIsLong : UInt8) (f : MatcherFront) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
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
  adlL : 0 < M.oiLong.toNat ∧ M.oiLong ≤ M.rawBasisLong
  adlS : 0 < M.oiShort.toNat ∧ M.oiShort ≤ M.rawBasisShort
  mktL : LL.rawBasis ≤ M.rawBasisLong
  mktS : LS.rawBasis ≤ M.rawBasisShort
  leL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    qty ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis
  leS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    qty ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis
  remPosL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    0 < (LL.rawBasis - redL).toNat →
    0 < (legCloseCapVal (LL.rawBasis - redL) (M.oiLong - qty) (M.rawBasisLong - redL)).toNat
  remPosS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    0 < (LS.rawBasis - redS).toNat →
    0 < (legCloseCapVal (LS.rawBasis - redS) (M.oiShort - qty) (M.rawBasisShort - redS)).toNat
  cntL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty → 1 ≤ M.activeLegs.toNat
  cntS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    LS.rawBasis = redS → 1 ≤ (debitedMkt M LL redL).activeLegs.toNat
  settleL : SettleFits D M HL LL
  settleS : SettleFits (settleFullD D M HL LL) (settleFullM M HL LL) HS LS
  fullMmL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settleFullH M HL LL).totalMm ≥ (settleFullL M HL LL s.slot).cachedMm
      then (settleFullH M HL LL).totalMm - (settleFullL M HL LL s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settleFullH M HL LL).totalIm ≥ (settleFullL M HL LL s.slot).cachedIm
      then (settleFullH M HL LL).totalIm - (settleFullL M HL LL s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalMm ≥ (settleFullL M1 HS LS s.slot).cachedMm
      then (settleFullH M1 HS LS).totalMm - (settleFullL M1 HS LS s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalIm ≥ (settleFullL M1 HS LS s.slot).cachedIm
      then (settleFullH M1 HS LS).totalIm - (settleFullL M1 HS LS s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    SyncFits (debitedLeg (settleFullL M HL LL s.slot) redL)
      (debitedMkt (baseRedMktAdl (settleFullM (settleFullM M HL LL) HS LS) qty redL redS)
        (settleFullL M HL LL s.slot) redL)
      (settleFullH M HL LL)
  fitsRedS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M1 := settleFullM M HL LL
    SyncFits (debitedLeg (settleFullL M1 HS LS s.slot) redS)
      (postTradeMkt M HL HS LL LS qty) (settleFullH M1 HS LS)
  sprBound : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M1 := settleFullM M HL LL
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot)
        (postTradeMkt M HL HS LL LS qty) redS).capital.toNat
  recvL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot)
      (postTradeMkt M HL HS LL LS qty) redL).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot)
        (postTradeMkt M HL HS LL LS qty) redL).capital.toNat
  recvS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M1 := settleFullM M HL LL
    (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot)
      (postTradeMkt M HL HS LL LS qty) redS).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let M3 := postTradeMkt M HL HS LL LS qty
    let Hpost := postTradeHdrL M HL HS LL LS qty execPrice s.slot
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ freshCtx.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLegAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot) M3 redL s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M1 := settleFullM M HL LL
    let M3 := postTradeMkt M HL HS LL LS qty
    let Hpost := postTradeHdrS M HL HS LL LS qty execPrice s.slot
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ freshCtx.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLegAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot) M3 redS s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t
  arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat
  arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat
  arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat
  freshNz : freshCtx ≠ 0
  disjoint : ∀ x, QuadWall d m pL pS x → ¬ inSpan ctx AmmOff.size x
  keyDisjoint : ∀ x, inSpan mktKey 32 x → ¬ inSpan ctx AmmOff.size x

/-- Cast `SettledMatcherPreCoreHyps` across equal `pL`, `pS`, `mode`, `takerIsLong`. -/
theorem settledPre_cast {d m pL pS pL' pS' mktKey freshCtx ctx maxQty limitPrice : Ptr}
    {md md' tl tl' : UInt8} {f : MatcherFront} {s : SvmState}
    (hpL : pL = pL') (hpS : pS = pS') (hMd : md = md') (hTl : tl = tl')
    (pre : SettledMatcherPreCoreHyps d m pL' pS' mktKey freshCtx ctx maxQty limitPrice md' tl' f s) :
    ∃ h : SettledMatcherPreCoreHyps d m pL pS mktKey freshCtx ctx maxQty limitPrice md tl f s,
      h.D = pre.D ∧ h.M = pre.M ∧ h.HL = pre.HL ∧ h.HS = pre.HS ∧
      h.LL = pre.LL ∧ h.LS = pre.LS ∧ h.slotL = pre.slotL ∧ h.slotS = pre.slotS := by
  subst hpL
  subst hpS
  subst hMd
  subst hTl
  exact ⟨pre, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedOp23SettledOracleAmmHyps

#print axioms Percolator.Verify.TypedOp23SettledOracleAmmHyps.settledPre_cast
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledOracleAmmHyps."
