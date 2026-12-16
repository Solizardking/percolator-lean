import Percolator.Verify.TypedOp23SettledRefresh
import Percolator.Verify.TypedAdlTradeHyps

/-!
General post-ADL (`oi ≤ rawBasis`), multi-leg reducing-close hypothesis bundle (`SettledMultiHyps`)
and exact money/PnL/spread outcome (`SettledTradeOutcome`) WITHOUT `entryK = kSide` or `posPnl = 0`
restrictions. Covers arbitrary unsettled gains (`kSide > entryK`), losses (`entryK > kSide`),
and pending `posPnl ≥ 0` on both legs.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledHyps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledDeltas

/-- Complete post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg reducing-close hypotheses
    for `tradeCore` (`mode = 1`) and `tradeNettedCore` (`mode = 4`) allowing arbitrary unsettled
    gains or losses (`entryK ≠ kSideOf`, `posPnl ≥ 0`) on BOTH legs. -/
structure SettledMultiHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr)
    (s : SvmState) where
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
  room : StackRoom s needRoom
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
  oiLPos : 0 < M.oiLong.toNat
  oiSPos : 0 < M.oiShort.toNat
  adlL : M.oiLong ≤ M.rawBasisLong
  adlS : M.oiShort ≤ M.rawBasisShort
  mktL : LL.rawBasis ≤ M.rawBasisLong
  mktS : LS.rawBasis ≤ M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis
  leS : qty ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis
  remPosL : LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty > 0 →
    0 < (legCloseCapVal (LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
      (M.oiLong - qty) (M.rawBasisLong - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).toNat
  remPosS : LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty > 0 →
    0 < (legCloseCapVal (LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)
      (M.oiShort - qty) (M.rawBasisShort - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).toNat
  cntL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    1 ≤ (debitedMkt M LL (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).activeLegs.toNat
  settleL : SettleFits D M HL LL
  settleS : SettleFits (settleFullD D M HL LL) (settleFullM M HL LL) HS LS
  fullMmL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settleFullH M HL LL).totalMm ≥ (settleFullL M HL LL s.slot).cachedMm
      then (settleFullH M HL LL).totalMm - (settleFullL M HL LL s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settleFullH M HL LL).totalIm ≥ (settleFullL M HL LL s.slot).cachedIm
      then (settleFullH M HL LL).totalIm - (settleFullL M HL LL s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalMm ≥ (settleFullL M1 HS LS s.slot).cachedMm
      then (settleFullH M1 HS LS).totalMm - (settleFullL M1 HS LS s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalIm ≥ (settleFullL M1 HS LS s.slot).cachedIm
      then (settleFullH M1 HS LS).totalIm - (settleFullL M1 HS LS s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settleFullL M HL LL s.slot)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
    (debitedMkt (baseRedMktAdl (settleFullM (settleFullM M HL LL) HS LS) qty
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
      (settleFullL M HL LL s.slot) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
    (settleFullH M HL LL)
  fitsRedS : SyncFits (debitedLeg (settleFullL (settleFullM M HL LL) HS LS s.slot)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
    (postTradeMkt M HL HS LL LS qty) (settleFullH (settleFullM M HL LL) HS LS)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    let M1 := settleFullM M HL LL
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot)
        (postTradeMkt M HL HS LL LS qty)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot)
      (postTradeMkt M HL HS LL LS qty)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot)
        (postTradeMkt M HL HS LL LS qty)
        (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    let M1 := settleFullM M HL LL
    (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot)
      (postTradeMkt M HL HS LL LS qty)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  multiGateL : execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let M3 := postTradeMkt M HL HS LL LS qty
    let Hpost := postTradeHdrL M HL HS LL LS qty execPrice s.slot
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLegAdl (settleFullH M HL LL) (settleFullL M HL LL s.slot) M3 redL s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : execPrice ≠ 0 → execPrice > M.markPrice →
    let M1 := settleFullM M HL LL
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := postTradeMkt M HL HS LL LS qty
    let Hpost := postTradeHdrS M HL HS LL LS qty execPrice s.slot
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLegAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS s.slot) M3 redS s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t

abbrev SettledMultiMode1Hyps := SettledMultiHyps 688 1
abbrev SettledMultiNettedHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  SettledMultiHyps 752 4 d m pSeller pBuyer args s

/-- Exact money, `posPnl`, exec-price spread, market, and leg post-state outcome for a single
    reducing close (`mode = 1` or `mode = 4`, 0 trade fee) across BOTH Long (`pL`) and Short (`pS`). -/
def SettledTradeOutcome (d m pL pS : Ptr) (qty execPrice curSlot : UInt64)
    (D : Dex) (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg) (slotL slotS : UInt64)
    (sPost : SvmState) : Prop :=
  let M1 := settleFullM M HL LL
  let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
  let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
  Dex.read sPost d = postTradeDex D M HL HS LL LS ∧
  Market.read sPost m = postTradeMkt M HL HS LL LS qty ∧
  PortfolioHeader.read sPost pL = postTradeHdrL M HL HS LL LS qty execPrice curSlot ∧
  PortfolioHeader.read sPost pS = postTradeHdrS M HL HS LL LS qty execPrice curSlot ∧
  Leg.read sPost (legPtrAt pL slotL) = postTradeLegL M HL HS LL LS qty curSlot ∧
  Leg.read sPost (legPtrAt pS slotS) = postTradeLegS M HL HS LL LS qty curSlot ∧
  (Leg.read sPost (legPtrAt pL slotL)).posPnl = realizeRemPnl (settleMidM M HL LL) (settleMidPnl LL M) ∧
  (PortfolioHeader.read sPost pL).capital.toNat + (Leg.read sPost (legPtrAt pL slotL)).lockedMm.toNat +
    (settleFdOf LL M HL).toNat + (settleLdOf LL M HL).toNat + spreadPayLong qty execPrice M.markPrice =
    HL.capital.toNat + LL.lockedMm.toNat +
    (realizePaid (settleMidM M HL LL) (settleMidPnl LL M)).toNat + spreadRecvLong qty execPrice M.markPrice ∧
  (PortfolioHeader.read sPost pL).capital.toNat + (PortfolioHeader.read sPost pL).totalLockedMm.toNat +
    (Leg.read sPost (legPtrAt pL slotL)).posPnl.toNat + (settleLossOf LL M).toNat +
    spreadPayLong qty execPrice M.markPrice =
    HL.capital.toNat + HL.totalLockedMm.toNat + LL.posPnl.toNat +
    (settleGainOf LL M).toNat + spreadRecvLong qty execPrice M.markPrice ∧
  (Leg.read sPost (legPtrAt pS slotS)).posPnl = realizeRemPnl (settleMidM M1 HS LS) (settleMidPnl LS M1) ∧
  (PortfolioHeader.read sPost pS).capital.toNat + (Leg.read sPost (legPtrAt pS slotS)).lockedMm.toNat +
    (settleFdOf LS M1 HS).toNat + (settleLdOf LS M1 HS).toNat + spreadPayShort qty execPrice M.markPrice =
    HS.capital.toNat + LS.lockedMm.toNat +
    (realizePaid (settleMidM M1 HS LS) (settleMidPnl LS M1)).toNat + spreadRecvShort qty execPrice M.markPrice ∧
  (PortfolioHeader.read sPost pS).capital.toNat + (PortfolioHeader.read sPost pS).totalLockedMm.toNat +
    (Leg.read sPost (legPtrAt pS slotS)).posPnl.toNat + (settleLossOf LS M1).toNat +
    spreadPayShort qty execPrice M.markPrice =
    HS.capital.toNat + HS.totalLockedMm.toNat + LS.posPnl.toNat +
    (settleGainOf LS M1).toNat + spreadRecvShort qty execPrice M.markPrice ∧
  (redL = LL.rawBasis → (Leg.read sPost (legPtrAt pL slotL)).rawBasis = 0 ∧
    (Leg.read sPost (legPtrAt pL slotL)).side = SIDE_FLAT) ∧
  (redL < LL.rawBasis → (Leg.read sPost (legPtrAt pL slotL)).rawBasis = LL.rawBasis - redL) ∧
  (redS = LS.rawBasis → (Leg.read sPost (legPtrAt pS slotS)).rawBasis = 0 ∧
    (Leg.read sPost (legPtrAt pS slotS)).side = SIDE_FLAT) ∧
  (redS < LS.rawBasis → (Leg.read sPost (legPtrAt pS slotS)).rawBasis = LS.rawBasis - redS)

end Percolator.Verify.TypedOp23SettledHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledHyps."
