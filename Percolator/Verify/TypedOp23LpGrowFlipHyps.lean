import Percolator.Verify.TypedOp23LpGrowFlipAux

/-!
Hypothesis bundles for Case C (`tradeNettedCore` `mode = 4` Atomic LP Flip across zero):
- `LpFlipCloseLongHyps`: Taker closes Long (`closeS ≥ qty`), LP holds smaller Short (`0 < closeB < qty`)
- `LpFlipCloseShortHyps`: Taker closes Short (`closeB ≥ qty`), LP holds smaller Long (`0 < closeS < qty`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipHyps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowHyps

/-- Case C hypotheses (`tradeNettedCore` `mode = 4` LP Flip: Taker closes Long, LP flips Short → Long). -/
structure LpFlipCloseLongHyps (d m pTaker pLp args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HTaker : PortfolioHeader
  HLp : PortfolioHeader
  LTaker : Leg
  LLp : Leg
  slotTaker : UInt64
  slotLp : UInt64
  slotLp2 : UInt64
  mktKey : Ptr
  allowWide : UInt8
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  hiTaker : slotTaker.toNat < 8
  hiLp : slotLp.toNat < 8
  hiLp2 : slotLp2.toNat < 8
  room : StackRoom s 1760
  align : s.stackSp.toNat % 8 = 0
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cTaker : Ctx s s d m pTaker (legPtrAt pTaker slotTaker) D M HTaker LTaker
  cLp : Ctx s s d m pLp (legPtrAt pLp slotLp) D M HLp LLp
  findTaker : findLegLoop pTaker M.marketId 0 s = .ok slotTaker s
  findLp : findLegLoop pLp M.marketId 0 s = .ok slotLp s
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  mktKeyDisj : ∀ x, inSpan mktKey 32 x → ¬ QuadWall d m pTaker pLp x
  actTaker : LTaker.active ≠ 0
  actLp : LLp.active ≠ 0
  midTaker : LTaker.marketId = M.marketId
  midLp : LLp.marketId = M.marketId
  sideTaker : LTaker.side = SIDE_LONG
  sideLp : LLp.side = SIDE_SHORT
  oiLPos : 0 < M.oiLong.toNat
  oiSPos : 0 < M.oiShort.toNat
  adlL : M.oiLong ≤ M.rawBasisLong
  adlS : M.oiShort ≤ M.rawBasisShort
  mktTaker : LTaker.rawBasis ≤ M.rawBasisLong
  mktLp : LLp.rawBasis ≤ M.rawBasisShort
  cBothPos : 0 < (sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis).toNat
  cBothLtQty : sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis < qty
  qtyLeCapTaker : qty ≤ sideCapVal M.oiLong M.rawBasisLong LTaker.rawBasis
  rem1LeCapMid :
    let cBoth := sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis
    let redL := sideRedVal M.oiLong M.rawBasisLong LTaker.rawBasis cBoth
    let Mmid := postTradeMkt M HTaker HLp LTaker LLp cBoth
    qty - cBoth ≤ sideCapVal Mmid.oiLong Mmid.rawBasisLong (LTaker.rawBasis - redL)
  prevTaker : ∀ j : UInt64, j.toNat < slotTaker.toNat →
    (Leg.read s (legPtrAt pTaker j)).active = 0 ∨ (Leg.read s (legPtrAt pTaker j)).marketId ≠ M.marketId
  prevLp : ∀ j : UInt64, j.toNat < slotLp.toNat →
    (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ M.marketId
  noOtherLp : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
    (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ M.marketId
  step1 : ∀ (s7 : SvmState) (subArgs : Ptr),
    MemStackOr s s7 (fun _ => False) → Below s s7 (fun _ => False) →
    s7.slot = s.slot → s7.stackSp.toNat % 8 = 0 → StackRoom s7 688 →
    s7.readU8 (subArgs + TradeArgs.modeOff) = 1 →
    s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide →
    s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey →
    s7.readU64 (subArgs + TradeArgs.qtyOff) = sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis →
    s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice →
    s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx →
    ∃ H1 : SettledMultiMode1Hyps d m pTaker pLp subArgs s7,
      H1.D = D ∧ H1.M = M ∧ H1.HL = HTaker ∧ H1.HS = HLp ∧ H1.LL = LTaker ∧ H1.LS = LLp ∧
      H1.slotL = slotTaker ∧ H1.slotS = slotLp ∧
      H1.qty = sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis ∧ H1.execPrice = execPrice
  step2 : ∀ (sMid s6 : SvmState) (subArgs : Ptr),
    let cBoth := sideCapVal M.oiShort M.rawBasisShort LLp.rawBasis
    let kind2 : LpStartKind :=
      if LLp.active ≠ 0 ∧ sideRedVal M.oiShort M.rawBasisShort LLp.rawBasis cBoth = LLp.rawBasis ∧
        (settleFullL (settleFullM M HTaker LTaker) HLp LLp s.slot).posPnl = 0
      then .unalloc else .flat
    SettledTradeOutcome d m pTaker pLp cBoth execPrice s.slot D M HTaker HLp LTaker LLp
      slotTaker slotLp sMid →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotTaker →
      Leg.read sMid (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) →
    MemStackOr s sMid (QuadWall d m pTaker pLp) → Below s sMid (QuadWall d m pTaker pLp) →
    MemStackOr sMid s6 (fun _ => False) → Below s s6 (QuadWall d m pTaker pLp) →
    s6.slot = s.slot → s6.stackSp.toNat % 8 = 0 → StackRoom s6 960 →
    s6.readU8 (subArgs + TradeArgs.modeOff) = 2 →
    s6.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey →
    s6.readU64 (subArgs + TradeArgs.qtyOff) = qty - cBoth →
    s6.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice →
    s6.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx →
    ∃ H2 : LpGrowMode23Hyps kind2 2 d m pTaker pLp subArgs s6,
      H2.D = Dex.read sMid d ∧ H2.M = Market.read sMid m ∧
      H2.HSell = PortfolioHeader.read sMid pTaker ∧ H2.HBuy = PortfolioHeader.read sMid pLp ∧
      H2.LSell = Leg.read sMid (legPtrAt pTaker slotTaker) ∧
      H2.LBuy = Leg.read sMid (legPtrAt pLp slotLp2) ∧
      H2.slotSell = slotTaker ∧ H2.slotBuy = slotLp2 ∧
      H2.mktKey = mktKey ∧ H2.qty = qty - cBoth ∧ H2.execPrice = execPrice

/-- Case C hypotheses (`tradeNettedCore` `mode = 4` LP Flip: Taker closes Short, LP flips Long → Short). -/
structure LpFlipCloseShortHyps (d m pTaker pLp args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HTaker : PortfolioHeader
  HLp : PortfolioHeader
  LTaker : Leg
  LLp : Leg
  slotTaker : UInt64
  slotLp : UInt64
  slotLp2 : UInt64
  mktKey : Ptr
  allowWide : UInt8
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  hiTaker : slotTaker.toNat < 8
  hiLp : slotLp.toNat < 8
  hiLp2 : slotLp2.toNat < 8
  room : StackRoom s 1760
  align : s.stackSp.toNat % 8 = 0
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cTaker : Ctx s s d m pTaker (legPtrAt pTaker slotTaker) D M HTaker LTaker
  cLp : Ctx s s d m pLp (legPtrAt pLp slotLp) D M HLp LLp
  findTaker : findLegLoop pTaker M.marketId 0 s = .ok slotTaker s
  findLp : findLegLoop pLp M.marketId 0 s = .ok slotLp s
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  mktKeyDisj : ∀ x, inSpan mktKey 32 x → ¬ QuadWall d m pTaker pLp x
  actTaker : LTaker.active ≠ 0
  actLp : LLp.active ≠ 0
  midTaker : LTaker.marketId = M.marketId
  midLp : LLp.marketId = M.marketId
  sideTaker : LTaker.side = SIDE_SHORT
  sideLp : LLp.side = SIDE_LONG
  oiLPos : 0 < M.oiLong.toNat
  oiSPos : 0 < M.oiShort.toNat
  adlL : M.oiLong ≤ M.rawBasisLong
  adlS : M.oiShort ≤ M.rawBasisShort
  mktTaker : LTaker.rawBasis ≤ M.rawBasisShort
  mktLp : LLp.rawBasis ≤ M.rawBasisLong
  cBothPos : 0 < (sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis).toNat
  cBothLtQty : sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis < qty
  qtyLeCapTaker : qty ≤ sideCapVal M.oiShort M.rawBasisShort LTaker.rawBasis
  rem1LeCapMid :
    let cBoth := sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis
    let redS := sideRedVal M.oiShort M.rawBasisShort LTaker.rawBasis cBoth
    let Mmid := postTradeMkt M HLp HTaker LLp LTaker cBoth
    qty - cBoth ≤ sideCapVal Mmid.oiShort Mmid.rawBasisShort (LTaker.rawBasis - redS)
  prevTaker : ∀ j : UInt64, j.toNat < slotTaker.toNat →
    (Leg.read s (legPtrAt pTaker j)).active = 0 ∨ (Leg.read s (legPtrAt pTaker j)).marketId ≠ M.marketId
  prevLp : ∀ j : UInt64, j.toNat < slotLp.toNat →
    (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ M.marketId
  noOtherLp : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
    (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ M.marketId
  step1 : ∀ (s7 : SvmState) (subArgs : Ptr),
    MemStackOr s s7 (fun _ => False) → Below s s7 (fun _ => False) →
    s7.slot = s.slot → s7.stackSp.toNat % 8 = 0 → StackRoom s7 688 →
    s7.readU8 (subArgs + TradeArgs.modeOff) = 1 →
    s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide →
    s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey →
    s7.readU64 (subArgs + TradeArgs.qtyOff) = sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis →
    s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice →
    s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx →
    ∃ H1 : SettledMultiMode1Hyps d m pLp pTaker subArgs s7,
      H1.D = D ∧ H1.M = M ∧ H1.HL = HLp ∧ H1.HS = HTaker ∧ H1.LL = LLp ∧ H1.LS = LTaker ∧
      H1.slotL = slotLp ∧ H1.slotS = slotTaker ∧
      H1.qty = sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis ∧ H1.execPrice = execPrice
  step2 : ∀ (sMid s6 : SvmState) (subArgs : Ptr),
    let cBoth := sideCapVal M.oiLong M.rawBasisLong LLp.rawBasis
    let kind2 : LpStartKind :=
      if LLp.active ≠ 0 ∧ sideRedVal M.oiLong M.rawBasisLong LLp.rawBasis cBoth = LLp.rawBasis ∧
        (settleFullL M HLp LLp s.slot).posPnl = 0
      then .unalloc else .flat
    SettledTradeOutcome d m pLp pTaker cBoth execPrice s.slot D M HLp HTaker LLp LTaker
      slotLp slotTaker sMid →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotTaker →
      Leg.read sMid (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) →
    MemStackOr s sMid (QuadWall d m pTaker pLp) → Below s sMid (QuadWall d m pTaker pLp) →
    MemStackOr sMid s6 (fun _ => False) → Below s s6 (QuadWall d m pTaker pLp) →
    s6.slot = s.slot → s6.stackSp.toNat % 8 = 0 → StackRoom s6 960 →
    s6.readU8 (subArgs + TradeArgs.modeOff) = 3 →
    s6.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey →
    s6.readU64 (subArgs + TradeArgs.qtyOff) = qty - cBoth →
    s6.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice →
    s6.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx →
    ∃ H2 : LpGrowMode23Hyps kind2 3 d m pTaker pLp subArgs s6,
      H2.D = Dex.read sMid d ∧ H2.M = Market.read sMid m ∧
      H2.HSell = PortfolioHeader.read sMid pTaker ∧ H2.HBuy = PortfolioHeader.read sMid pLp ∧
      H2.LSell = Leg.read sMid (legPtrAt pTaker slotTaker) ∧
      H2.LBuy = Leg.read sMid (legPtrAt pLp slotLp2) ∧
      H2.slotSell = slotTaker ∧ H2.slotBuy = slotLp2 ∧
      H2.mktKey = mktKey ∧ H2.qty = qty - cBoth ∧ H2.execPrice = execPrice

end Percolator.Verify.TypedOp23LpGrowFlipHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipHyps."
