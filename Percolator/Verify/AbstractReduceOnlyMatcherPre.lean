import Percolator.Verify.AbstractReduceOnlyMultiCore

/-! Op 23 offer writeback facts, reducing matcher bundle, and pre-Core hypotheses. -/

namespace Percolator.Verify.AbstractReduceOnlyMatcherPre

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
open Percolator.Verify.AbstractReduceOnlyMatcherFront AbstractReduceOnlyMatcherCpi
open LeanSVM.CPI LeanSVM.Verify.StructFrameAuto
open Percolator.Verify.AbstractReduceOnlyMultiCore

theorem matcherOfferWrite_facts {o : MatcherOffer} {px fq : UInt64} {s t : SvmState} {bound : Nat}
    (limit : o.limitPrice = 0) (mode : o.mode = 4)
    (fits : o.argsBuf.toNat + 40 ≤ bound) (hi : bound ≤ STACK_MEM_HI.toNat)
    (run : matcherOfferWrite o px fq s = .ok () t) :
    HandlerAuto.MemBelowBoundOr bound s t (fun _ => False) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    t.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
    t.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = 0 ∧
    t.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
    t.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
    t.readU64 (o.argsBuf + TradeArgs.freshCtxOff) =
      s.readU64 (o.argsBuf + TradeArgs.freshCtxOff) := by
  have nw : o.argsBuf.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans fits hi) (by decide)
  unfold matcherOfferWrite at run
  rw [limit, mode] at run
  simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at run
  svm_symexec run
  subst_vars
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((below_writeU64_at (by decide) fits nw).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU8_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)
  all_goals
    simp only [TradeArgs.mktKeyOff, TradeArgs.allowWideCloseOff, TradeArgs.qtyOff,
      TradeArgs.execPriceOff, TradeArgs.freshCtxOff]
    svm_raw_read
theorem settleMatcherOffersLoop_one {d taker lp ctx : Ptr} {s u v : SvmState} {o : MatcherOffer}
    {px fq : UInt64}
    (read : matcherOfferRead ctx 0 s = .ok o s)
    (count : o.k = 1) (mode : o.mode = 4) (side : o.takerIsLong = 1)
    (leg : validateMatcherLeg (o.mcData + 16) o.maxQty o.limitPrice 1 s = .ok (px, fq) s)
    (write : matcherOfferWrite o px fq s = .ok () u)
    (core : tradeNettedCore d (AccountView.dataPtr o.mkt) taker lp o.argsBuf u = .ok () v)
    (tail : v.readU64 (ctx + 24) = 1) :
    settleMatcherOffersLoop d taker lp ctx 0 s = .ok () v := by
  unfold matcherOfferRead at read
  svm_symexec read
  subst o
  dsimp only at count mode side leg write core
  unfold matcherOfferWrite at write
  have next : settleMatcherOffersLoop d taker lp ctx 1 v = .ok () v := by
    rw [settleMatcherOffersLoop]
    simp only [show (1 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
    refine bind_step (show loadU64 ctx 24 v = .ok 1 v from
      congrArg (fun x => SvmStep.ok x v) tail) ?_
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    rfl
  rw [settleMatcherOffersLoop]
  simp only [show (0 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
  have positive : (0 : UInt64) < s.readU64 (ctx + 24) := by
    rw [count]
    decide
  refine bind_step rfl ?_
  simp only [positive, ↓reduceIte]
  iterate 9 refine bind_step rfl ?_
  simp only [mode, side]
  refine bind_step (by simpa only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0,
    show ((4 : UInt8) != 1 && (1 : UInt8) != 0 || (4 : UInt8) == 1 && (1 : UInt8) == 0) = true
      from rfl, ↓reduceIte] using leg) ?_
  simpa only [bind_assoc, mode, side, show ((4 : UInt8) == 4) = true from rfl,
    show ((1 : UInt8) != 0) = true from rfl, ↓reduceIte, show (0 : UInt64) + 1 = 1 from rfl] using
    (bind_step (k := fun _ => do
      tradeNettedCore d (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + 0 * 8)))
        taker lp (s.readU64 (ctx + 32))
      settleMatcherOffersLoop d taker lp ctx 1) write (bind_step core next))
structure ReducingMatcher (s : SvmState) where
  ctx : Ptr
  slotPtr : Ptr
  pfl : Ptr
  feed : AccountView
  reqSeq : UInt64
  mid : UInt64
  maxQty : UInt64
  mark : UInt64
  imBps : UInt64
  mmBps : UInt64
  mSlot : UInt64
  nAllowed : UInt64
  takerIsLong : UInt8
  ramping : UInt8
  st : SvmState
  legSlot : UInt64
  feedP : UInt64
  feedC : UInt64
  imMm : mmBps ≤ imBps
  slip : coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat < mark.toNat
  hyps : QuoteHyps ctx slotPtr pfl feed reqSeq mid maxQty mark (imBps - mmBps) mSlot nAllowed
    4 takerIsLong ramping s st legSlot feedP feedC
def ReducingMatcher.quote {s : SvmState} (q : ReducingMatcher s) : SolanaM Unit :=
  oracleAmmQuoteBody q.ctx q.slotPtr q.pfl q.feed q.reqSeq q.mid q.maxQty q.mark
    (q.imBps - q.mmBps) q.mSlot q.nAllowed 4 q.takerIsLong q.ramping
def MatcherQuoteRange (M : Market) (maxQty qty px : UInt64) : Prop :=
  0 < qty.toNat ∧ qty.toNat ≤ maxQty.toNat ∧ 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
    absDiffNat px.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
structure MatcherPreCoreHyps (d m pL pS mktKey freshCtx ctx : Ptr)
    (maxQty : UInt64) (f : MatcherFront) (s : SvmState) where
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
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  leL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LL.rawBasis
  leS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  sprBound : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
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

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMatcherPre."

end Percolator.Verify.AbstractReduceOnlyMatcherPre
