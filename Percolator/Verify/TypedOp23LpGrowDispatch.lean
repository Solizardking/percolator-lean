import Percolator.Verify.TypedOp23LpGrowBridge
import Percolator.Verify.TypedOp23LpGrowNetLong
import Percolator.Verify.TypedOp23LpGrowNetShort
import Percolator.Verify.TypedOp23OracleAmmDispatch

/-!
**Issue #157 Headline A (Compiled Oracle AMM + Op 23 / `Core.dispatch` / `Core.entrypoint`,
`mode = 4`)**:
End-to-end composition of compiled `OracleAmmMatcher.oracleAmmQuoteBody` (`isReducing = false`),
real `sysInvokeSignedC` CPI writeback (`MatcherCoreAgree` derived), `validateMatcherHeader`,
`matcherBackSetup`, `validateMatcherLeg`, `matcherOfferWrite`, post-ADL multi-leg `tradeNettedCore`
(`mode = 4` → `tradeCore` `mode = 2` or `3`), `handleTradeWithMatcher`, `Core.dispatch`, and
`Core.entrypoint` — covering Case A (LP opens from unallocated/flat) AND Case B (LP grows same-side
leg), BOTH close-Long (`takerIsLong = 0`) and close-Short (`takerIsLong ≠ 0`), post-ADL markets,
and arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`), with Astra-safe stack bounds.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowNetLong Percolator.Verify.TypedOp23LpGrowNetShort
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowBridge

/-- `dispatchOfferCore` on `mode = 4` dispatches to `tradeNettedCore_lpGrow_closeLong_exists` when
    `takerIsLong = 0` (`hoMode = 2`) and `tradeNettedCore_lpGrow_closeShort_exists` when
    `takerIsLong ≠ 0` (`hoMode = 3`), covering Case A (flat/unallocated LP) and Case B (same-side LP). -/
theorem dispatchOfferCore_lpGrow_mode4_exists {kind : LpStartKind} {d m pTaker pLp args : Ptr}
    {takerIsLong : UInt8} (qf : QuadFrame d m pTaker pLp) {s : SvmState}
    (H : LpGrowCoreHyps 1040 kind (lpGrowHoMode takerIsLong) d m pTaker pLp args s) :
    ∃ sPost, dispatchOfferCore d m pTaker pLp args 4 takerIsLong s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pTaker pLp) ∧ Below s sPost (QuadWall d m pTaker pLp) ∧
      LpGrowTradeOutcome kind d m pTaker pLp (readPubkey s H.mktKey)
        (lpGrowHoMode takerIsLong) H.qty H.execPrice s.slot
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
        Leg.read sPost (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) := by
  by_cases hSide : takerIsLong = 0
  · subst hSide
    have hEq : dispatchOfferCore d m pTaker pLp args 4 0 = tradeNettedCore d m pLp pTaker args := by
      simp [dispatchOfferCore, offerLongPfl, offerShortPfl, offerTakerBuys]
    rw [hEq]
    obtain ⟨sPost, hRun, hMem, hBel, _, _, hOut, hTk, hLp⟩ :=
      tradeNettedCore_lpGrow_closeLong_exists qf H
    exact ⟨sPost, hRun, hMem, hBel, hOut, hTk, hLp⟩
  · have hEq : dispatchOfferCore d m pTaker pLp args 4 takerIsLong =
        tradeNettedCore d m pTaker pLp args := by
      simp [dispatchOfferCore, offerLongPfl, offerShortPfl, offerTakerBuys, hSide]
    have hM : lpGrowHoMode takerIsLong = 3 := by
      unfold lpGrowHoMode
      simp [hSide]
    rw [hEq]
    generalize hMd : lpGrowHoMode takerIsLong = hoMode at H ⊢
    rw [hM] at hMd
    subst hMd
    obtain ⟨sPost, hRun, hMem, hBel, _, _, hOut, hTk, hLp⟩ :=
      tradeNettedCore_lpGrow_closeShort_exists qf H
    exact ⟨sPost, hRun, hMem, hBel, hOut, hTk, hLp⟩

/-- **Issue #157 Headline A (Compiled Oracle AMM + Op 23 / `Core.dispatch` / `Core.entrypoint`)**:
    Taker closes Long (`takerIsLong = 0`, `hoMode = 2`) OR Short (`takerIsLong ≠ 0`, `hoMode = 3`)
    in `mode = 4` against compiled `OracleAmmMatcher.oracleAmmQuoteBody`, while the AMM LP opens
    from flat/unallocated (`kind = .unalloc | .flat`) OR grows an existing same-side leg
    (`kind = .sameSide`), on a post-ADL multi-leg market with arbitrary unsettled PnL. -/
theorem dispatch_oracleAmm_lpGrow_mode4_exists {kind : LpStartKind} {input : Ptr}
    {s sM sQuote : SvmState} {f : MatcherFront} (front : matcherFront input s = .ok f sM)
    (q : AdlLpGrowMatcher sQuote) (entryMem : sQuote.mem = sM.mem)
    (context : f.mcData = q.ctx) (sequence : f.reqSeq = q.reqSeq)
    (ctxSpan : SpanValid q.ctx AmmOff.size)
    (handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote)
    (ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem)
    (mCore : Ptr)
    (outside : ∀ x, (inSpan q.pfl PflOff.size x ∨ inSpan mCore MktOff.size x ∨
        inSpan (AccountView.keyPtr (q.pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q.ctx AmmOff.size x)
    (window : ∀ tM, q.quote sQuote = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) (q.ctx + off)
        (cpiModeOf sM (matcherInvocation sM f.wire)) = true)
    (arrayWindow : ∀ tM, q.quote sQuote = .ok () tM → ∀ x : Ptr,
      f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
        (cpiModeOf sM (matcherInvocation sM f.wire)) = false)
    (market : AccountView) (freshCtx : Ptr)
    (pre : LpGrowMatcherPreCoreHyps kind f.dData mCore f.takerData f.lpData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice q.takerIsLong f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧
      q.ramping = marketRampingFlags pre.M sM.slot)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : LpGrowTailReady 1040 f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.takerIsLong = q.takerIsLong ∧ tail.offer.maxQty = q.maxQty ∧
        tail.offer.limitPrice = q.limitPrice ∧ tail.offer.mkt = market ∧
        AccountView.dataPtr tail.offer.mkt = mCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧
      Core.dispatch input s = .ok () t ∧
      Core.entrypoint input s = (0, t) ∧
      let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
      let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
      ∃ tail : LpGrowTailReady 1040 f sC px fq,
        dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf
          4 q.takerIsLong tail.sCore = .ok () t ∧
        LpGrowTradeOutcome kind f.dData mCore f.takerData f.lpData
          (readPubkey sM (AccountView.keyPtr market)) (lpGrowHoMode q.takerIsLong)
          fq px sM.slot pre.D pre.M pre.HSell pre.HBuy pre.LSell pre.LBuy
          pre.slotSell pre.slotBuy t ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ pre.slotSell →
          Leg.read t (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ pre.slotBuy →
          Leg.read t (legPtrAt f.lpData j) = Leg.read tail.sCore (legPtrAt f.lpData j)) := by
  obtain ⟨tM, quote, quoteFrame, fillPos, fillMax, _, pos, maxP, limOk, divOk, magic, status, seq⟩ :=
    q.exec_ok
  have call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem) := by
    rw [handler]
    simp only [oracleMatcherCpiHandler, ← entryMem]
    rw [oracleQuoteResult, quote]
  obtain ⟨sC, syscall⟩ := matcherCpi_exists (ready tM quote) call
  have callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size) := fun x hx =>
    (quoteFrame x hx).trans (congrFun entryMem x)
  have agree := matcherCpi_writeback_agree syscall call callbackFrame outside (window tM quote)
  have hdr := validateMatcherHeader_of_oracleAmm
    ((agree.response_readU32 AmmOff.magic (by decide)).trans magic)
    ((agree.response_readU32 AmmOff.status (by decide)).trans status)
    ((agree.response_readU64 AmmOff.seq (by decide)).trans seq)
  obtain ⟨tail, hSideEq, maxQtyEq, hLimEq, offerMarket, dataMarket⟩ := prepare tM sC quote syscall
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 = q.ctx + AmmOff.quotesBase := by
      rw [tail.context, context]
      change q.ctx + 16 + 0 * 16 = q.ctx + 16
      simp
    rw [h0, rd64 tail.frame ctxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact agree.response_readU64 AmmOff.quotesBase (by decide)
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 + 8 = q.ctx + (AmmOff.quotesBase + 8) := by
      rw [tail.context, context]
      change q.ctx + 16 + 0 * 16 + 8 = q.ctx + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc]
    rw [h0, rd64 tail.frame ctxSpan
      (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact agree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (by
        rw [pxLoop]
        exact ⟨pos, maxP⟩)
      (by
        rw [fqLoop, maxQtyEq]
        exact ⟨fillPos, fillMax⟩)
      (by
        rw [pxLoop, hLimEq, tail.modeEq, hSideEq]
        exact limOk)
    simpa only [pxLoop, fqLoop] using hG
  have range : LpGrowQuoteRange pre.M q.maxQty q.limitPrice fq px q.takerIsLong := by
    rw [LpGrowQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, limOk, divOk⟩
  obtain ⟨coreHyps, hDEq, hMEq, hHSEq, hHBEq, hLSEq, hLBEq, hSlS, hSlB, hMkEq, hQEq, hPxEq,
    hSlotEq, hKeyEq⟩ := build_lpGrowCoreHyps_postCpi q mCore market freshCtx callbackFrame call
    syscall (arrayWindow tM quote) pre mark im mm stackRoom freshPtr tail offerMarket
    dataMarket range
  have qfM : QuadFrame f.dData mCore f.takerData f.lpData := dataMarket ▸ tail.quad
  obtain ⟨t, hCore, _, hBel, hOut, hTk, hLp⟩ :=
    dispatchOfferCore_lpGrow_mode4_exists qfM coreHyps
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hKDone : t.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved qfM (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBel).trans hKLoop
  have hDone : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 1 t = .ok () t :=
    settleMatcherOffersLoop_done (k := 1) hKDone
  have hCoreOffer : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong
      tail.sCore = .ok () t := by
    rw [dataMarket, tail.modeEq, hSideEq]
    exact hCore
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop =
      .ok () t :=
    settleMatcherOffersLoop_step (i := 0)
      (by
        rw [tail.count]
        decide)
      (by
        rw [tail.count]
        decide)
      tail.read (Or.inr tail.modeEq) hLeg tail.write hCoreOffer hDone
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup hLoop)
  have hDisp : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hEntry : Core.entrypoint input s = (0, t) := (entry_ok_iff .percolator).mpr hDisp
  rw [hMkEq, hKeyEq, hQEq, hPxEq, hSlotEq, hDEq, hMEq, hHSEq, hHBEq, hLSEq, hLBEq, hSlS, hSlB] at hOut
  rw [hSlS] at hTk
  rw [hSlB] at hLp
  exact ⟨tM, sC, t, quote, syscall, link.1 ▸ agree, hHandler, hDisp, hEntry, tail, hCore, hOut,
    hTk, hLp⟩

end Percolator.Verify.TypedOp23LpGrowDispatch

#print axioms Percolator.Verify.TypedOp23LpGrowDispatch.dispatchOfferCore_lpGrow_mode4_exists
#print axioms Percolator.Verify.TypedOp23LpGrowDispatch.dispatch_oracleAmm_lpGrow_mode4_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowDispatch."
