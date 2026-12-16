import Percolator.Verify.TypedOp23SettledOracleAmmBridge
import Percolator.Verify.TypedOp23BatchDispatch
import Percolator.Verify.TypedOp23OracleAmmDispatch

/-!
**Issue #145 Single-Offer Headline (Compiled Oracle AMM + Op 23 / `Core.dispatch` / `Core.entrypoint`)**:
End-to-end composition of compiled `OracleAmmMatcher.oracleAmmQuoteBody`, real `sysInvokeSignedC`
CPI writeback (`MatcherCoreAgree` derived), `validateMatcherHeader`, `matcherBackSetup`,
`validateMatcherLeg`, `matcherOfferWrite`, post-ADL multi-leg `tradeCore` (`mode = 1`) /
`tradeNettedCore` (`mode = 4`), `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint` —
WITHOUT `entryK = kSide` or `posPnl = 0` assumptions (covering arbitrary unsettled gains/losses,
including winning longs with `kLong > entryK` and non-zero `posPnl`), returning exact
`SettledTradeOutcome` (Dex, Market, BOTH PortfolioHeaders, BOTH Legs, and exact capital /
`lockedMm` / `posPnl` / spread / total-equity deltas for BOTH portfolios)!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledOracleAmmDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedEntrypointDispatch Percolator.Verify.TypedTradeWire3
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedOp23SettledOracleAmmBridge

/-- **Issue #145 Headline A (Compiled Oracle AMM + Op 23 / `Core.dispatch` / `Core.entrypoint`)**:
    Covers arbitrary unsettled gains/losses (`entryK ≠ kSide`, `posPnl ≥ 0`, including winning
    longs closed in `mode = 1` with `kLong > entryK`), BOTH reducing modes (`1` and `4`), BOTH
    taker directions, ANY satisfied `limitPrice`, and post-ADL markets (`0 < oi ≤ rawBasis`),
    returning exact `SettledTradeOutcome` with exact capital/`posPnl`/spread deltas for BOTH
    portfolios. -/
theorem dispatch_oracleAmm_reducing_settled_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    (entryMem : sQuote.mem = sM.mem)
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
    (pre : SettledMatcherPreCoreHyps f.dData mCore
      (offerLongPfl f.takerData f.lpData q.mode q.takerIsLong)
      (offerShortPfl f.takerData f.lpData q.mode q.takerIsLong)
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice q.mode q.takerIsLong f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧
      q.ramping = marketRampingFlags pre.M sM.slot)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : SettledMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.mode = q.mode ∧ tail.offer.takerIsLong = q.takerIsLong ∧
        tail.offer.maxQty = q.maxQty ∧ tail.offer.limitPrice = q.limitPrice ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore)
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
      let pL := offerLongPfl f.takerData f.lpData q.mode q.takerIsLong
      let pS := offerShortPfl f.takerData f.lpData q.mode q.takerIsLong
      ∃ tail : SettledMatcherTailReady f sC px fq,
        dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf
          q.mode q.takerIsLong tail.sCore = .ok () t ∧
        SettledTradeOutcome f.dData mCore pL pS fq px sM.slot pre.D pre.M pre.HL pre.HS
          pre.LL pre.LS pre.slotL pre.slotS t := by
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
  obtain ⟨tail, hModeEq, hSideEq, maxQtyEq, hLimEq, offerMarket, dataMarket⟩ :=
    prepare tM sC quote syscall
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
        rw [pxLoop, hLimEq, hModeEq, hSideEq]
        exact limOk)
    simpa only [pxLoop, fqLoop] using hG
  have range : AdlQuoteRange pre.M q.maxQty q.limitPrice fq px q.mode q.takerIsLong := by
    rw [AdlQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, limOk, divOk⟩
  obtain ⟨coreHyps, hDEq, hMEq, hHLEq, hHSEq, hLEq, hSEq, hSlL, hSlS, hQEq, hPxEq, hSlotEq⟩ :=
    build_settledMultiHyps_postCpi q mCore market freshCtx callbackFrame call syscall
      (arrayWindow tM quote) pre mark im mm stackRoom freshPtr tail hModeEq hSideEq hLimEq
      offerMarket dataMarket range
  obtain ⟨t, hCore, _, hBel, _, _, hOut, _, _⟩ :=
    dispatchOfferCore_settled_exists tail.modeOk tail.quad coreHyps
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hKDone : t.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBel).trans hKLoop
  have hDone : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 1 t = .ok () t :=
    settleMatcherOffersLoop_done (k := 1) hKDone
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop =
      .ok () t :=
    settleMatcherOffersLoop_step (i := 0)
      (by
        rw [tail.count]
        decide)
      (by
        rw [tail.count]
        decide)
      tail.read tail.modeOk hLeg tail.write hCore hDone
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup hLoop)
  have hDisp : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hEntry : Core.entrypoint input s = (0, t) := (entry_ok_iff .percolator).mpr hDisp
  rw [dataMarket, hModeEq, hSideEq] at hCore
  rw [hQEq, hPxEq, hSlotEq, hDEq, hMEq, hHLEq, hHSEq, hLEq, hSEq, hSlL, hSlS] at hOut
  rw [dataMarket, hModeEq, hSideEq] at hOut
  exact ⟨tM, sC, t, quote, syscall, link.1 ▸ agree, hHandler, hDisp, hEntry, tail, hCore, hOut⟩

/-- Shared tactic closing mode-1/mode-4 close-long/close-short oracle-AMM corollaries. -/
macro "close_cor_settled_proof"
    f:ident hMode:ident hDir:ident front:ident q:ident entryMem:ident context:ident sequence:ident
    ctxSpan:ident handler:ident ready:ident mCore:ident outside:ident window:ident arrayWindow:ident
    market:ident freshCtx:ident pre:ident link:ident mark:ident im:ident mm:ident stackRoom:ident
    freshPtr:ident prepare:ident parse:ident len:ident opcode:ident : tactic => `(tactic| (
  obtain ⟨hPre, hD, hM, hHL, hHS, hLL, hLS, hSlL, hSlS⟩ := settledPre_cast
    (pL := offerLongPfl ($f).takerData ($f).lpData ($q).mode ($q).takerIsLong)
    (pS := offerShortPfl ($f).takerData ($f).lpData ($q).mode ($q).takerIsLong)
    (by rw [$hMode:ident, $hDir:ident]
        rfl)
    (by rw [$hMode:ident, $hDir:ident]
        rfl) $hMode $hDir $pre
  obtain ⟨tM, sC, t, hq, hsys, hAg, hH, hDsp, hE, tail, hCore, hOut⟩ :=
    dispatch_oracleAmm_reducing_settled_exists $front $q $entryMem $context $sequence $ctxSpan $handler
      $ready $mCore $outside $window $arrayWindow $market $freshCtx hPre
      ⟨($link).1, hM ▸ ($link).2.1, hM ▸ ($link).2.2⟩ (hM ▸ $mark) (hM ▸ $im) (hM ▸ $mm)
      $stackRoom $freshPtr
      (fun tM sC h1 h2 => by
        obtain ⟨tl, hm, hs, hmx, hlm, hmk, hdm⟩ := $prepare tM sC h1 h2
        exact ⟨tl, hm.trans ($hMode).symm, hs.trans ($hDir).symm, hmx, hlm, hmk, hdm⟩)
      $parse $len $opcode
  rw [hD, hM, hHL, hHS, hLL, hLS, hSlL, hSlS] at hOut
  rw [$hMode:ident, $hDir:ident] at hCore hOut
  exact ⟨tM, sC, t, hq, hsys, hAg, hH, hDsp, hE, tail, hCore, hOut⟩))

end Percolator.Verify.TypedOp23SettledOracleAmmDispatch

#print axioms Percolator.Verify.TypedOp23SettledOracleAmmDispatch.dispatch_oracleAmm_reducing_settled_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledOracleAmmDispatch."
