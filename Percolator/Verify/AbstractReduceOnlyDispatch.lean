import Percolator.Verify.AbstractReduceOnlyMatcherTail

/-! Compiled Oracle AMM quote, CPI writeback, multi-leg reducing Core, Op 23, and dispatch existence. -/

namespace Percolator.Verify.AbstractReduceOnlyDispatch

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
open Percolator.Verify.AbstractReduceOnlyMultiCore AbstractReduceOnlyMatcherPre AbstractReduceOnlyMatcherTail

theorem dispatch_matcher_reducing_multi_exists {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM) (q : ReducingMatcher sQuote)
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
    (pre : MatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧ q.takerIsLong = 1)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))), tail.offer.maxQty = q.maxQty ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore )
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx q.pfl mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tradeNettedCore f.dData (AccountView.dataPtr tail.offer.mkt)
          f.takerData f.lpData tail.offer.argsBuf tail.sCore = .ok () t ∧
        Market.read t (AccountView.dataPtr tail.offer.mkt) =
          reducedMkt pre.M pre.LL pre.LS (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))) := by
  obtain ⟨tM, quote, quoteFrame, fill, pos, maxP, divergence, magic, status, seq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard q.imMm q.hyps q.slip
      (fun h => absurd h (by decide))
  change q.quote sQuote = .ok () tM at quote
  have call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem) := by
    simp only [handler, oracleMatcherCpiHandler, oracleQuoteResult, ← entryMem, quote]
  obtain ⟨sC, syscall⟩ := matcherCpi_exists (ready tM quote) call
  have callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size) :=
    fun x hx => (quoteFrame x hx).trans (congrFun entryMem x)
  have agree := matcherCpi_writeback_agree syscall call callbackFrame outside (window tM quote)
  have hdr := validateMatcherHeader_of_oracleAmm
    ((agree.response_readU32 AmmOff.magic (by decide)).trans magic)
    ((agree.response_readU32 AmmOff.status (by decide)).trans status)
    ((agree.response_readU64 AmmOff.seq (by decide)).trans seq)
  obtain ⟨tail, maxQty, offerMarket, dataMarket⟩ := prepare tM sC quote syscall
  have facts := amm_reducing_facts sQuote q.pfl q.legSlot 4 q.takerIsLong q.hyps.hk q.hyps.hRed
  have fillPos : 0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat := by
    rw [fill]
    simp only [execQty, ammInvOf, q.hyps.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨q.hyps.hq, q.hyps.hmf⟩, facts.2⟩
  have fillMax : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat := by
    rw [fill]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have pxRead := rd64 tail.frame ctxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)
  have fqRead := rd64 tail.frame ctxSpan
    (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)
  have leg := validateMatcherLeg_of_oracleAmm (d := q.ctx) (t := tail.sLoop) (maxQty := q.maxQty)
    (limitPrice := 0) (takerIsBuying := 1)
  rw [pxRead, fqRead, agree.response_readU64 AmmOff.quotesBase (by decide),
    agree.response_readU64 (AmmOff.quotesBase + 8) (by decide)] at leg
  have leg := leg ⟨pos, maxP⟩ ⟨fillPos, fillMax⟩ (fun h => absurd rfl h)
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  have range : MatcherQuoteRange pre.M q.maxQty fq px := by
    rw [MatcherQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, divergence⟩
  obtain ⟨_, _, _, proposal, callback, spC, _, _, slotC, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  change sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal) at callback
  have proposalEq := (Prod.mk.inj (callback.symm.trans call)).2
  subst proposal
  have cpiFrame : MemStackOr sM sC (inSpan q.ctx AmmOff.size) := by
    intro x hx
    rw [writeback]
    split
    · exact callbackFrame x hx
    · rfl
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, rdAw, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts tail.limit tail.mode tail.argsBound (spC ▸ stackRoom.2) tail.write
  have cRoom : StackRoom sC 80 := ⟨spC ▸ stackRoom.1, spC ▸ stackRoom.2⟩
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove tail.ctxHi tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) :=
    writeBelow.mono_bound (spC ▸ stackRoom.2)
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat :=
    Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat spWrite)) (spC ▸ tail.stackLe)
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf := tail.quad
  rw [dataMarket] at pf
  obtain ⟨freshWords, arrayWords⟩ := matcher_fresh_and_array_words pf cRoom spC freshPtr
    pre.arrayAbove pre.arraySetupAbove pre.arrayHi tail spWrite writeBelow (fun x hx1 hx2 => by
      have hw := arrayWindow tM quote x hx1 hx2
      dsimp only [matcherInvocation] at hw
      rw [writeback, hw]
      simp only [Bool.false_eq_true, ↓reduceIte])
  have memP (x) (hx : QuadWall f.dData mCore f.lpData f.takerData x) :
      tail.sCore.mem x = sM.mem x :=
    mem x (not_or.mpr ⟨fun h => (AbstractLiqMode1ExistsB.stack_not_wall pf h) hx, pre.disjoint x hx⟩)
  obtain ⟨legL, cL', findL'⟩ := matcher_pf_preserve pf.pfL
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.hiL pre.cL pre.findL
  obtain ⟨legS, cS', findS'⟩ := matcher_pf_preserve pf.pfS
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) pre.hiS pre.cS pre.findS
  have keyEq := matcher_key_preserved pre.mktKeyValid mem pre.keyDisjoint
  have mkSub (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData)) :
      MemStackOr sM t (fun x => QuadWall f.dData mCore f.lpData f.takerData x ∨ inSpan q.ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ sM.stackSp.toNat :=
    ⟨mem.weaken (fun _ h => Or.inr h) |>.trans_same
      ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
      Nat.le_trans ht.2 spLe⟩
  let coreHyps : MultiNettedHyps f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore := by
    refine
      { D := pre.D, M := pre.M, HL := pre.HL, HS := pre.HS, LL := pre.LL, LS := pre.LS
        slotL := pre.slotL, slotS := pre.slotS, mktKey := AccountView.keyPtr market
        qty := fq, execPrice := px, freshCtx := freshCtx, allowWide := 0
        hiL := pre.hiL, hiS := pre.hiS
        room := ⟨spWrite ▸ tail.room.1, spWrite ▸ tail.room.2⟩
        align := spWrite ▸ tail.align
        modeRead := fun h => by cases h
        argsRead := ⟨by simpa only [offerMarket] using rdMk, rdAw, rdQty, rdPx, rdFresh.trans freshRead⟩
        cL := dataMarket ▸ cL', cS := dataMarket ▸ cS'
        findL := findL', findS := findS'
        mktKeyL := pre.mktKeyL.trans keyEq.symm, mktKeyS := pre.mktKeyS.trans keyEq.symm
        qtyPos := fillPos
        clampOk := fun _ _ _ => by
          rw [mark, im, mm]
          refine ⟨q.imMm, ?_, divergence⟩
          rw [UInt64.toNat_sub_of_le _ _ q.imMm]
          exact Nat.lt_trans q.slip q.mark.toNat_lt
        freshNz := fun _ _ => pre.freshNz, statusOk := pre.statusOk
        mktKeyValid := pre.mktKeyValid, mktKeyNotStack := pre.mktKeyNotStack
        actL := pre.actL, actS := pre.actS, sideL := pre.sideL, sideS := pre.sideS
        entryL := pre.entryL, entryS := pre.entryS, pnlL := pre.pnlL, pnlS := pre.pnlS
        noAdlL := pre.noAdlL, noAdlS := pre.noAdlS
        leL := pre.leL fq px range, leS := pre.leS fq px range
        mktL := pre.mktL, mktS := pre.mktS
        cntL := pre.cntL fq px range, cntS := pre.cntS fq px range
        fitsSettleL := pre.fitsSettleL, fitsSettleS := pre.fitsSettleS
        fullMmL := slotEq ▸ pre.fullMmL fq px range, fullImL := slotEq ▸ pre.fullImL fq px range
        fullMmS := slotEq ▸ pre.fullMmS fq px range, fullImS := slotEq ▸ pre.fullImS fq px range
        fitsRedL := slotEq ▸ pre.fitsRedL fq px range, fitsRedS := slotEq ▸ pre.fitsRedS fq px range
        sprBound := pre.sprBound fq px range
        payS := slotEq ▸ pre.payS fq px range, recvL := slotEq ▸ pre.recvL fq px range
        payL := slotEq ▸ pre.payL fq px range, recvS := slotEq ▸ pre.recvS fq px range
        multiGateL := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          rw [slotEq] at hp hl ⊢
          exact pre.multiGateL fq px range h0 hCmp t (mkSub t ht) (freshWords t ht) (arrayWords t ht)
            hp hl hm (fun j hj hn => (hs j hj hn).trans (legL j hj))
        multiGateS := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          rw [slotEq] at hp hl ⊢
          exact pre.multiGateS fq px range h0 hCmp t (mkSub t ht) (freshWords t ht) (arrayWords t ht)
            hp hl hm (fun j hj hn => (hs j hj hn).trans (legS j hj)) }
  obtain ⟨t, core, _, postM, _, _, _, _⟩ := tradeNettedCore_reducing_multi_exists tail.quad coreHyps
  have loop := settleMatcherOffersLoop_one tail.read tail.count tail.mode tail.side
    (by simpa only [tail.context, context, maxQty, tail.limit, AmmOff.quotesBase] using leg)
    tail.write core (tail.loopFrame t core)
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup loop)
  have dispatch : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨tM, sC, t, quote, syscall, agree, hHandler, dispatch, tail, core, postM⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyDispatch."

end Percolator.Verify.AbstractReduceOnlyDispatch
