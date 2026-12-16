import Percolator.Verify.TypedOp23OracleAmmDispatch

/-!
Explicit named corollaries of `dispatch_oracleAmm_reducing_adl_exists` for **closing a Short**
(taker buys to close Short) at Op 23 / `Core.dispatch` / `Core.entrypoint` for ANY satisfied
`limitPrice` and post-ADL markets (`0 < oi ≤ rawBasis`):
1. `dispatch_oracleAmm_close_short_mode1_adl_exists`: `mode = 1` (`tradeCore`, active ADL allowed)
2. `dispatch_oracleAmm_close_short_mode4_exists`: `mode = 4` (`tradeNettedCore`)
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23CloseShortCor

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.CPI Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmHyps
open Percolator.Verify.TypedOp23OracleAmmDispatch

/-- Shared setup hypotheses for closing a Short via `OracleAmmMatcher` at mode `m`, direction `d`. -/
abbrev CloseShortHyps (input : Ptr) (s sM : SvmState) {sQuote : SvmState} {f : MatcherFront}
    (q : AdlReducingMatcher sQuote) (mCore : Ptr) (market : AccountView) (freshCtx : Ptr)
    (m d : UInt8) (pre : AdlMatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice m d f sM)
    (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : Prop :=
  sQuote.mem = sM.mem ∧ f.mcData = q.ctx ∧ f.reqSeq = q.reqSeq ∧ SpanValid q.ctx AmmOff.size ∧
  sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote ∧
  (∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem) ∧
  (∀ x, (inSpan q.pfl PflOff.size x ∨ inSpan mCore MktOff.size x ∨
      inSpan (AccountView.keyPtr (q.pfl - ABI.accDataOffset)) 32 x) →
    STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q.ctx AmmOff.size x) ∧
  (∀ tM, q.quote sQuote = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
    cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) (q.ctx + off)
      (cpiModeOf sM (matcherInvocation sM f.wire)) = true) ∧
  (∀ tM, q.quote sQuote = .ok () tM → ∀ x : Ptr,
    f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
    cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
      (cpiModeOf sM (matcherInvocation sM f.wire)) = false) ∧
  (q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧ q.ramping = marketRampingFlags pre.M sM.slot) ∧
  pre.M.markPrice = q.mark ∧ pre.M.imBps = q.imBps ∧ pre.M.mmBps = q.mmBps ∧
  StackRoom sM 80 ∧ freshCtx = sM.stackSp - 40 ∧
  (∀ tM sC, q.quote sQuote = .ok () tM →
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
    ∃ tail : AdlMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
        (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
      tail.offer.mode = m ∧ tail.offer.takerIsLong = d ∧
      tail.offer.maxQty = q.maxQty ∧ tail.offer.limitPrice = q.limitPrice ∧
      tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore) ∧
  parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = 23

/-- Shared compiled Op 23 / `Core.dispatch` / `Core.entrypoint` postcondition for closing Short. -/
abbrev CloseShortPost (input : Ptr) (s sM : SvmState) {sQuote : SvmState} {f : MatcherFront}
    (q : AdlReducingMatcher sQuote) (mCore : Ptr) (market : AccountView) (freshCtx : Ptr)
    (m d : UInt8) (pre : AdlMatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice m d f sM) : Prop :=
  ∃ tM sC t, q.quote sQuote = .ok () tM ∧
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
    MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
    handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
    Core.entrypoint input s = (0, t) ∧
    let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
    let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
    let redL := sideRedVal pre.M.oiLong pre.M.rawBasisLong pre.LL.rawBasis fq
    let redS := sideRedVal pre.M.oiShort pre.M.rawBasisShort pre.LS.rawBasis fq
    ∃ tail : AdlMatcherTailReady f sC px fq,
      dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf m d tail.sCore = .ok () t ∧
      Market.read t mCore = reducedMktAdl pre.M pre.LL pre.LS fq redL redS ∧
      (redS = pre.LS.rawBasis → Leg.read t (legPtrAt f.takerData pre.slotS) = zeroLeg) ∧
      (redS < pre.LS.rawBasis →
        (Leg.read t (legPtrAt f.takerData pre.slotS)).rawBasis = pre.LS.rawBasis - redS)

private theorem close_short_core {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    {m d : UInt8} (hMode : q.mode = m) (hDir : q.takerIsLong = d)
    (hpL : offerLongPfl f.takerData f.lpData m d = f.lpData)
    (hpS : offerShortPfl f.takerData f.lpData m d = f.takerData)
    {mCore : Ptr} {market : AccountView} {freshCtx : Ptr}
    (pre : AdlMatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice m d f sM)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hyps : CloseShortHyps input s sM q mCore market freshCtx m d pre n acc ix pid) :
    CloseShortPost input s sM q mCore market freshCtx m d pre := by
  rcases hyps with ⟨entryMem, context, sequence, ctxSpan, handler, ready, outside, window,
    arrayWindow, link, mark, im, mm, stackRoom, freshPtr, prepare, parse, len, opcode⟩
  obtain ⟨hPre, hMk, hLL, hLS, _, hSl⟩ := adlPre_cast
    (show offerLongPfl f.takerData f.lpData q.mode q.takerIsLong = f.lpData by
      rw [hMode, hDir]
      exact hpL)
    (show offerShortPfl f.takerData f.lpData q.mode q.takerIsLong = f.takerData by
      rw [hMode, hDir]
      exact hpS) hMode hDir pre
  obtain ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, _, _, hS0, hS1⟩ :=
    dispatch_oracleAmm_reducing_adl_exists front q entryMem context sequence ctxSpan handler ready
      mCore outside window arrayWindow market freshCtx hPre
      ⟨link.1, hMk ▸ link.2.1, hMk ▸ link.2.2⟩ (hMk ▸ mark) (hMk ▸ im) (hMk ▸ mm)
      stackRoom freshPtr
      (fun tM sC h1 h2 => by
        obtain ⟨tl, hm, hs, hmx, hlm, hmk, hdm⟩ := prepare tM sC h1 h2
        exact ⟨tl, hm.trans hMode.symm, hs.trans hDir.symm, hmx, hlm, hmk, hdm⟩)
      parse len opcode
  rw [hMk, hLL, hLS] at hM
  rw [hMk, hLS, hSl, hMode, hDir, hpS] at hS0 hS1
  rw [hMode, hDir] at hCore
  exact ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hS0, hS1⟩

/-- **Close Short, Mode 1, Active-ADL Allowed, Any Satisfied `limitPrice`**:
    Taker buys to close Short (`q.mode = 1`, `q.takerIsLong = 0`), executing compiled
    `OracleAmmMatcher` (including active ADL `(q.ramping &&& 2) ≠ 0`), real `sysInvokeSignedC`,
    `tradeCore f.dData mCore f.lpData f.takerData`, `handleTradeWithMatcher`, `Core.dispatch`,
    and `Core.entrypoint`. -/
theorem dispatch_oracleAmm_close_short_mode1_adl_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    (hMode : q.mode = 1) (hDir : q.takerIsLong = 0) {mCore : Ptr} {market : AccountView}
    {freshCtx : Ptr} (pre : AdlMatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice 1 0 f sM)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hyps : CloseShortHyps input s sM q mCore market freshCtx 1 0 pre n acc ix pid) :
    CloseShortPost input s sM q mCore market freshCtx 1 0 pre :=
  close_short_core front q hMode hDir rfl rfl pre hyps

/-- **Close Short, Mode 4, Post-ADL, Any Satisfied `limitPrice`**:
    Generalizes #118 to post-ADL markets (`oi ≤ rawBasis`), any satisfied `limitPrice`, and zero
    assumed `loopFrame` (`tradeNettedCore`). -/
theorem dispatch_oracleAmm_close_short_mode4_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    (hMode : q.mode = 4) (hDir : q.takerIsLong = 1) {mCore : Ptr} {market : AccountView}
    {freshCtx : Ptr} (pre : AdlMatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice 4 1 f sM)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hyps : CloseShortHyps input s sM q mCore market freshCtx 4 1 pre n acc ix pid) :
    CloseShortPost input s sM q mCore market freshCtx 4 1 pre :=
  close_short_core front q hMode hDir rfl rfl pre hyps

end Percolator.Verify.AbstractOp23CloseShortCor

#print axioms Percolator.Verify.AbstractOp23CloseShortCor.dispatch_oracleAmm_close_short_mode1_adl_exists
#print axioms Percolator.Verify.AbstractOp23CloseShortCor.dispatch_oracleAmm_close_short_mode4_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23CloseShortCor."
