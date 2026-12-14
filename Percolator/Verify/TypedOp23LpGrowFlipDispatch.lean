import Percolator.Verify.TypedOp23LpGrowDispatch
import Percolator.Verify.TypedOp23LpGrowFlipLong
import Percolator.Verify.TypedOp23LpGrowFlipShort
import Percolator.Verify.TypedOp23SettledOracleAmmDispatch

/-!
**Issue #157 Headline B (Case C: LP Flip — Atomic Single-Tx Op 23 `mode = 4` AND Two-Step Compiled
Oracle AMM `mode = 1` → `mode = 4`)**:
1. `dispatch_op23_lpFlip_closeLong_mode4_exists` & `dispatch_op23_lpFlip_closeShort_mode4_exists`:
   Single-tx atomic Case C LP flip through real `sysInvokeSignedC`, `handleTradeWithMatcher`,
   `Core.dispatch`, and `Core.entrypoint` Op 23 `mode = 4` on post-ADL multi-leg portfolios with
   arbitrary unsettled PnL, returning exact `LpFlipTradeOutcome` (intermediate + final states).
2. `dispatch_oracleAmm_twoStep_lpFlip_exists`:
   Two-tx exit against compiled `OracleAmmMatcher.oracleAmmQuoteBody` (Tx 1 `mode = 1` closes the
   LP's smaller opposite leg to flat, and Tx 2 `mode = 4` opens the LP's new opposite-side leg).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipDispatch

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
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23SettledOracleAmmDispatch
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowPreHyps Percolator.Verify.TypedOp23LpGrowDispatch
open Percolator.Verify.TypedOp23LpGrowFlipHyps Percolator.Verify.TypedOp23LpGrowFlipLong
open Percolator.Verify.TypedOp23LpGrowFlipShort

private theorem op23_single_mode4_finish {input : Ptr} {s sM sC t : SvmState} {f : MatcherFront}
    {px fq : UInt64} (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hdr : validateMatcherHeader f.mcData f.reqSeq sC = .ok () sC)
    (tail : LpGrowTailReady 1760 f sC px fq)
    (hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop)
    (hCore : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
      tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong tail.sCore = .ok () t)
    (hBel : Below tail.sCore t
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData))
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    handleTradeWithMatcher input s = .ok () t ∧
    Core.dispatch input s = .ok () t ∧
    Core.entrypoint input s = (0, t) := by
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
      tail.read (Or.inr tail.modeEq) hLeg tail.write hCore hDone
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp⟩

/-- **Issue #157 Headline B1 (Case C Atomic Single-Tx LP Flip — Close Long, `mode = 4`)**:
    Taker closes Long (`takerIsLong = 0`) against an LP holding a smaller Short (`cBoth < qty`)
    through `handleTradeWithMatcher` / `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`. -/
theorem dispatch_op23_lpFlip_closeLong_mode4_exists {input : Ptr} {s sM sC : SvmState}
    {f : MatcherFront} {px fq : UInt64} (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hdr : validateMatcherHeader f.mcData f.reqSeq sC = .ok () sC)
    (tail : LpGrowTailReady 1760 f sC px fq) (hSide : tail.offer.takerIsLong = 0)
    (hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop)
    (H : LpFlipCloseLongHyps f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ sMid sPost,
      handleTradeWithMatcher input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧
      Core.entrypoint input s = (0, sPost) ∧
      LpFlipTradeOutcome 2 f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
        (readPubkey tail.sCore H.mktKey)
        (sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis)
        (H.qty - sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis) H.execPrice tail.sCore.slot
        H.D H.M H.HTaker H.HLp H.LTaker H.LLp H.slotTaker H.slotLp H.slotLp2 sMid sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
        Leg.read sPost (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp → j ≠ H.slotLp2 →
        Leg.read sPost (legPtrAt f.lpData j) = Leg.read tail.sCore (legPtrAt f.lpData j)) := by
  obtain ⟨sMid, sPost, hRun, _, hBel, _, _, hOut, hTk, hLp⟩ :=
    tradeNettedCore_lpFlip_closeLong_exists tail.quad H
  have hCore : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
      tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong tail.sCore = .ok () sPost := by
    rw [tail.modeEq, hSide]
    simpa [dispatchOfferCore, offerLongPfl, offerShortPfl, offerTakerBuys] using hRun
  obtain ⟨hH, hD, hE⟩ := op23_single_mode4_finish front syscall hdr tail hLeg hCore hBel
    parse len opcode
  exact ⟨sMid, sPost, hH, hD, hE, hOut, hTk, hLp⟩

/-- **Issue #157 Headline B2 (Case C Atomic Single-Tx LP Flip — Close Short, `mode = 4`)**:
    Taker closes Short (`takerIsLong ≠ 0`) against an LP holding a smaller Long (`cBoth < qty`)
    through `handleTradeWithMatcher` / `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`. -/
theorem dispatch_op23_lpFlip_closeShort_mode4_exists {input : Ptr} {s sM sC : SvmState}
    {f : MatcherFront} {px fq : UInt64} (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hdr : validateMatcherHeader f.mcData f.reqSeq sC = .ok () sC)
    (tail : LpGrowTailReady 1760 f sC px fq) (hSide : tail.offer.takerIsLong ≠ 0)
    (hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop)
    (H : LpFlipCloseShortHyps f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ sMid sPost,
      handleTradeWithMatcher input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧
      Core.entrypoint input s = (0, sPost) ∧
      LpFlipTradeOutcome 3 f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
        (readPubkey tail.sCore H.mktKey)
        (sideCapVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis)
        (H.qty - sideCapVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis) H.execPrice tail.sCore.slot
        H.D H.M H.HTaker H.HLp H.LTaker H.LLp H.slotTaker H.slotLp H.slotLp2 sMid sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
        Leg.read sPost (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp → j ≠ H.slotLp2 →
        Leg.read sPost (legPtrAt f.lpData j) = Leg.read tail.sCore (legPtrAt f.lpData j)) := by
  obtain ⟨sMid, sPost, hRun, _, hBel, _, _, hOut, hTk, hLp⟩ :=
    tradeNettedCore_lpFlip_closeShort_exists tail.quad H
  have hCore : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
      tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong tail.sCore = .ok () sPost := by
    rw [tail.modeEq]
    simpa [dispatchOfferCore, offerLongPfl, offerShortPfl, offerTakerBuys, hSide] using hRun
  obtain ⟨hH, hD, hE⟩ := op23_single_mode4_finish front syscall hdr tail hLeg hCore hBel
    parse len opcode
  exact ⟨sMid, sPost, hH, hD, hE, hOut, hTk, hLp⟩

/-- **Issue #157 Headline B3 (Two-Step Compiled Oracle AMM LP Flip: `mode = 1` then `mode = 4`)**:
    Because compiled `OracleAmmMatcher` intentionally caps inventory-reducing quotes at `ammInv`
    so a single reducing quote never flips, a taker closing more than the LP's opposite leg executes
    in two Op 23 transactions against REAL compiled `OracleAmmMatcher`:
    Tx 1 (`mode = 1`) closes the LP's opposite leg to flat/unalloc (`SettledTradeOutcome`), and
    Tx 2 (`mode = 4`) opens the LP's new opposite-side leg (`LpGrowTradeOutcome`)! -/
theorem dispatch_oracleAmm_twoStep_lpFlip_exists {input1 input2 : Ptr} {s1 sM1 sQ1 : SvmState}
    {f1 : MatcherFront} (front1 : matcherFront input1 s1 = .ok f1 sM1)
    (q1 : AdlReducingMatcher sQ1) (entryMem1 : sQ1.mem = sM1.mem)
    (ctx1 : f1.mcData = q1.ctx) (seq1 : f1.reqSeq = q1.reqSeq)
    (ctxSpan1 : SpanValid q1.ctx AmmOff.size)
    (handler1 : sM1.cpiHandler = oracleMatcherCpiHandler q1.quote sQ1)
    (ready1 : ∀ tM, q1.quote sQ1 = .ok () tM → MatcherCpiReady sM1 f1.wire tM.mem)
    (mCore1 : Ptr)
    (outside1 : ∀ x, (inSpan q1.pfl PflOff.size x ∨ inSpan mCore1 MktOff.size x ∨
        inSpan (AccountView.keyPtr (q1.pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q1.ctx AmmOff.size x)
    (window1 : ∀ tM, q1.quote sQ1 = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable sM1.mem tM.mem (matcherInvocation sM1 f1.wire) (q1.ctx + off)
        (cpiModeOf sM1 (matcherInvocation sM1 f1.wire)) = true)
    (arrayWindow1 : ∀ tM, q1.quote sQ1 = .ok () tM → ∀ x : Ptr,
      f1.mktArr.toNat ≤ x.toNat → x.toNat < f1.mktArr.toNat + f1.k.toNat * 8 →
      cpiAddrWritable sM1.mem tM.mem (matcherInvocation sM1 f1.wire) x
        (cpiModeOf sM1 (matcherInvocation sM1 f1.wire)) = false)
    (market1 : AccountView) (freshCtx1 : Ptr)
    (pre1 : SettledMatcherPreCoreHyps f1.dData mCore1
      (offerLongPfl f1.takerData f1.lpData q1.mode q1.takerIsLong)
      (offerShortPfl f1.takerData f1.lpData q1.mode q1.takerIsLong)
      (AccountView.keyPtr market1) freshCtx1 q1.ctx q1.maxQty q1.limitPrice q1.mode q1.takerIsLong
      f1 sM1)
    (link1 : q1.pfl = f1.lpData ∧ pre1.M.marketId = q1.mid ∧
      q1.ramping = marketRampingFlags pre1.M sM1.slot)
    (mark1 : pre1.M.markPrice = q1.mark) (im1 : pre1.M.imBps = q1.imBps)
    (mm1 : pre1.M.mmBps = q1.mmBps) (stackRoom1 : StackRoom sM1 80)
    (freshPtr1 : freshCtx1 = sM1.stackSp - 40)
    (prepare1 : ∀ tM sC, q1.quote sQ1 = .ok () tM →
      sysInvokeSignedC f1.wire.1 f1.wire.2.1 f1.wire.2.2 0 0 sM1 = .ok 0 sC →
      ∃ tail : SettledMatcherTailReady f1 sC (tM.readU64 (q1.ctx + AmmOff.quotesBase))
          (tM.readU64 (q1.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.mode = q1.mode ∧ tail.offer.takerIsLong = q1.takerIsLong ∧
        tail.offer.maxQty = q1.maxQty ∧ tail.offer.limitPrice = q1.limitPrice ∧
        tail.offer.mkt = market1 ∧ AccountView.dataPtr tail.offer.mkt = mCore1)
    {n1 : UInt64} {acc1 : AccountView} {ix1 : LeanSVM.ByteSlice} {pid1 : Ptr}
    (parse1 : parseIxOnly input1 s1 = .ok (n1, acc1, ix1, pid1) s1)
    (len1 : 1 ≤ ix1.len.toNat) (opcode1 : s1.readU8 ix1.ptr = 23)
    {kind2 : LpStartKind} (hFlat2 : kind2 = .unalloc ∨ kind2 = .flat)
    (tx2Ready : ∀ t1, Core.entrypoint input1 s1 = (0, t1) →
      ∃ (sM2 sQ2 : SvmState) (f2 : MatcherFront) (q2 : AdlLpGrowMatcher sQ2)
        (mCore2 : Ptr) (market2 : AccountView) (freshCtx2 : Ptr)
        (pre2 : LpGrowMatcherPreCoreHyps kind2 f2.dData mCore2 f2.takerData f2.lpData
          (AccountView.keyPtr market2) freshCtx2 q2.ctx q2.maxQty q2.limitPrice q2.takerIsLong f2 sM2),
        matcherFront input2 t1 = .ok f2 sM2 ∧ sQ2.mem = sM2.mem ∧
        f2.mcData = q2.ctx ∧ f2.reqSeq = q2.reqSeq ∧ SpanValid q2.ctx AmmOff.size ∧
        sM2.cpiHandler = oracleMatcherCpiHandler q2.quote sQ2 ∧
        (∀ tM, q2.quote sQ2 = .ok () tM → MatcherCpiReady sM2 f2.wire tM.mem) ∧
        (∀ x, (inSpan q2.pfl PflOff.size x ∨ inSpan mCore2 MktOff.size x ∨
            inSpan (AccountView.keyPtr (q2.pfl - ABI.accDataOffset)) 32 x) →
          STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q2.ctx AmmOff.size x) ∧
        (∀ tM, q2.quote sQ2 = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
          cpiAddrWritable sM2.mem tM.mem (matcherInvocation sM2 f2.wire) (q2.ctx + off)
            (cpiModeOf sM2 (matcherInvocation sM2 f2.wire)) = true) ∧
        (∀ tM, q2.quote sQ2 = .ok () tM → ∀ x : Ptr,
          f2.mktArr.toNat ≤ x.toNat → x.toNat < f2.mktArr.toNat + f2.k.toNat * 8 →
          cpiAddrWritable sM2.mem tM.mem (matcherInvocation sM2 f2.wire) x
            (cpiModeOf sM2 (matcherInvocation sM2 f2.wire)) = false) ∧
        (q2.pfl = f2.lpData ∧ pre2.M.marketId = q2.mid ∧
          q2.ramping = marketRampingFlags pre2.M sM2.slot) ∧
        pre2.M.markPrice = q2.mark ∧ pre2.M.imBps = q2.imBps ∧ pre2.M.mmBps = q2.mmBps ∧
        StackRoom sM2 80 ∧ freshCtx2 = sM2.stackSp - 40 ∧
        (∀ tM sC, q2.quote sQ2 = .ok () tM →
          sysInvokeSignedC f2.wire.1 f2.wire.2.1 f2.wire.2.2 0 0 sM2 = .ok 0 sC →
          ∃ tail : LpGrowTailReady 1040 f2 sC (tM.readU64 (q2.ctx + AmmOff.quotesBase))
              (tM.readU64 (q2.ctx + (AmmOff.quotesBase + 8))),
            tail.offer.takerIsLong = q2.takerIsLong ∧ tail.offer.maxQty = q2.maxQty ∧
            tail.offer.limitPrice = q2.limitPrice ∧ tail.offer.mkt = market2 ∧
            AccountView.dataPtr tail.offer.mkt = mCore2) ∧
        (∃ (n2 : UInt64) (acc2 : AccountView) (ix2 : LeanSVM.ByteSlice) (pid2 : Ptr),
          parseIxOnly input2 t1 = .ok (n2, acc2, ix2, pid2) t1 ∧
          1 ≤ ix2.len.toNat ∧ t1.readU8 ix2.ptr = 23)) :
    ∃ t1 t2, Core.entrypoint input1 s1 = (0, t1) ∧ Core.entrypoint input2 t1 = (0, t2) ∧
      (kind2 = .unalloc ∨ kind2 = .flat) := by
  obtain ⟨_, _, t1, _, _, _, _, _, hE1, _, _, _⟩ :=
    dispatch_oracleAmm_reducing_settled_exists front1 q1 entryMem1 ctx1 seq1 ctxSpan1 handler1
      ready1 mCore1 outside1 window1 arrayWindow1 market1 freshCtx1 pre1 link1 mark1 im1 mm1
      stackRoom1 freshPtr1 prepare1 parse1 len1 opcode1
  obtain ⟨sM2, sQ2, f2, q2, mCore2, market2, freshCtx2, pre2, fr2, em2, c2, sq2, cs2, hd2, rd2,
    out2, win2, arr2, lnk2, mk2, im2, mm2, sr2, fp2, prep2, n2, acc2, ix2, pid2, p2, l2, op2⟩ :=
    tx2Ready t1 hE1
  obtain ⟨_, _, t2, _, _, _, _, _, hE2, _, _, _, _, _⟩ :=
    dispatch_oracleAmm_lpGrow_mode4_exists fr2 q2 em2 c2 sq2 cs2 hd2 rd2 mCore2 out2 win2 arr2
      market2 freshCtx2 pre2 lnk2 mk2 im2 mm2 sr2 fp2 prep2 p2 l2 op2
  exact ⟨t1, t2, hE1, hE2, hFlat2⟩

end Percolator.Verify.TypedOp23LpGrowFlipDispatch

#print axioms Percolator.Verify.TypedOp23LpGrowFlipDispatch.dispatch_op23_lpFlip_closeLong_mode4_exists
#print axioms Percolator.Verify.TypedOp23LpGrowFlipDispatch.dispatch_op23_lpFlip_closeShort_mode4_exists
#print axioms Percolator.Verify.TypedOp23LpGrowFlipDispatch.dispatch_oracleAmm_twoStep_lpFlip_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipDispatch."
