import Percolator.Verify.TypedOp23LpGrowTwoTxFlip
import Percolator.Verify.TypedOp23LpGrowFlipLong
import Percolator.Verify.TypedOp23LpGrowFlipShort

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
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23SettledOracleAmmDispatch
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowDispatch Percolator.Verify.TypedOp23LpGrowTwoTxLink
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

end Percolator.Verify.TypedOp23LpGrowFlipDispatch

#print axioms Percolator.Verify.TypedOp23LpGrowFlipDispatch.dispatch_op23_lpFlip_closeLong_mode4_exists
#print axioms Percolator.Verify.TypedOp23LpGrowFlipDispatch.dispatch_op23_lpFlip_closeShort_mode4_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipDispatch."
