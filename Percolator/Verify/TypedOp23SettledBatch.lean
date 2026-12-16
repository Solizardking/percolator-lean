import Percolator.Verify.TypedOp23SettledBatchDerive
import Percolator.Verify.TypedOp23BatchDispatch

/-!
**Issue #145 Headline B (Derived-Readiness Settled Multi-Offer Op 23 Batch)**:
Eliminates `entryK = kSide`, `posPnl = 0`, `Nonempty (BatchStepReady ...)`, and `BatchReachable`
from multi-offer (`1 ≤ k ≤ 8`) Op 23 reducing-close proofs:
1. `batch_settle_settled_derived_exists`: derives step `j+1`'s readiness constructively from
   step-0 `BatchStep0Hyps` and step `j`'s post-state outcome, returning full `SettledTradeOutcome`
   (including exact `PortfolioHeader.capital`, `lockedMm`, `posPnl`, exec-price spread, and total
   equity deltas for BOTH portfolios) for every offer `i : Fin f.k.toNat` plus final `batchFold`
   state.
2. `dispatch_op23_reducing_batch_settled_exists` and `dispatch_op23_reducing_batch_settled_of_cpiReady`:
   compose real `matcherFront`, `sysInvokeSignedC`, `validateMatcherHeader`, `matcherBackSetup`,
   `settleMatcherOffersLoop`, `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatch

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedOp23BatchTypes Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledBatchInv Percolator.Verify.TypedOp23SettledBatchDerive

/-- Derived-readiness multi-offer (`1 ≤ k ≤ 8`) `settleMatcherOffersLoop` existence with exact
    `SettledTradeOutcome` (including capital, `lockedMm`, `posPnl`, spread, and equity deltas for
    BOTH portfolios) at every offer `i : Fin f.k.toNat` — ZERO assumed `BatchStepReady`, ZERO
    `BatchReachable`, ZERO `entryK = kSide`, ZERO `posPnl = 0`. -/
theorem batch_settle_settled_derived_exists {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) :
    ∃ (st : Fin (f.k.toNat + 1) → SvmState),
      st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
      settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 sLoop =
        .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      let stFin := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
        (fun r => (B.off r).toFold) f.k.toNat (Nat.le_refl _)
      Dex.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.dData = stFin.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.takerData = stFin.2.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.lpData = stFin.2.2 ∧
      ∀ (i : Fin f.k.toNat),
        let O := B.off i
        let pre := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
          (fun r => (B.off r).toFold) i.val (Nat.le_of_lt i.isLt)
        let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        ∃ (u : SvmState),
          matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok O.o sPre ∧
          validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat i.val * 16) O.o.maxQty O.o.limitPrice
            (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sPre = .ok (O.px0, O.fq0) sPre ∧
          matcherOfferWrite O.o O.px0 O.fq0 sPre = .ok () u ∧
          dispatchOfferCore f.dData (AccountView.dataPtr O.o.mkt) f.takerData f.lpData
            O.o.argsBuf O.o.mode O.o.takerIsLong u = .ok () sPost ∧
          SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
            pre.1 O.M0 (batchHdrL pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            (batchHdrS pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            O.LL0 O.LS0 O.slotL O.slotS sPost := by
  have hBuild : ∀ (n : Nat) (hn : n ≤ f.k.toNat),
      ∃ (st : Fin (n + 1) → SvmState),
        st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
        BatchLoopInv B n hn (st ⟨n, Nat.lt_succ_self _⟩) ∧
        ∀ (i : Fin n),
          let idx : Fin f.k.toNat := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
          let O := B.off idx
          let pre := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
            (fun r => (B.off r).toFold) i.val (Nat.le_of_lt idx.isLt)
          let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
          let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
          let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          ∃ (u : SvmState),
            matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok O.o sPre ∧
            validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat i.val * 16) O.o.maxQty O.o.limitPrice
              (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sPre = .ok (O.px0, O.fq0) sPre ∧
            matcherOfferWrite O.o O.px0 O.fq0 sPre = .ok () u ∧
            dispatchOfferCore f.dData (AccountView.dataPtr O.o.mkt) f.takerData f.lpData
              O.o.argsBuf O.o.mode O.o.takerIsLong u = .ok () sPost ∧
            SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
              pre.1 O.M0 (batchHdrL pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
              (batchHdrS pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
              O.LL0 O.LS0 O.slotL O.slotS sPost := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => sLoop, rfl, batchLoopInv_zero B, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨stPrev, h0, hInvM, hSteps⟩ := ih (Nat.le_of_succ_le hm)
      let sM := stPrev ⟨m, Nat.lt_succ_self _⟩
      obtain ⟨u, sNext, hRd, hLeg, hWr, hCore, hOut, hInvNext⟩ := batchLoopInv_step B hm hInvM
      let stNew : Fin (m + 2) → SvmState := fun r =>
        if hr : r.val ≤ m then stPrev ⟨r.val, Nat.lt_succ_of_le hr⟩ else sNext
      refine ⟨stNew, ?_, ?_, ?_⟩
      · simp only [stNew, Nat.zero_le, ↓reduceDIte]
        exact h0
      · simp only [stNew, Nat.not_succ_le_self, ↓reduceDIte]
        exact hInvNext
      · rintro ⟨iv, hiv⟩
        by_cases hlt : iv < m
        · have h1 : stNew ⟨iv, Nat.lt_succ_of_lt hiv⟩ =
              stPrev ⟨iv, Nat.lt_succ_of_lt hlt⟩ := by
            simp only [stNew, Nat.le_of_lt hlt, ↓reduceDIte]
          have h2 : stNew ⟨iv + 1, Nat.succ_lt_succ hiv⟩ =
              stPrev ⟨iv + 1, Nat.succ_lt_succ hlt⟩ := by
            simp only [stNew, Nat.succ_le_of_lt hlt, ↓reduceDIte]
          simpa only [h1, h2] using hSteps ⟨iv, hlt⟩
        · have heq : iv = m := by omega
          have h1 : stNew ⟨iv, Nat.lt_succ_of_lt hiv⟩ = sM := by
            simp only [stNew, heq, Nat.le_refl, ↓reduceDIte, sM]
          have h2 : stNew ⟨iv + 1, Nat.succ_lt_succ hiv⟩ = sNext := by
            simp only [stNew, heq, Nat.not_succ_le_self, ↓reduceDIte]
          dsimp only
          rw [h1, h2]
          cases heq
          exact ⟨u, hRd, hLeg, hWr, hCore, hOut⟩
  obtain ⟨st, h0, hInvF, hSteps⟩ := hBuild f.k.toNat (Nat.le_refl _)
  have hLoop := settleMatcherOffersLoop_batch B.hkMax st
    (fun i => by
      obtain ⟨u, hRd, hLeg, hWr, hCore, _⟩ := hSteps i
      exact ⟨(B.off i).o, (B.off i).px0, (B.off i).fq0, u, hRd, (B.off i).count0, (B.off i).modeOk,
        hLeg, hWr, hCore⟩)
    (batch_k_preserved B hInvF)
  rw [h0] at hLoop
  exact ⟨st, h0, hLoop, hInvF.hDex, hInvF.hHt, hInvF.hHlp, hSteps⟩

/-- **Issue #145 Headline B (Direct `sC`/`sLoop` Form)**:
    Full compiled `handleTradeWithMatcher` + `Core.dispatch` + `Core.entrypoint` for ANY `1 ≤ k ≤ 8`
    reducing-close offers with arbitrary unsettled `entryK ≠ kSide` and `posPnl ≥ 0`, exact
    capital/`lockedMm`/`posPnl`/spread/equity deltas for BOTH portfolios at every offer, and
    derived per-step readiness strictly from step-0 `BatchStep0Hyps`. -/
theorem dispatch_op23_reducing_batch_settled_exists {input : Ptr} {s sM sC sLoop : SvmState}
    {f : MatcherFront}
    (front : matcherFront input s = .ok f sM)
    (hCpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hMag : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET)
    (hStat : sC.readU32 (f.mcData + AmmOff.status) = 0)
    (hSeq : sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (hSetup : matcherBackSetup f sC = .ok () sLoop)
    (B : BatchStep0Hyps f sLoop)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ (st : Fin (f.k.toNat + 1) → SvmState),
      st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
      handleTradeWithMatcher input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.dispatch input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.entrypoint input s = (0, st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      let stFin := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
        (fun r => (B.off r).toFold) f.k.toNat (Nat.le_refl _)
      Dex.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.dData = stFin.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.takerData = stFin.2.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.lpData = stFin.2.2 ∧
      ∀ (i : Fin f.k.toNat),
        let O := B.off i
        let pre := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
          (fun r => (B.off r).toFold) i.val (Nat.le_of_lt i.isLt)
        let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        ∃ (u : SvmState),
          matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok O.o sPre ∧
          validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat i.val * 16) O.o.maxQty O.o.limitPrice
            (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sPre = .ok (O.px0, O.fq0) sPre ∧
          matcherOfferWrite O.o O.px0 O.fq0 sPre = .ok () u ∧
          dispatchOfferCore f.dData (AccountView.dataPtr O.o.mkt) f.takerData f.lpData
            O.o.argsBuf O.o.mode O.o.takerIsLong u = .ok () sPost ∧
          SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
            pre.1 O.M0 (batchHdrL pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            (batchHdrS pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            O.LL0 O.LS0 O.slotL O.slotS sPost := by
  have hHdr := validateMatcherHeader_of_oracleAmm hMag hStat hSeq
  obtain ⟨st, h0, hLoop, hDex, hHt, hHlp, hOuts⟩ := batch_settle_settled_derived_exists B
  have hHandler : handleTradeWithMatcher input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step hCpi (bind_step (guard (by decide))
      (bind_step hHdr (bind_step hSetup hLoop))))
  have hDisp : Core.dispatch input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hEntry : Core.entrypoint input s = (0, st ⟨f.k.toNat, Nat.lt_succ_self _⟩) :=
    (entry_ok_iff .percolator).mpr hDisp
  exact ⟨st, h0, hHandler, hDisp, hEntry, hDex, hHt, hHlp, hOuts⟩

/-- **Issue #145 Headline B (`MatcherCpiReady` Form)**:
    Drop-in replacement for `TypedOp23BatchDispatch.dispatch_op23_reducing_batch_exists` deriving
    `sysInvokeSignedC` from `MatcherCpiReady` + `cpiCall` and replacing per-step assumed
    `∀ j sJ, BatchReachable ... → Nonempty (BatchStepReady ...)` with step-0 `BatchStep0Hyps`. -/
theorem dispatch_op23_reducing_batch_settled_of_cpiReady {input : Ptr} {s sM : SvmState}
    {f : MatcherFront} {proposal : Ptr → UInt8}
    (front : matcherFront input s = .ok f sM)
    (cpiReady : MatcherCpiReady sM f.wire proposal)
    (cpiCall : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal))
    (hdrOk : ∀ sC, sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (setupOk : ∀ sC, sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ (sLoop : SvmState), matcherBackSetup f sC = .ok () sLoop ∧ Nonempty (BatchStep0Hyps f sLoop))
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ (sC sLoop : SvmState) (B : BatchStep0Hyps f sLoop) (st : Fin (f.k.toNat + 1) → SvmState),
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      matcherBackSetup f sC = .ok () sLoop ∧
      st ⟨0, Nat.zero_lt_succ _⟩ = sLoop ∧
      handleTradeWithMatcher input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.dispatch input s = .ok () (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      Core.entrypoint input s = (0, st ⟨f.k.toNat, Nat.lt_succ_self _⟩) ∧
      let stFin := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
        (fun r => (B.off r).toFold) f.k.toNat (Nat.le_refl _)
      Dex.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.dData = stFin.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.takerData = stFin.2.1 ∧
      PortfolioHeader.read (st ⟨f.k.toNat, Nat.lt_succ_self _⟩) f.lpData = stFin.2.2 ∧
      ∀ (i : Fin f.k.toNat),
        let O := B.off i
        let pre := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0
          (fun r => (B.off r).toFold) i.val (Nat.le_of_lt i.isLt)
        let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
        let sPre := st ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let sPost := st ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        ∃ (u : SvmState),
          matcherOfferRead f.ctxBuf (UInt64.ofNat i.val) sPre = .ok O.o sPre ∧
          validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat i.val * 16) O.o.maxQty O.o.limitPrice
            (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sPre = .ok (O.px0, O.fq0) sPre ∧
          matcherOfferWrite O.o O.px0 O.fq0 sPre = .ok () u ∧
          dispatchOfferCore f.dData (AccountView.dataPtr O.o.mkt) f.takerData f.lpData
            O.o.argsBuf O.o.mode O.o.takerIsLong u = .ok () sPost ∧
          SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
            pre.1 O.M0 (batchHdrL pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            (batchHdrS pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
            O.LL0 O.LS0 O.slotL O.slotS sPost := by
  obtain ⟨sC, hCpi⟩ := matcherCpi_exists cpiReady cpiCall
  obtain ⟨hMag, hStat, hSeq⟩ := hdrOk sC hCpi
  obtain ⟨sLoop, hSetup, ⟨B⟩⟩ := setupOk sC hCpi
  obtain ⟨st, h0, hH, hD, hE, hDex, hHt, hHlp, hOuts⟩ :=
    dispatch_op23_reducing_batch_settled_exists front hCpi hMag hStat hSeq hSetup B parse len opcode
  exact ⟨sC, sLoop, B, st, hCpi, hSetup, h0, hH, hD, hE, hDex, hHt, hHlp, hOuts⟩

end Percolator.Verify.TypedOp23SettledBatch

#print axioms Percolator.Verify.TypedOp23SettledBatch.batch_settle_settled_derived_exists
#print axioms Percolator.Verify.TypedOp23SettledBatch.dispatch_op23_reducing_batch_settled_exists
#print axioms Percolator.Verify.TypedOp23SettledBatch.dispatch_op23_reducing_batch_settled_of_cpiReady
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatch."
