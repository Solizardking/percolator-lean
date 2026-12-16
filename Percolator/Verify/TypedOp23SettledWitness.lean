import Percolator.Verify.TypedOp23SettledWitnessHyps
import Percolator.Verify.TypedOp23SettledWitnessK2

/-!
**Issue #145 Concrete Compiled Non-Vacuity Witness**:
Instantiates `dispatch_op23_reducing_batch_settled_exists` on `wState0` (real serialized Op 23
closing a winning Long with `M.kLong = K_ZERO + 10_000_000 > LL.entryK = K_ZERO`,
`LL.posPnl = 500 > 0`, `M.kShort = K_ZERO - 10_000_000 < LS.entryK = K_ZERO`, and off-mark
`execPrice = 1_001_000 > M.markPrice = 1_000_000`), proving real `Core.dispatch` & `Core.entrypoint`
execution and exact capital / `posPnl` / `lockedMm` changes for BOTH portfolios:
- Long Taker: `capital` `200_000 → 252_500` (`+52_500`), `posPnl` `500 → 0`, `totalLockedMm` `50_000 → 0`
- Short LP: `capital` `300_000 → 348_000` (`+48_000`), `totalLockedMm` `50_000 → 0`
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledBatch Percolator.Verify.TypedOp23SettledWitnessFixture
open Percolator.Verify.TypedOp23SettledWitnessVals Percolator.Verify.TypedOp23SettledWitnessOffer
open Percolator.Verify.TypedOp23SettledWitnessHyps

private def wParseStep : SvmStep (UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) :=
  parseIxOnly ACC_MEM_LO wState0

private def wParsed : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr :=
  match wParseStep with
  | .ok v _ => v
  | .err _ _ => (0, 0, ⟨0, 0⟩, 0)

private theorem wParse_ok :
    parseIxOnly ACC_MEM_LO wState0 =
      .ok (wParsed.1, wParsed.2.1, wParsed.2.2.1, wParsed.2.2.2) wState0 := by
  have hOk : (match wParseStep with | .ok _ _ => true | .err _ _ => false) = true := by
    decide +kernel
  unfold wParsed
  change wParseStep = _
  cases h : wParseStep with
  | ok v s' =>
    have hs : s' = wState0 := PureM.parseIxOnly ACC_MEM_LO wState0 v s' h
    subst hs
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

private theorem wPre0_facts :
    1 ≤ wParsed.2.2.1.len.toNat ∧
    wState0.readU8 wParsed.2.2.1.ptr = 23 ∧
    (Market.read wState0 (AccountView.dataPtr wOffer0.mkt)).kLong >
      (Leg.read wState0 (legPtrAt wFront.takerData 0)).entryK ∧
    (Leg.read wState0 (legPtrAt wFront.takerData 0)).posPnl = 500 ∧
    (Market.read wState0 (AccountView.dataPtr wOffer0.mkt)).kShort <
      (Leg.read wState0 (legPtrAt wFront.lpData 0)).entryK ∧
    (PortfolioHeader.read wState0 wFront.takerData).capital = 200000 ∧
    (PortfolioHeader.read wState0 wFront.lpData).capital = 300000 := by
  decide +kernel

/-- Abstract `k = 1` extraction from `dispatch_op23_reducing_batch_settled_exists` so concrete
    `SvmState` closures are never unfolded during pattern matching. -/
private theorem extract_k1_settled {input : Ptr} {s sM sC sLoop : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM)
    (hCpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hMag : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET)
    (hStat : sC.readU32 (f.mcData + AmmOff.status) = 0)
    (hSeq : sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (hSetup : matcherBackSetup f sC = .ok () sLoop)
    (B : BatchStep0Hyps f sLoop) (hk1 : f.k.toNat = 1)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let O := B.off ⟨0, B.hkPos⟩
    let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    ∃ sPost : SvmState,
      handleTradeWithMatcher input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧
      Core.entrypoint input s = (0, sPost) ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
        B.D0 O.M0 (batchHdrL B.Ht0 B.Hlp0 O.o.mode O.o.takerIsLong)
        (batchHdrS B.Ht0 B.Hlp0 O.o.mode O.o.takerIsLong) O.LL0 O.LS0 O.slotL O.slotS sPost := by
  obtain ⟨st, _, hHandler, hDisp, hEntry, _, _, _, hOuts⟩ :=
    dispatch_op23_reducing_batch_settled_exists front hCpi hMag hStat hSeq hSetup B parse len opcode
  obtain ⟨_, _, _, _, _, hOut0⟩ := hOuts ⟨0, B.hkPos⟩
  have hEq : st ⟨0 + 1, Nat.succ_lt_succ B.hkPos⟩ = st ⟨f.k.toNat, Nat.lt_succ_self _⟩ := by
    congr 1
    exact Fin.ext hk1.symm
  rw [hEq] at hOut0
  exact ⟨st ⟨f.k.toNat, Nat.lt_succ_self _⟩, hHandler, hDisp, hEntry, hOut0⟩

/-- Concrete closed non-vacuity witness for Issue #145:
    Executes real compiled `Core.dispatch` and `Core.entrypoint` Op 23 via
    `dispatch_op23_reducing_batch_settled_exists` on a winning Long with `kLong > entryK`,
    `posPnl = 500 > 0`, losing Short LP with `kShort < entryK`, and off-mark
    `execPrice = 1_001_000 > markPrice = 1_000_000`, proving exact capital & `posPnl` changes
    for BOTH portfolios. -/
theorem witness_op23_winning_long_settled :
    let mktPtr := AccountView.dataPtr wOffer0.mkt
    ∃ sPost : SvmState,
      (Market.read wState0 mktPtr).kLong > (Leg.read wState0 (legPtrAt wFront.takerData 0)).entryK ∧
      (Leg.read wState0 (legPtrAt wFront.takerData 0)).posPnl = 500 ∧
      (Market.read wState0 mktPtr).kShort < (Leg.read wState0 (legPtrAt wFront.lpData 0)).entryK ∧
      (PortfolioHeader.read wState0 wFront.takerData).capital = 200000 ∧
      (PortfolioHeader.read wState0 wFront.lpData).capital = 300000 ∧
      handleTradeWithMatcher ACC_MEM_LO wState0 = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO wState0 = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO wState0 = (0, sPost) ∧
      (PortfolioHeader.read sPost wFront.takerData).capital = 252500 ∧
      (PortfolioHeader.read sPost wFront.takerData).totalLockedMm = 0 ∧
      (Leg.read sPost (legPtrAt wFront.takerData 0)).posPnl = 0 ∧
      (Leg.read sPost (legPtrAt wFront.takerData 0)).active = 0 ∧
      (PortfolioHeader.read sPost wFront.lpData).capital = 348000 ∧
      (PortfolioHeader.read sPost wFront.lpData).totalLockedMm = 0 ∧
      (Leg.read sPost (legPtrAt wFront.lpData 0)).active = 0 := by
  dsimp only
  have hPre := wPre0_facts
  obtain ⟨sPost, hHandler, hDisp, hEntry, hOut0⟩ :=
    extract_k1_settled wFront_ok wCpi_ok wHdr_ok.1 wHdr_ok.2.1 wHdr_ok.2.2
      wSetup_ok wBatchHyps wK_eq_one wParse_ok hPre.1 hPre.2.1
  have hP0 := wStep0_px_fq ⟨0, wBatchHyps.hkPos⟩
  have hSl := wLoop_vals.2.2.2.2.2.2.2.2.1
  have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
  have hHL := hOut0.2.2.1
  have hHS := hOut0.2.2.2.1
  have hLL := hOut0.2.2.2.2.1
  have hLS := hOut0.2.2.2.2.2.1
  dsimp only [wBatchHyps] at hHL hHS hLL hLS
  rw [hP0.1] at hHL hHS
  rw [hP0.2, hSl] at hHL hHS hLL hLS
  dsimp only [wStep0Offer, offerLongPfl, offerShortPfl, batchHdrL, batchHdrS] at hHL hHS hLL hLS
  simp only [hBuys, Bool.false_eq_true, ↓reduceIte] at hHL hHS hLL hLS
  refine ⟨sPost, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1, hPre.2.2.2.2.2.2,
    hHandler, hDisp, hEntry, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHL]
    decide
  · rw [hHL]
    decide
  · rw [hLL]
    decide
  · rw [hLL]
    decide
  · rw [hHS]
    decide
  · rw [hHS]
    decide
  · rw [hLS]
    decide

end Percolator.Verify.TypedOp23SettledWitness

#print axioms Percolator.Verify.TypedOp23SettledWitness.witness_op23_winning_long_settled
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitness."
