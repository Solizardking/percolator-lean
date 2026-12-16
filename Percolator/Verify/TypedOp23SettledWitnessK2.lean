import Percolator.Verify.TypedOp23SettledWitnessK2Hyps

/-!
**Issue #145 Concrete `k = 2` Off-Mark Multi-Offer Witness (`TypedOp23SettledWitnessK2`)**:
Instantiates `dispatch_op23_reducing_batch_settled_exists` on `k2State0` (`k = 2` distinct markets
in ONE Op 23 `TradeWithMatcher` transaction):
- Offer 0 (Market 1, off-mark `execPrice = 1_001_000 > markPrice = 1_000_000`): fires `multiGateS`
  on LP while LP still holds its active sibling leg on Market 2 (discharged via `BatchOtherMkts.2`).
- Offer 1 (Market 2, off-mark `execPrice = 999_000 < markPrice = 1_000_000`): fires `multiGateL`
  on Taker after Offer 0 closed slot 0.
Proves real `Core.dispatch` & `Core.entrypoint` execution and exact post-batch capital,
`totalLockedMm = 0`, and closed legs for BOTH portfolios.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledBatch
open Percolator.Verify.TypedOp23SettledWitnessK2Fix Percolator.Verify.TypedOp23SettledWitnessK2Vals
open Percolator.Verify.TypedOp23SettledWitnessK2Offer Percolator.Verify.TypedOp23SettledWitnessK2Lock
open Percolator.Verify.TypedOp23SettledWitnessK2Hyps

/-- Abstract `k = 2` extraction from `dispatch_op23_reducing_batch_settled_exists` so concrete
    `SvmState` closures are never unfolded during pattern matching. -/
private theorem extract_k2_settled {input : Ptr} {s sM sC sLoop : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM)
    (hCpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hMag : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET)
    (hStat : sC.readU32 (f.mcData + AmmOff.status) = 0)
    (hSeq : sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (hSetup : matcherBackSetup f sC = .ok () sLoop)
    (B : BatchStep0Hyps f sLoop) (hk2 : f.k.toNat = 2)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let h1lt : 1 < f.k.toNat := hk2.symm ▸ by decide
    let O1 := B.off ⟨1, h1lt⟩
    let pre1 := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) 1 (Nat.le_of_lt h1lt)
    let stFin := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) f.k.toNat (Nat.le_refl _)
    let pL1 := offerLongPfl f.takerData f.lpData O1.o.mode O1.o.takerIsLong
    let pS1 := offerShortPfl f.takerData f.lpData O1.o.mode O1.o.takerIsLong
    ∃ sPost : SvmState,
      handleTradeWithMatcher input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧
      Core.entrypoint input s = (0, sPost) ∧
      PortfolioHeader.read sPost f.takerData = stFin.2.1 ∧
      PortfolioHeader.read sPost f.lpData = stFin.2.2 ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr O1.o.mkt) pL1 pS1 O1.fq0 O1.px0 sLoop.slot
        pre1.1 O1.M0 (batchHdrL pre1.2.1 pre1.2.2 O1.o.mode O1.o.takerIsLong)
        (batchHdrS pre1.2.1 pre1.2.2 O1.o.mode O1.o.takerIsLong) O1.LL0 O1.LS0 O1.slotL O1.slotS sPost := by
  obtain ⟨st, _, hHandler, hDisp, hEntry, _, hHtEnd, hHlpEnd, hOuts⟩ :=
    dispatch_op23_reducing_batch_settled_exists front hCpi hMag hStat hSeq hSetup B parse len opcode
  have h1lt : 1 < f.k.toNat := hk2.symm ▸ by decide
  obtain ⟨_, _, _, _, _, hOut1⟩ := hOuts ⟨1, h1lt⟩
  have hEq : st ⟨1 + 1, Nat.succ_lt_succ h1lt⟩ = st ⟨f.k.toNat, Nat.lt_succ_self _⟩ := by
    congr 1
    exact Fin.ext hk2.symm
  rw [hEq] at hOut1
  exact ⟨st ⟨f.k.toNat, Nat.lt_succ_self _⟩, hHandler, hDisp, hEntry, hHtEnd, hHlpEnd, hOut1⟩

/-- **Issue #145 Concrete `k = 2` Off-Mark Multi-Offer Witness**:
    Executes real compiled `Core.dispatch` & `Core.entrypoint` Op 23 on `k2State0` (`k = 2` offers
    on two distinct markets, BOTH off-mark: Offer 0 at `1_001_000 > mark` firing `multiGateS`
    against LP's active Market 2 sibling leg, Offer 1 at `999_000 < mark` firing `multiGateL`). -/
theorem witness_op23_k2_multi_offer_settled :
    ∃ sPost : SvmState,
      handleTradeWithMatcher ACC_MEM_LO k2State0 = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO k2State0 = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO k2State0 = (0, sPost) ∧
      (PortfolioHeader.read sPost k2TakerDataV).capital = 277000 ∧
      (PortfolioHeader.read sPost k2TakerDataV).totalLockedMm = 0 ∧
      (Leg.read sPost (legPtrAt k2TakerDataV 1)).active = 0 ∧
      (PortfolioHeader.read sPost k2LpDataV).capital = 373500 ∧
      (PortfolioHeader.read sPost k2LpDataV).totalLockedMm = 0 ∧
      (Leg.read sPost (legPtrAt k2LpDataV 1)).active = 0 := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  obtain ⟨sPost, hHandler, hDisp, hEntry, hHtEnd, hHlpEnd, hOut1⟩ :=
    extract_k2_settled k2Front_ok k2Cpi_ok hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
      k2Setup_ok k2BatchHyps k2K_eq_two k2Parse_ok
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1lt : (1 : Nat) < k2Front.k.toNat := k2K_eq_two.symm ▸ by decide
  have hP1 := (k2Step0_px_fq ⟨1, h1lt⟩).2 rfl
  have hBuys : offerTakerBuys 1 1 = false := rfl
  have hFold2 : batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold)
      k2Front.k.toNat (Nat.le_refl _) =
      batchStepState (batchStepState k2D0 k2Ht0 k2Hlp0 k2M1 k2LL0 k2LS0 1 1 1000000 1001000 100).1
        (batchStepState k2D0 k2Ht0 k2Hlp0 k2M1 k2LL0 k2LS0 1 1 1000000 1001000 100).2.1
        (batchStepState k2D0 k2Ht0 k2Hlp0 k2M1 k2LL0 k2LS0 1 1 1000000 1001000 100).2.2
        k2M2 k2LL1 k2LS1 1 1 500000 999000 100 := by
    have h2 : batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold)
        k2Front.k.toNat (Nat.le_refl _) =
        batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold) 2
          (k2K_eq_two.symm ▸ Nat.le_refl 2) := by
      have hGen : ∀ (n : Nat) (hn : n ≤ k2Front.k.toNat), n = 2 →
          batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold) n hn =
          batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold) 2
            (k2K_eq_two.symm ▸ Nat.le_refl 2) := fun n hn he => by
        subst he
        rfl
      exact hGen _ _ k2K_eq_two
    rw [h2, batchFold_succ, k2Fold1_eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    unfold BatchStep0Offer.toFold
    rw [hP1.1, hP1.2]
    simp only [k2Step0Offer_eq1 (i := ⟨1, h1lt⟩) rfl, k2Step0Offer1, k2Offer1]
  dsimp only [k2BatchHyps] at hHtEnd hHlpEnd
  rw [hp.2.2.2.2.2.2.2.2.1] at hHtEnd
  rw [hp.2.2.2.2.2.2.2.2.2.1] at hHlpEnd
  have hHtF := hHtEnd.trans (congrArg (fun x => x.2.1) hFold2)
  have hHlpF := hHlpEnd.trans (congrArg (fun x => x.2.2) hFold2)
  have hLL1 := hOut1.2.2.2.2.1
  have hLS1 := hOut1.2.2.2.2.2.1
  dsimp only [k2BatchHyps] at hLL1 hLS1
  rw [k2Fold1_eq, hP1.2, hp.2.2.2.2.2.2.2.2.2.2.2.2.1] at hLL1 hLS1
  simp only [k2Step0Offer_eq1 (i := ⟨1, h1lt⟩) rfl, k2Step0Offer1, k2Offer1,
    offerLongPfl, offerShortPfl, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1] at hLL1 hLS1
  refine ⟨sPost, hHandler, hDisp, hEntry, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHtF]
    decide
  · rw [hHtF]
    decide
  · rw [hLL1]
    decide
  · rw [hHlpF]
    decide
  · rw [hHlpF]
    decide
  · rw [hLS1]
    decide

end Percolator.Verify.TypedOp23SettledWitnessK2

#print axioms Percolator.Verify.TypedOp23SettledWitnessK2.witness_op23_k2_multi_offer_settled
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2."
