import Percolator.Verify.AbstractOp23SettledWitnessK2Hyps

/-!
**Issue #145 Concrete `k = 2` Off-Mark Multi-Offer Witness (`AbstractOp23SettledWitnessK2`)**:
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

namespace Percolator.Verify.AbstractOp23SettledWitnessK2

open LeanSVM LeanSVM.Input Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledBatchModel
open Percolator.Verify.AbstractOp23SettledBatchHyps Percolator.Verify.AbstractOp23SettledBatch
open Percolator.Verify.AbstractOp23SettledWitnessK2Fix Percolator.Verify.AbstractOp23SettledWitnessK2Vals
open Percolator.Verify.AbstractOp23SettledWitnessK2Offer Percolator.Verify.AbstractOp23SettledWitnessK2Lock
open Percolator.Verify.AbstractOp23SettledWitnessK2Hyps

/-- Last-offer extraction from `dispatch_op23_reducing_batch_settled_exists` for a batch of `m + 1`
    offers (final headers against the `m + 1`-step fold, exact outcome of offer `m`), stated abstractly
    so concrete `SvmState` closures are never unfolded during pattern matching. -/
theorem batch_settled_last_offer {input : Ptr} {s sM sC sLoop : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM)
    (hCpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hMag : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET)
    (hStat : sC.readU32 (f.mcData + AmmOff.status) = 0)
    (hSeq : sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq)
    (hSetup : matcherBackSetup f sC = .ok () sLoop)
    (B : BatchStep0Hyps f sLoop) {m : Nat} (hk : f.k.toNat = m + 1)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let hlt : m < f.k.toNat := hk.symm ▸ Nat.lt_succ_self m
    let O := B.off ⟨m, hlt⟩
    let pre := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) m (Nat.le_of_lt hlt)
    let stFin := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) (m + 1) (Nat.le_of_eq hk.symm)
    let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    ∃ sPost : SvmState,
      handleTradeWithMatcher input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧
      Core.entrypoint input s = (0, sPost) ∧
      PortfolioHeader.read sPost f.takerData = stFin.2.1 ∧
      PortfolioHeader.read sPost f.lpData = stFin.2.2 ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
        pre.1 O.M0 (batchHdrL pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong)
        (batchHdrS pre.2.1 pre.2.2 O.o.mode O.o.takerIsLong) O.LL0 O.LS0 O.slotL O.slotS sPost := by
  obtain ⟨st, _, hHandler, hDisp, hEntry, _, hHtEnd, hHlpEnd, hOuts⟩ :=
    dispatch_op23_reducing_batch_settled_exists front hCpi hMag hStat hSeq hSetup B parse len opcode
  have hlt : m < f.k.toNat := hk.symm ▸ Nat.lt_succ_self m
  obtain ⟨_, _, _, _, _, hOut⟩ := hOuts ⟨m, hlt⟩
  have hEq : st ⟨m + 1, Nat.succ_lt_succ hlt⟩ = st ⟨f.k.toNat, Nat.lt_succ_self _⟩ := by
    congr 1
    exact Fin.ext hk.symm
  have hFin : ∀ (j : Nat) (hj : j ≤ f.k.toNat), j = m + 1 →
      batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) j hj =
      batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) (m + 1) (Nat.le_of_eq hk.symm) :=
    fun j hj he => by
      subst he
      rfl
  rw [hEq] at hOut
  rw [hFin _ _ hk] at hHtEnd hHlpEnd
  exact ⟨st ⟨f.k.toNat, Nat.lt_succ_self _⟩, hHandler, hDisp, hEntry, hHtEnd, hHlpEnd, hOut⟩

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
    batch_settled_last_offer (m := 1) k2Front_ok k2Cpi_ok hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
      k2Setup_ok k2BatchHyps k2K_eq_two k2Parse_ok
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1lt : (1 : Nat) < k2Front.k.toNat := k2K_eq_two.symm ▸ by decide
  have hP1 := (k2Step0_px_fq ⟨1, h1lt⟩).2 rfl
  have hBuys : offerTakerBuys 1 1 = false := rfl
  have hLL1 := hOut1.2.2.2.2.1
  have hLS1 := hOut1.2.2.2.2.2.1
  dsimp only [k2BatchHyps] at hHtEnd hHlpEnd hLL1 hLS1
  rw [batchFold_succ, k2Fold1_eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.1] at hHtEnd hHlpEnd
  unfold BatchStep0Offer.toFold at hHtEnd hHlpEnd
  rw [hP1.1, hP1.2] at hHtEnd hHlpEnd
  rw [k2Fold1_eq, hP1.2, hp.2.2.2.2.2.2.2.2.2.2.2.2.1] at hLL1 hLS1
  simp only [k2Step0Offer_eq1 (i := ⟨1, h1lt⟩) rfl, k2Step0Offer1, k2Offer1,
    offerLongPfl, offerShortPfl, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1] at hHtEnd hHlpEnd hLL1 hLS1
  exact ⟨sPost, hHandler, hDisp, hEntry, hHtEnd ▸ by decide, hHtEnd ▸ by decide, hLL1 ▸ by decide,
    hHlpEnd ▸ by decide, hHlpEnd ▸ by decide, hLS1 ▸ by decide⟩

end Percolator.Verify.AbstractOp23SettledWitnessK2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledWitnessK2."
