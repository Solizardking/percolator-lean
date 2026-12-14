import Percolator.Verify.TypedOp23SettledWitnessOffer

/-!
Concrete closed `BatchStep0Hyps wFront wStateLoop` inhabitant for the Issue #145 winning-long
Op 23 witness (`M.kLong > LL.entryK`, `LL.posPnl = 500 > 0`, `M.kShort < LS.entryK`, off-mark
`execPrice = 1_001_000 > M.markPrice = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledWitnessFixture Percolator.Verify.TypedOp23SettledWitnessVals
open Percolator.Verify.TypedOp23SettledWitnessOffer

def wBatchHyps : BatchStep0Hyps wFront wStateLoop where
  hkPos := by
    rw [wK_eq_one]
    decide
  hkMax := by
    rw [wK_eq_one]
    decide
  room0 := by
    unfold StackRoom
    rw [wK_eq_one, wLoop_vals.2.2.2.2.2.2.2.1]
    exact ⟨by decide, by decide⟩
  align0 := by
    rw [wLoop_vals.2.2.2.2.2.2.2.1]
    decide
  ctxAbove := by
    rw [wLoop_vals.2.2.2.2.2.2.2.1, wLoop_vals.2.2.2.2.1]
    decide
  ctxHi := by
    rw [wLoop_vals.2.2.2.2.1]
    decide
  kInit := by
    rw [wLoop_vals.2.2.2.2.1, wLoop_vals.2.2.2.2.2.2.1]
    exact wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.1
  mktArrAbove := by
    rw [wLoop_vals.2.2.2.2.1, wLoop_vals.2.2.2.2.2.1]
    decide
  mktArrHi := by
    rw [wK_eq_one, wLoop_vals.2.2.2.2.2.1]
    decide
  D0 := wD0Val
  Ht0 := wHt0Val
  Hlp0 := wHlp0Val
  dRd0 := wLoop_vals.1.symm ▸ wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  htRd0 := wLoop_vals.2.1.symm ▸ wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hlpRd0 := wLoop_vals.2.2.1.symm ▸ wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  off := wStep0Offer
  mktDisj := fun i j hNe => absurd (Fin.ext ((wFin_zero i).trans (wFin_zero j).symm)) hNe
  midDisj := fun i j hNe => absurd (Fin.ext ((wFin_zero i).trans (wFin_zero j).symm)) hNe
  slotDisjTaker := fun i j hNe => absurd (Fin.ext ((wFin_zero i).trans (wFin_zero j).symm)) hNe
  slotDisjLp := fun i j hNe => absurd (Fin.ext ((wFin_zero i).trans (wFin_zero j).symm)) hNe
  ixNotWall := fun i _ hx => by
    dsimp only [wStep0Offer, wOffer0] at hx
    rw [wFin_zero i] at hx
    exact wNotWall (by decide) (by decide) (by decide) (by decide) hx
  mcNotWall := fun i _ hx => by
    rw [wLoop_vals.2.2.2.1, wFin_zero i] at hx
    exact wNotWall (by decide) (by decide) (by decide) (by decide) hx
  mktKeyNotWall := fun i _ hx => by
    dsimp only [wStep0Offer, wOffer0] at hx
    exact wNotWall (by decide) (by decide) (by decide) (by decide) hx
  settleL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  settleS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fullMmL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    dsimp only
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fullImL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    dsimp only
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fullMmS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fullImS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fitsRedL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  fitsRedS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  payS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).1, (wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  recvL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).1, (wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  payL := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).1, (wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  recvS := fun i => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    rw [(wStep0_px_fq i).1, (wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
    dsimp only [wStep0Offer]
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
    decide
  multiGateL := fun i _ hLt => by
    rw [(wStep0_px_fq i).1] at hLt
    dsimp only [wStep0Offer] at hLt
    exact absurd hLt (by decide)
  multiGateS := fun i _ _ t hSpF _ _ _ hLt' _ _ _ hUnt => by
    have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
    have hSpT : t.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans hSpF (by
        dsimp only [wStep0Offer]
        decide)
    have hPfS : PFrame wDDataV (AccountView.dataPtr wMktAccV) wLpDataV :=
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    rw [(wStep0_px_fq i).1]
    rw [(wStep0_px_fq i).2, wLoop_vals.2.2.2.2.2.2.2.2.1] at hLt' ⊢
    dsimp only [wStep0Offer, offerShortPfl] at hLt' hUnt ⊢
    simp only [wFin_zero i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte,
      wLoop_vals.2.2.1] at hLt' hUnt ⊢
    refine ⟨by decide, by decide, hSpT, fun t' hBel j hj hAct hSide => ?_⟩
    have hMemEq : MemStackOr t t' (fun _ => False) := fun x hx =>
      hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpT)) Or.inr)
    have hLegEq : Leg.read t' (legPtrAt wLpDataV j) = Leg.read t (legPtrAt wLpDataV j) :=
      Leg.read_eq_of_memStackOr (hPfS.leg hj).vl hMemEq fun _ _ h => h
    by_cases hj0 : j = 0
    · subst hj0
      rw [hLegEq, hLt'] at hSide
      exact absurd (by decide) hSide
    · have hEqLoop := hUnt j hj fun r _ => by
        dsimp only [BatchStep0Offer.lpSlot, wStep0Offer]
        simp only [hBuys, Bool.false_eq_true, ↓reduceIte]
        exact Ne.symm hj0
      rw [hLegEq, hEqLoop] at hAct
      have hV := wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hJ : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
          j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases hJ with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact absurd (show j = 0 from UInt64.toNat_inj.mp h0) hj0
      · exact absurd hV.1 ((show j = 1 from UInt64.toNat_inj.mp h1) ▸ hAct)
      · exact absurd hV.2.1 ((show j = 2 from UInt64.toNat_inj.mp h2) ▸ hAct)
      · exact absurd hV.2.2.1 ((show j = 3 from UInt64.toNat_inj.mp h3) ▸ hAct)
      · exact absurd hV.2.2.2.1 ((show j = 4 from UInt64.toNat_inj.mp h4) ▸ hAct)
      · exact absurd hV.2.2.2.2.1 ((show j = 5 from UInt64.toNat_inj.mp h5) ▸ hAct)
      · exact absurd hV.2.2.2.2.2.1 ((show j = 6 from UInt64.toNat_inj.mp h6) ▸ hAct)
      · exact absurd hV.2.2.2.2.2.2 ((show j = 7 from UInt64.toNat_inj.mp h7) ▸ hAct)

end Percolator.Verify.TypedOp23SettledWitnessHyps

#print axioms Percolator.Verify.TypedOp23SettledWitnessHyps.wBatchHyps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessHyps."
