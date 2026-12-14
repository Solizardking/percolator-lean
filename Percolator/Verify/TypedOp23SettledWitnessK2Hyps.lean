import Percolator.Verify.TypedOp23SettledWitnessK2Lock

/-!
Concrete `BatchStep0Hyps k2Front k2StateLoop` inhabitant for the Issue #145 `k = 2` off-mark
multi-offer witness (`TypedOp23SettledWitnessK2`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2Hyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledBatchModel
open Percolator.Verify.TypedOp23SettledBatchMktFrame Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledWitnessOffer Percolator.Verify.TypedOp23SettledWitnessK2Fix
open Percolator.Verify.TypedOp23SettledWitnessK2Vals Percolator.Verify.TypedOp23SettledWitnessK2Offer
open Percolator.Verify.TypedOp23SettledWitnessK2Lock

private theorem k2Slot : k2StateLoop.slot = 100 := k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k2Buys : offerTakerBuys 1 1 = false := rfl

def k2BatchHyps : BatchStep0Hyps k2Front k2StateLoop where
  hkPos := k2K_eq_two.symm ▸ by decide
  hkMax := k2K_eq_two.symm ▸ by decide
  room0 := by
    unfold StackRoom
    rw [k2K_eq_two, k2Loop_vals.2.2.1]
    exact ⟨by decide, by decide⟩
  align0 := k2Loop_vals.2.2.1.symm ▸ by decide
  ctxAbove := by
    rw [k2Loop_vals.2.2.1, k2Loop_vals.1]
    decide
  ctxHi := k2Loop_vals.1.symm ▸ by decide
  kInit := by
    rw [k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.1]
    exact k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  mktArrAbove := by
    rw [k2Loop_vals.1, k2Loop_vals.2.1]
    decide
  mktArrHi := by
    rw [k2K_eq_two, k2Loop_vals.2.1]
    decide
  D0 := k2D0
  Ht0 := k2Ht0
  Hlp0 := k2Hlp0
  dRd0 := k2Prefix_ok.2.2.2.2.2.2.2.1.symm ▸ k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  htRd0 := k2Prefix_ok.2.2.2.2.2.2.2.2.1.symm ▸ k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hlpRd0 := k2Prefix_ok.2.2.2.2.2.2.2.2.2.1.symm ▸ k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  off := k2Step0Offer
  mktDisj := k2PairNe
    (fun _ _ hi hj => by
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer_eq1 hj, k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
    (fun _ _ hi hj => by
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer_eq0 hj, k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
  midDisj := k2PairNe
    (fun _ _ hi hj => by
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer_eq1 hj, k2Step0Offer0, k2Step0Offer1]
      decide)
    (fun _ _ hi hj => by
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer_eq0 hj, k2Step0Offer0, k2Step0Offer1]
      decide)
  slotDisjTaker := k2PairNe
    (fun _ _ hi hj => by
      simp only [BatchStep0Offer.takerSlot, k2Step0Offer_eq0 hi, k2Step0Offer_eq1 hj,
        k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
    (fun _ _ hi hj => by
      simp only [BatchStep0Offer.takerSlot, k2Step0Offer_eq1 hi, k2Step0Offer_eq0 hj,
        k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
  slotDisjLp := k2PairNe
    (fun _ _ hi hj => by
      simp only [BatchStep0Offer.lpSlot, k2Step0Offer_eq0 hi, k2Step0Offer_eq1 hj,
        k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
    (fun _ _ hi hj => by
      simp only [BatchStep0Offer.lpSlot, k2Step0Offer_eq1 hi, k2Step0Offer_eq0 hj,
        k2Step0Offer0, k2Step0Offer1, k2Offer0, k2Offer1]
      decide)
  ixNotWall := k2Fin2
    (fun _ hi _ hx => by
      simp only [k2Step0Offer_eq0 hi, hi, k2Step0Offer0, k2Offer0] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
    (fun _ hi _ hx => by
      simp only [k2Step0Offer_eq1 hi, hi, k2Step0Offer1, k2Offer1] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
  mcNotWall := k2Fin2
    (fun _ hi _ hx => by
      rw [k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.1, hi] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
    (fun _ hi _ hx => by
      rw [k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.1, hi] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
  mktKeyNotWall := k2Fin2
    (fun _ hi _ hx => by
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
    (fun _ hi _ hx => by
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1] at hx
      exact k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx)
  settleL := k2Fin2
    (fun _ hi => by
      simp only [hi, batchFold_zero, k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, offerTakerBuys]
      decide)
    (fun _ hi => by
      simp only [hi, k2Fold1_eq, k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, offerTakerBuys]
      decide)
  settleS := k2Fin2
    (fun _ hi => by
      simp only [hi, batchFold_zero, k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys]
      decide)
    (fun _ hi => by
      simp only [hi, k2Fold1_eq, k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys]
      decide)
  fullMmL := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, offerTakerBuys, k2Slot]
      decide)
  fullImL := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, offerTakerBuys, k2Slot]
      decide)
  fullMmS := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  fullImS := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  fitsRedL := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  fitsRedS := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  payS := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.1, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.1, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  recvL := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.1, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.1, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  payL := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.1, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.1, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  recvS := k2Fin2
    (fun i hi => by
      simp only [hi, batchFold_zero, (k2Step0_px_fq i).1 hi |>.1, (k2Step0_px_fq i).1 hi |>.2]
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
    (fun i hi => by
      simp only [hi, k2Fold1_eq, (k2Step0_px_fq i).2 hi |>.1, (k2Step0_px_fq i).2 hi |>.2]
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, batchHdrL, batchHdrS, offerTakerBuys, k2Slot]
      decide)
  multiGateL := k2Fin2
    (fun i hi _ hLt => by
      rw [(k2Step0_px_fq i).1 hi |>.1] at hLt
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0] at hLt
      exact absurd hLt (by decide))
    (fun i hi _ _ t hSpF _ _ _ hLt' _ _ hDone hUnt => by
      have hSpT : t.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
        Nat.le_trans hSpF (by
          simp only [k2Step0Offer_eq1 hi, k2Step0Offer1]
          decide)
      have hPfL : PFrame k2DDataV (AccountView.dataPtr k2Mkt2AccV) k2TakerDataV :=
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hP := (k2Step0_px_fq i).2 hi
      simp only [hi, k2Fold1_eq, hP.1, hP.2] at hLt' ⊢
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1, k2Offer1, offerLongPfl, batchHdrL, batchHdrS,
        k2Buys, Bool.false_eq_true, ↓reduceIte, k2Prefix_ok.2.2.2.2.2.2.2.2.1, k2Slot] at hLt' hDone hUnt ⊢
      refine ⟨by decide, by decide, hSpT, fun t' hBel j hj hAct hSide => ?_⟩
      have hMemEq : MemStackOr t t' (fun _ => False) := fun x hx =>
        hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpT)) Or.inr)
      have hLegEq : Leg.read t' (legPtrAt k2TakerDataV j) = Leg.read t (legPtrAt k2TakerDataV j) :=
        Leg.read_eq_of_memStackOr (hPfL.leg hj).vl hMemEq fun _ _ h => h
      by_cases hj0 : j = 0
      · subst hj0
        have h0lt : (0 : Nat) < k2Front.k.toNat := k2K_eq_two.symm ▸ by decide
        have hD0 := hDone ⟨0, h0lt⟩ (by
          change 0 < i.val
          omega)
        have hP0 := (k2Step0_px_fq ⟨0, h0lt⟩).1 rfl
        simp only [BatchStep0Offer.takerSlot, batchPostTakerLeg, BatchStep0Offer.toFold, batchFold_zero,
          hP0.2] at hD0
        simp only [k2Step0Offer_eq0 (i := ⟨0, h0lt⟩) rfl, k2Step0Offer0, k2Offer0, k2Buys,
          Bool.false_eq_true, ↓reduceIte, batchHdrL, batchHdrS] at hD0
        rw [hLegEq, hD0] at hSide
        exact absurd (by decide) hSide
      · by_cases hj1 : j = 1
        · subst hj1
          rw [hLegEq, hLt'] at hSide
          exact absurd (by decide) hSide
        · rw [hLegEq, hUnt j hj (k2Fin2 (fun _ hr _ => by
            simp only [BatchStep0Offer.takerSlot, k2Step0Offer_eq0 hr, k2Step0Offer0, k2Offer0,
              k2Buys, Bool.false_eq_true, ↓reduceIte]
            exact Ne.symm hj0) (fun _ hr _ => by
            simp only [BatchStep0Offer.takerSlot, k2Step0Offer_eq1 hr, k2Step0Offer1, k2Offer1,
              k2Buys, Bool.false_eq_true, ↓reduceIte]
            exact Ne.symm hj1)), k2InactTaker hj hj0 hj1] at hAct
          exact absurd rfl hAct)
  multiGateS := k2Fin2
    (fun i hi _ _ t hSpF hFr hMem hPt hLt' _ hOther _ hUnt => by
      have h1lt : (1 : Nat) < k2Front.k.toNat := k2K_eq_two.symm ▸ by decide
      have hM2 := hOther.2 ⟨1, h1lt⟩ (by
        change i.val < 1
        omega)
      simp only [BatchStep0Offer.toFold, k2Step0Offer_eq1 (i := ⟨1, h1lt⟩) rfl,
        k2Step0Offer1, k2Offer1] at hM2
      have hP := (k2Step0_px_fq i).1 hi
      simp only [hi, batchFold_zero, hP.1, hP.2] at hPt hLt' ⊢
      simp only [k2Step0Offer_eq0 hi, k2Step0Offer0, k2Offer0, offerShortPfl, batchHdrL, batchHdrS,
        k2Buys, Bool.false_eq_true, ↓reduceIte, k2Prefix_ok.2.2.2.2.2.2.2.2.2.1, k2Slot,
        k2Loop_vals.1] at hSpF hFr hMem hPt hLt' hUnt ⊢
      have hL1Eq : Leg.read t (legPtrAt k2LpDataV 1) = k2LS1 :=
        (hUnt 1 (by decide) fun r hr => by
          have hr0 : r.val = 0 := by omega
          simp only [BatchStep0Offer.lpSlot, k2Step0Offer_eq0 hr0, k2Step0Offer0, k2Offer0,
            k2Buys, Bool.false_eq_true, ↓reduceIte]
          decide).trans k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hMem' : MemBelowBoundOr k2CtxBufV.toNat k2StateLoop t
          (BatchWall k2Front.dData k2Front.takerData k2Front.lpData
            (fun r : Fin k2Front.k.toNat => AccountView.dataPtr (k2Step0Offer r).o.mkt)) := by
        rwa [k2Prefix_ok.2.2.2.2.2.2.2.2.2.1]
      refine ⟨by decide, by decide, k2Lp_locked_mkt2 hSpF hFr hMem' hPt rfl (by
        rw [hLt']
        decide) hL1Eq hM2 fun j hj hj0 hj1 => by
        rw [hUnt j hj fun r hr => by
          have hr0 : r.val = 0 := by omega
          simp only [BatchStep0Offer.lpSlot, k2Step0Offer_eq0 hr0, k2Step0Offer0, k2Offer0,
            k2Buys, Bool.false_eq_true, ↓reduceIte]
          exact Ne.symm hj0]
        exact k2InactLp hj hj0 hj1⟩)
    (fun i hi _ hGt => by
      rw [(k2Step0_px_fq i).2 hi |>.1] at hGt
      simp only [k2Step0Offer_eq1 hi, k2Step0Offer1] at hGt
      exact absurd hGt (by decide))

end Percolator.Verify.TypedOp23SettledWitnessK2Hyps

#print axioms Percolator.Verify.TypedOp23SettledWitnessK2Hyps.k2BatchHyps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2Hyps."
