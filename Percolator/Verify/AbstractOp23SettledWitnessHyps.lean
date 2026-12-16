import Percolator.Verify.AbstractOp23SettledWitnessOffer

/-!
Concrete closed `BatchStep0Hyps wFront wStateLoop` inhabitant for the Issue #145 winning-long
Op 23 witness (`M.kLong > LL.entryK`, `LL.posPnl = 500 > 0`, `M.kShort < LS.entryK`, off-mark
`execPrice = 1_001_000 > M.markPrice = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledWitnessHyps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23SettledBatchModel Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledWitnessFixture Percolator.Verify.AbstractOp23SettledWitnessVals
open Percolator.Verify.AbstractOp23SettledWitnessOffer

/-- Closes a per-offer numeric obligation of `BatchStep0Hyps`: rewrite the quote and stack reads to their
    literals, collapse the `k = 1` fold at offer `0`, then decide the closed arithmetic fact. -/
local macro "w_fold" i:ident : tactic => `(tactic| (
  have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
  dsimp only
  try rw [(wStep0_px_fq $i).1]
  try rw [(wStep0_px_fq $i).2, wLoop_vals.2.2.2.2.2.2.2.2.1]
  dsimp only [wStep0Offer]
  simp only [wFin_zero $i, batchFold, batchHdrL, batchHdrS, hBuys, Bool.false_eq_true, ↓reduceIte]
  decide))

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
  align0 := wLoop_vals.2.2.2.2.2.2.2.1 ▸ by decide
  ctxAbove := wLoop_vals.2.2.2.2.2.2.2.1 ▸ wLoop_vals.2.2.2.2.1 ▸ by decide
  ctxHi := wLoop_vals.2.2.2.2.1 ▸ by decide
  kInit := by
    rw [wLoop_vals.2.2.2.2.1, wLoop_vals.2.2.2.2.2.2.1]
    exact wLoop_vals.2.2.2.2.2.2.2.2.2.2.2.2.1
  mktArrAbove := wLoop_vals.2.2.2.2.1 ▸ wLoop_vals.2.2.2.2.2.1 ▸ by decide
  mktArrHi := wK_eq_one ▸ wLoop_vals.2.2.2.2.2.1 ▸ by decide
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
  settleL := fun i => by w_fold i
  settleS := fun i => by w_fold i
  fullMmL := fun i => by w_fold i
  fullImL := fun i => by w_fold i
  fullMmS := fun i => by w_fold i
  fullImS := fun i => by w_fold i
  fitsRedL := fun i => by w_fold i
  fitsRedS := fun i => by w_fold i
  payS := fun i => by w_fold i
  recvL := fun i => by w_fold i
  payL := fun i => by w_fold i
  recvS := fun i => by w_fold i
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
      have hJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        simp only [UInt64.toNat_inj.symm, UInt64.reduceToNat]
        omega
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hj0
      all_goals exact absurd (by simp only [hV]) hAct

end Percolator.Verify.AbstractOp23SettledWitnessHyps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledWitnessHyps."
