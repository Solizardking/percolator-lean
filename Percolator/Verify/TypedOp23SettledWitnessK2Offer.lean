import Percolator.Verify.TypedOp23SettledWitnessK2Vals

/-!
Concrete `BatchStep0Offer k2Front k2StateLoop` inhabitants for Offer 0 (Market 1, `execPrice = 1_001_000`)
and Offer 1 (Market 2, `execPrice = 999_000`) in the Issue #145 `k = 2` witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2Offer

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledBatchHyps Percolator.Verify.TypedOp23SettledWitnessOffer
open Percolator.Verify.TypedOp23SettledWitnessK2Fix Percolator.Verify.TypedOp23SettledWitnessK2Vals

def k2Step0Offer0 (i : Fin k2Front.k.toNat) (hi : i.val = 0) : BatchStep0Offer k2Front k2StateLoop i :=
  let hp := k2Prefix_ok
  let hv := k2Loop_vals
  have hPx : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16) = 1001000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFq : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16 + 8) = 1000000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  { o := k2Offer0, read0 := hi ▸ k2Offer0_read, count0 := hp.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    ctx0 := hp.2.2.2.2.2.2.2.2.2.2.1.symm, mktArr0 := hv.2.1.symm, modeOk := Or.inl rfl,
    argsAbove := hv.2.2.1.symm ▸ Nat.le_refl _, argsBound := hv.1.symm ▸ by decide,
    freshCtx := k2FreshCtxV, freshRd0 := hv.2.2.2.2.1, freshNz := by decide,
    freshAbove := by decide, freshHi := hv.1.symm ▸ by decide,
    pxRange0 := hPx.symm ▸ ⟨by decide, by decide⟩, fqRange0 := hFq.symm ▸ ⟨by decide, by decide⟩,
    limitOk0 := hPx.symm ▸ by
      unfold offerLimitOk
      decide,
    M0 := k2M1, LL0 := k2LL0, LS0 := k2LS0, slotL := 0, slotS := 0, hiL := by decide, hiS := by decide,
    quad := by
      have hB : offerTakerBuys k2Offer0.mode k2Offer0.takerIsLong = false := rfl
      simp only [offerLongPfl, offerShortPfl, hB, Bool.false_eq_true, ↓reduceIte,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    mRd0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lRd0 := hp.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sRd0 := hp.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    findL0 := hp.2.2.2.2.2.2.2.2.1.symm ▸
      k2FindLeg0 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl,
    findS0 := hp.2.2.2.2.2.2.2.2.2.1.symm ▸
      k2FindLeg0 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl,
    mktKeyL0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyS0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyValid := by decide, mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1,
    ixValid := by
      rw [hi]
      decide,
    ixNotStack := fun _ hx => Nat.le_trans (by
      rw [hi]
      decide) hx.1,
    mcValid := by
      rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
      decide,
    mcNotStack := fun _ hx => Nat.le_trans (by
      rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
      decide) hx.1,
    statusOk := Or.inl rfl,
    actL := by decide, actS := by decide, sideL := rfl, sideS := rfl,
    oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
    mktL := by decide, mktS := by decide,
    leL := by
      rw [hFq]
      decide
    leS := by
      rw [hFq]
      decide
    remPosL := by
      rw [hFq]
      decide
    remPosS := by
      rw [hFq]
      decide
    cntL := by
      rw [hFq]
      decide
    cntS := by
      rw [hFq]
      decide
    clampOk := by
      rw [hPx]
      decide
    sprBound := by
      rw [hPx, hFq]
      decide }

def k2Step0Offer1 (i : Fin k2Front.k.toNat) (hi : i.val = 1) : BatchStep0Offer k2Front k2StateLoop i :=
  let hp := k2Prefix_ok
  let hv := k2Loop_vals
  have hPx : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16) = 999000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFq : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16 + 8) = 500000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  { o := k2Offer1, read0 := hi ▸ k2Offer1_read, count0 := hp.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    ctx0 := hp.2.2.2.2.2.2.2.2.2.2.1.symm, mktArr0 := hv.2.1.symm, modeOk := Or.inl rfl,
    argsAbove := hv.2.2.1.symm ▸ Nat.le_refl _, argsBound := hv.1.symm ▸ by decide,
    freshCtx := k2FreshCtxV, freshRd0 := hv.2.2.2.2.1, freshNz := by decide,
    freshAbove := by decide, freshHi := hv.1.symm ▸ by decide,
    pxRange0 := hPx.symm ▸ ⟨by decide, by decide⟩, fqRange0 := hFq.symm ▸ ⟨by decide, by decide⟩,
    limitOk0 := hPx.symm ▸ by
      unfold offerLimitOk
      decide,
    M0 := k2M2, LL0 := k2LL1, LS0 := k2LS1, slotL := 1, slotS := 1, hiL := by decide, hiS := by decide,
    quad := by
      have hB : offerTakerBuys k2Offer1.mode k2Offer1.takerIsLong = false := rfl
      simp only [offerLongPfl, offerShortPfl, hB, Bool.false_eq_true, ↓reduceIte,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    mRd0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lRd0 := hp.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sRd0 := hp.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    findL0 := hp.2.2.2.2.2.2.2.2.1.symm ▸
      k2FindLeg1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl,
    findS0 := hp.2.2.2.2.2.2.2.2.2.1.symm ▸
      k2FindLeg1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl,
    mktKeyL0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyS0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyValid := by decide, mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1,
    ixValid := by
      rw [hi]
      decide,
    ixNotStack := fun _ hx => Nat.le_trans (by
      rw [hi]
      decide) hx.1,
    mcValid := by
      rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
      decide,
    mcNotStack := fun _ hx => Nat.le_trans (by
      rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
      decide) hx.1,
    statusOk := Or.inl rfl,
    actL := by decide, actS := by decide, sideL := rfl, sideS := rfl,
    oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
    mktL := by decide, mktS := by decide,
    leL := by
      rw [hFq]
      decide
    leS := by
      rw [hFq]
      decide
    remPosL := by
      rw [hFq]
      decide
    remPosS := by
      rw [hFq]
      decide
    cntL := by
      rw [hFq]
      decide
    cntS := by
      rw [hFq]
      decide
    clampOk := by
      rw [hPx]
      decide
    sprBound := by
      rw [hPx, hFq]
      decide }

def k2Step0Offer (i : Fin k2Front.k.toNat) : BatchStep0Offer k2Front k2StateLoop i :=
  if h0 : i.val = 0 then k2Step0Offer0 i h0
  else k2Step0Offer1 i (by
    have hlt : i.val < 2 := k2K_eq_two ▸ i.isLt
    omega)

theorem k2Step0Offer_eq0 {i : Fin k2Front.k.toNat} (h : i.val = 0) :
    k2Step0Offer i = k2Step0Offer0 i h := by
  unfold k2Step0Offer
  simp only [h, ↓reduceDIte]

theorem k2Step0Offer_eq1 {i : Fin k2Front.k.toNat} (h : i.val = 1) :
    k2Step0Offer i = k2Step0Offer1 i h := by
  unfold k2Step0Offer
  have hNe : i.val ≠ 0 := by omega
  simp only [hNe, ↓reduceDIte]

end Percolator.Verify.TypedOp23SettledWitnessK2Offer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2Offer." (allowEmpty := true)
