import Percolator.Verify.AbstractOp23SettledWitnessK2Vals

/-!
Concrete `BatchStep0Offer k2Front k2StateLoop` inhabitants for Offer 0 (Market 1, `execPrice = 1_001_000`)
and Offer 1 (Market 2, `execPrice = 999_000`) in the Issue #145 `k = 2` witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledWitnessK2Offer

open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledWitnessK2Fix Percolator.Verify.AbstractOp23SettledWitnessK2Vals

/-- Shared structure literal of the two mirrored per-offer inhabitants: `hp`/`hv` are the prefix facts,
    `hPx`/`hFq` the matcher price / fill reads of this offer, then the offer, its read lemma, market,
    legs, slot, the market / long-leg / short-leg read facts, the two `findLegLoop` runs and the
    market-key read. -/
local macro "k2_offer_body" hp:ident hv:ident hPx:ident hFq:ident hi:ident o:ident rd:ident M:ident LL:ident
    LS:ident slot:num mRd:term:max lRd:term:max sRd:term:max fL:term:max fS:term:max key:term:max : term => `(
  { o := $o, read0 := $hi ▸ $rd, count0 := ($hp).2.2.2.2.2.2.2.2.2.2.2.1.symm,
    ctx0 := ($hp).2.2.2.2.2.2.2.2.2.2.1.symm, mktArr0 := ($hv).2.1.symm, modeOk := Or.inl rfl,
    argsAbove := ($hv).2.2.1.symm ▸ Nat.le_refl _, argsBound := ($hv).1.symm ▸ by decide,
    freshCtx := k2FreshCtxV, freshRd0 := ($hv).2.2.2.2.1, freshNz := by decide,
    freshAbove := by decide, freshHi := ($hv).1.symm ▸ by decide,
    pxRange0 := ($hPx).symm ▸ ⟨by decide, by decide⟩, fqRange0 := ($hFq).symm ▸ ⟨by decide, by decide⟩,
    limitOk0 := ($hPx).symm ▸ by
      unfold offerLimitOk
      decide,
    M0 := $M, LL0 := $LL, LS0 := $LS, slotL := $slot, slotS := $slot, hiL := by decide, hiS := by decide,
    quad := by
      have hB : offerTakerBuys ($o).mode ($o).takerIsLong = false := rfl
      simp only [offerLongPfl, offerShortPfl, hB, Bool.false_eq_true, ↓reduceIte,
        ($hp).2.2.2.2.2.2.2.1, ($hp).2.2.2.2.2.2.2.2.1, ($hp).2.2.2.2.2.2.2.2.2.1]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    mRd0 := $mRd,
    lRd0 := ($hp).2.2.2.2.2.2.2.2.1.symm ▸ $lRd,
    sRd0 := ($hp).2.2.2.2.2.2.2.2.2.1.symm ▸ $sRd,
    findL0 := ($hp).2.2.2.2.2.2.2.2.1.symm ▸ $fL,
    findS0 := ($hp).2.2.2.2.2.2.2.2.2.1.symm ▸ $fS,
    mktKeyL0 := $key,
    mktKeyS0 := $key,
    mktKeyValid := by decide, mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1,
    ixValid := by
      rw [$hi:ident]
      decide,
    ixNotStack := fun _ hx => Nat.le_trans (by
      rw [$hi:ident]
      decide) hx.1,
    mcValid := by
      rw [($hp).2.2.2.2.2.2.2.2.2.2.1, $hi:ident]
      decide,
    mcNotStack := fun _ hx => Nat.le_trans (by
      rw [($hp).2.2.2.2.2.2.2.2.2.2.1, $hi:ident]
      decide) hx.1,
    statusOk := Or.inl rfl,
    actL := by decide, actS := by decide, sideL := rfl, sideS := rfl,
    oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
    mktL := by decide, mktS := by decide,
    leL := by
      rw [$hFq:ident]
      decide
    leS := by
      rw [$hFq:ident]
      decide
    remPosL := by
      rw [$hFq:ident]
      decide
    remPosS := by
      rw [$hFq:ident]
      decide
    cntL := by
      rw [$hFq:ident]
      decide
    cntS := by
      rw [$hFq:ident]
      decide
    clampOk := by
      rw [$hPx:ident]
      decide
    sprBound := by
      rw [$hPx:ident, $hFq:ident]
      decide })

def k2Step0Offer0 (i : Fin k2Front.k.toNat) (hi : i.val = 0) : BatchStep0Offer k2Front k2StateLoop i :=
  let hp := k2Prefix_ok
  let hv := k2Loop_vals
  have hPx : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16) = 1001000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFq : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16 + 8) = 1000000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  k2_offer_body hp hv hPx hFq hi k2Offer0 k2Offer0_read k2M1 k2LL0 k2LS0 0
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (k2FindLeg0 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl)
    (k2FindLeg0 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl)
    (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)

def k2Step0Offer1 (i : Fin k2Front.k.toNat) (hi : i.val = 1) : BatchStep0Offer k2Front k2StateLoop i :=
  let hp := k2Prefix_ok
  let hv := k2Loop_vals
  have hPx : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16) = 999000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFq : k2StateLoop.readU64 (k2Front.mcData + 16 + UInt64.ofNat i.val * 16 + 8) = 500000 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hi]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  k2_offer_body hp hv hPx hFq hi k2Offer1 k2Offer1_read k2M2 k2LL1 k2LS1 1
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (k2FindLeg1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl)
    (k2FindLeg1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl)
    (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)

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

end Percolator.Verify.AbstractOp23SettledWitnessK2Offer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledWitnessK2Offer." (allowEmpty := true)
