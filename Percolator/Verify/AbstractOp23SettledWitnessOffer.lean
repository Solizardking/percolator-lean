import Percolator.Verify.AbstractOp23SettledWitnessVals

/-!
Concrete `BatchStep0Offer wFront wStateLoop` inhabitant for the Issue #145 winning-long Op 23
witness (`M.kLong > LL.entryK`, `LL.posPnl = 500 > 0`, `M.kShort < LS.entryK`, off-mark
`execPrice = 1_001_000 > M.markPrice = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledWitnessOffer

open LeanSVM LeanSVM.Verify Percolator.Core.Kernels Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractOp23SettledBatchModel Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledWitnessFixture Percolator.Verify.AbstractOp23SettledWitnessVals

instance (a n : Ptr) : Decidable (SpanValid a n) := by
  unfold SpanValid
  infer_instance

instance (a n b k : Ptr) : Decidable (spansDisjoint a n b k) := by
  unfold spansDisjoint
  infer_instance

instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance

instance (D : Dex) (M : Market) (H : PortfolioHeader) (p : UInt64) :
    Decidable (RealizeFits D M H p) := by
  unfold RealizeFits
  infer_instance

instance (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    Decidable (SettleFits D M H L) := by
  unfold SettleFits
  infer_instance

private theorem wOffer0_read :
    matcherOfferRead wFront.ctxBuf 0 wStateLoop = .ok wOffer0 wStateLoop := by
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 wOffer0
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, wLoop_vals]

private theorem wFindLeg0 {p : Ptr} {L : Leg}
    (hRd : Leg.read wStateLoop (legPtrAt p 0) = L) (hAct : L.active = 1) (hMid : L.marketId = 1) :
    findLegLoop p 1 0 wStateLoop = .ok 0 wStateLoop :=
  find_leg (by decide) (Nat.le_refl _) ⟨hRd ▸ hAct ▸ by decide, hRd ▸ hMid⟩
    fun _ _ hj => absurd hj (Nat.not_lt_zero _)

private theorem wLongPfl :
    offerLongPfl wFront.takerData wFront.lpData wOffer0.mode wOffer0.takerIsLong = wTakerDataV :=
  wLoop_vals.2.1

private theorem wShortPfl :
    offerShortPfl wFront.takerData wFront.lpData wOffer0.mode wOffer0.takerIsLong = wLpDataV :=
  wLoop_vals.2.2.1

theorem wNotWall {p n : Ptr}
    (hd : spansDisjoint p n wDDataV Dex.size) (ht : spansDisjoint p n wTakerDataV PflOff.size)
    (hl : spansDisjoint p n wLpDataV PflOff.size)
    (hm : spansDisjoint p n (AccountView.dataPtr wMktAccV) MktOff.size)
    {x : Ptr} (hx : inSpan p n x) :
    ¬ BatchWall wFront.dData wFront.takerData wFront.lpData
      (fun _ : Fin wFront.k.toNat => AccountView.dataPtr wOffer0.mkt) x := by
  rw [wLoop_vals.1, wLoop_vals.2.1, wLoop_vals.2.2.1]
  rintro (h1 | h2 | h3 | ⟨_, h4⟩)
  · exact not_inSpan_of_spansDisjoint hd h1 hx
  · exact not_inSpan_of_spansDisjoint ht h2 hx
  · exact not_inSpan_of_spansDisjoint hl h3 hx
  · exact not_inSpan_of_spansDisjoint hm h4 hx

def wStep0Offer (i : Fin wFront.k.toNat) : BatchStep0Offer wFront wStateLoop i :=
  let h := wLoop_vals
  have hi0 : i.val = 0 := wFin_zero i
  have hPx : wStateLoop.readU64 (wFront.mcData + 16 + UInt64.ofNat i.val * 16) = 1001000 := by
    rw [h.2.2.2.1, hi0]
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFq : wStateLoop.readU64 (wFront.mcData + 16 + UInt64.ofNat i.val * 16 + 8) = 1000000 := by
    rw [h.2.2.2.1, hi0]
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  { o := wOffer0, read0 := hi0 ▸ wOffer0_read, count0 := h.2.2.2.2.2.2.1.symm, ctx0 := h.2.2.2.1.symm,
    mktArr0 := h.2.2.2.2.2.1.symm, modeOk := Or.inl rfl,
    argsAbove := h.2.2.2.2.2.2.2.1 ▸ Nat.le_refl _,
    argsBound := h.2.2.2.2.1 ▸ by decide,
    freshCtx := wFreshCtxV, freshRd0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    freshNz := by decide, freshAbove := by decide, freshHi := h.2.2.2.2.1 ▸ by decide,
    pxRange0 := hPx ▸ by decide, fqRange0 := hFq ▸ by decide,
    limitOk0 := fun hNe => absurd rfl hNe,
    quad := by
      rw [h.1, wLongPfl, wShortPfl]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
             ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    M0 := wM0Val, LL0 := wLL0Val, LS0 := wLS0Val, slotL := 0, slotS := 0,
    hiL := by decide, hiS := by decide,
    mRd0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lRd0 := wLongPfl ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sRd0 := wShortPfl ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    findL0 := wLongPfl ▸ wFindLeg0 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl,
    findS0 := wShortPfl ▸ wFindLeg0 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl,
    statusOk := Or.inl rfl, actL := by decide, actS := by decide, sideL := rfl, sideS := rfl,
    oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
    mktL := by decide, mktS := by decide,
    leL := hFq ▸ by decide, leS := hFq ▸ by decide,
    remPosL := hFq ▸ by decide, remPosS := hFq ▸ by decide,
    cntL := hFq ▸ by decide, cntS := hFq ▸ by decide,
    mktKeyL0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyS0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    mktKeyValid := by decide, mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1,
    ixValid := hi0 ▸ by decide,
    ixNotStack := fun _ hx => Nat.le_trans (by decide) (hi0 ▸ hx.1),
    mcValid := h.2.2.2.1 ▸ hi0 ▸ by decide,
    mcNotStack := fun _ hx => Nat.le_trans (by decide) (h.2.2.2.1 ▸ hi0 ▸ hx.1),
    clampOk := hPx ▸ by decide,
    sprBound := by
      rw [hPx, hFq]
      decide }

theorem wStep0_px_fq (i : Fin wFront.k.toNat) :
    (wStep0Offer i).px0 = 1001000 ∧ (wStep0Offer i).fq0 = 1000000 := by
  have h := wLoop_vals
  dsimp only [BatchStep0Offer.px0, BatchStep0Offer.fq0]
  rw [h.2.2.2.1, wFin_zero i]
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Percolator.Verify.AbstractOp23SettledWitnessOffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledWitnessOffer."
