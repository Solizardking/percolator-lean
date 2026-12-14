import Percolator.Verify.TypedOp23SettledWitnessVals

/-!
Concrete `BatchStep0Offer wFront wStateLoop` inhabitant for the Issue #145 winning-long Op 23
witness (`M.kLong > LL.entryK`, `LL.posPnl = 500 > 0`, `M.kShort < LS.entryK`, off-mark
`execPrice = 1_001_000 > M.markPrice = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessOffer

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledWitnessFixture Percolator.Verify.TypedOp23SettledWitnessVals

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
  have h := wLoop_vals
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 wOffer0
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, and_true]
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem wFindLeg0 {p : Ptr} {L : Leg}
    (hRd : Leg.read wStateLoop (legPtrAt p 0) = L) (hAct : L.active = 1) (hMid : L.marketId = 1) :
    findLegLoop p 1 0 wStateLoop = .ok 0 wStateLoop := by
  unfold findLegLoop
  have h2 : ¬ ((0 : UInt64) ≥ MAX_LEGS) := by decide
  simp only [h2, ↓reduceDIte]
  have ha : (wStateLoop.readU8 (legPtrAt p 0 + Leg.activeOff) != 0) = true := by
    have : wStateLoop.readU8 (legPtrAt p 0 + Leg.activeOff) = 1 := (congrArg Leg.active hRd).trans hAct
    rw [this]
    rfl
  have hm : (wStateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) == 1) = true := by
    have : wStateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) = 1 :=
      (congrArg Leg.marketId hRd).trans hMid
    rw [this]
    rfl
  refine (bind_ok_iff ..).mpr ⟨_, wStateLoop, rfl, ?_⟩
  simp only [ha, ↓reduceIte]
  refine (bind_ok_iff ..).mpr ⟨_, wStateLoop, rfl, ?_⟩
  simp only [hm, ↓reduceIte]
  rfl

theorem wNotWall {p n : Ptr}
    (hd : spansDisjoint p n wDDataV Dex.size) (ht : spansDisjoint p n wTakerDataV PflOff.size)
    (hl : spansDisjoint p n wLpDataV PflOff.size)
    (hm : spansDisjoint p n (AccountView.dataPtr wMktAccV) MktOff.size)
    {x : Ptr} (hx : inSpan p n x) :
    ¬ BatchWall wFront.dData wFront.takerData wFront.lpData
      (fun _ : Fin wFront.k.toNat => AccountView.dataPtr wOffer0.mkt) x := by
  have h := wLoop_vals
  rw [h.1, h.2.1, h.2.2.1]
  intro hw
  rcases hw with h1 | h2 | h3 | ⟨_, h4⟩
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
  { o := wOffer0
    read0 := hi0 ▸ wOffer0_read
    count0 := h.2.2.2.2.2.2.1.symm
    ctx0 := h.2.2.2.1.symm
    mktArr0 := h.2.2.2.2.2.1.symm
    modeOk := Or.inl rfl
    argsAbove := by
      rw [h.2.2.2.2.2.2.2.1]
      exact Nat.le_refl _
    argsBound := by
      rw [h.2.2.2.2.1]
      decide
    freshCtx := wFreshCtxV
    freshRd0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    freshNz := by decide
    freshAbove := by decide
    freshHi := by
      rw [h.2.2.2.2.1]
      decide
    pxRange0 := by
      rw [hPx]
      decide
    fqRange0 := by
      rw [hFq]
      decide
    limitOk0 := fun hNe => absurd rfl hNe
    quad := by
      have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
      rw [h.1, offerLongPfl, offerShortPfl]
      simp only [hBuys, Bool.false_eq_true, ↓reduceIte, h.2.1, h.2.2.1]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
             ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
    M0 := wM0Val
    LL0 := wLL0Val
    LS0 := wLS0Val
    slotL := 0
    slotS := 0
    hiL := by decide
    hiS := by decide
    mRd0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    lRd0 := by
      have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
      simp only [offerLongPfl, hBuys, Bool.false_eq_true, ↓reduceIte, h.2.1]
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    sRd0 := by
      have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
      simp only [offerShortPfl, hBuys, Bool.false_eq_true, ↓reduceIte, h.2.2.1]
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    findL0 := by
      have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
      simp only [offerLongPfl, hBuys, Bool.false_eq_true, ↓reduceIte, h.2.1]
      exact wFindLeg0 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
    findS0 := by
      have hBuys : offerTakerBuys wOffer0.mode wOffer0.takerIsLong = false := rfl
      simp only [offerShortPfl, hBuys, Bool.false_eq_true, ↓reduceIte, h.2.2.1]
      exact wFindLeg0 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
    statusOk := Or.inl rfl
    actL := by decide
    actS := by decide
    sideL := rfl
    sideS := rfl
    oiLPos := by decide
    oiSPos := by decide
    adlL := by decide
    adlS := by decide
    mktL := by decide
    mktS := by decide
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
    mktKeyL0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    mktKeyS0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    mktKeyValid := by decide
    mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1
    ixValid := by
      rw [hi0]
      decide
    ixNotStack := fun _ hx => by
      have hB := hx.1
      rw [hi0] at hB
      exact Nat.le_trans (by decide) hB
    mcValid := by
      rw [h.2.2.2.1, hi0]
      decide
    mcNotStack := fun _ hx => by
      have hB := hx.1
      rw [h.2.2.2.1, hi0] at hB
      exact Nat.le_trans (by decide) hB
    clampOk := by
      rw [hPx]
      decide
    sprBound := by
      rw [hPx, hFq]
      decide }

theorem wStep0_px_fq (i : Fin wFront.k.toNat) :
    (wStep0Offer i).px0 = 1001000 ∧ (wStep0Offer i).fq0 = 1000000 := by
  have h := wLoop_vals
  dsimp only [BatchStep0Offer.px0, BatchStep0Offer.fq0]
  rw [h.2.2.2.1, wFin_zero i]
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Percolator.Verify.TypedOp23SettledWitnessOffer

#print axioms Percolator.Verify.TypedOp23SettledWitnessOffer.wStep0Offer
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessOffer."
