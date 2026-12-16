import Percolator.Verify.TypedOp23LpGrowWitnessCommon

/-!
Reusable multi-leg `LockedPortfolio` constructors for the Issue #157 concrete witnesses:
1. `gLocked_lp_slot0`: LP portfolio with slot 0 active on Market 1 (`mktArr[0]`), slots 1..7 empty.
2. `gLocked_taker_sib1`: Taker with slot 0 closed and sibling leg at slot 1 active on trailing Market 2.
3. `gLocked_taker_01`: Taker with BOTH slot 0 (Market 1) AND slot 1 (trailing Market 2) active.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessLock

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.TypedLiqForwardHelpers (LiveMarketFacts SuppliedLiveLeg)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon

private theorem pubkeyEq_eval {s : SvmState} {a b : Ptr} :
    pubkeyEq a b s = .ok (readPubkey s a == readPubkey s b) s := by
  unfold pubkeyEq readPubkey
  have hBeq : ∀ x y : Pubkey, (x == y) =
      (x.w0 == y.w0 && x.w1 == y.w1 && x.w2 == y.w2 && x.w3 == y.w3) := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq, and_assoc]
  rw [hBeq]
  simp only [Bind.bind, Pure.pure, SolanaM.bind, rawLoadU64]
  by_cases h0 : s.readU64 a = s.readU64 b
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
      SolanaM.bind, rawLoadU64]
    by_cases h1 : s.readU64 (a + 8) = s.readU64 (b + 8)
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
        SolanaM.bind, rawLoadU64]
      by_cases h2 : s.readU64 (a + 16) = s.readU64 (b + 16)
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.true_and, SolanaM.bind, rawLoadU64, SolanaM.pure]
      · simp only [bne_iff_ne.mpr h2, ↓reduceIte, beq_false_of_ne h2, Bool.false_and, SolanaM.pure]
    · simp only [bne_iff_ne.mpr h1, ↓reduceIte, beq_false_of_ne h1, Bool.false_and, SolanaM.pure]
  · simp only [bne_iff_ne.mpr h0, ↓reduceIte, beq_false_of_ne h0, Bool.false_and, SolanaM.pure]

/-- Live-market freshness witness predicate for a leg on Market 1 at slot 100. -/
def gMkt1LiveProp (H : PortfolioHeader) (L : Leg) (M : Market) : Prop :=
  L.lastRefreshSlot = 100 ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm ∧
  L.market = gMktKey ∧ M.magic = MAGIC_MARKET ∧ L.side ≠ SIDE_FLAT ∧
  0 < L.rawBasis.toNat ∧ L.entryK = TypedGeneralLiveness.kSideOf L M ∧
  (if (100 : UInt64) ≥ M.lastOracleSlot then 100 - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
  ((M.lastOracleSlot != 100 || L.postOracle == 1) = true) ∧
  L.cachedMm.toNat = newMarginNat L M M.mmBps ∧
  L.cachedIm.toNat = newMarginNat L M M.imBps ∧
  SyncFits L M H

private theorem locked_mkt1_at {p : Ptr} {t' : SvmState} {Hpost : PortfolioHeader}
    {Lpost : Leg} {Mpost : Market} (hE' : gStaticEnv t') (hV0 : SpanValid (legPtrAt p 0) Leg.size)
    (hH' : PortfolioHeader.read t' p = Hpost) (hL0' : Leg.read t' (legPtrAt p 0) = Lpost)
    (hM' : Market.read t' (AccountView.dataPtr gMkt1AccV) = Mpost)
    (hLive : gMkt1LiveProp Hpost Lpost Mpost) :
    let l := Leg.read t' (legPtrAt p 0)
    l.lastRefreshSlot = 100 ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
    ∃ sup : SuppliedLiveLeg p (legPtrAt p 0) gFreshCtxV 100 t',
      l.cachedIm.toNat = newMarginNat l (Market.read t' (AccountView.dataPtr sup.market))
        (Market.read t' (AccountView.dataPtr sup.market)).imBps := by
  have hMkL : readPubkey t' (legPtrAt p 0 + Leg.marketOff) = gMktKey :=
    (congrArg Leg.market hL0').trans hLive.2.2.2.1
  have hK1 : readPubkey t' (AccountView.keyPtr gMkt1AccV) = gMktKey := hE'.2.2.2.2.2.2.2.1
  have hArr : findMktInArrLoop gMktArrV (legPtrAt p 0 + Leg.marketOff) 0 1 t' = .ok gMkt1AccV t' := by
    rw [findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
      Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hE'.2.2.2.2.2.1,
      pubkeyEq_eval, hK1, hMkL, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  have hPid0 : t'.readU64 gFreshCtxV = gPidV := by
    have h := hE'.1
    rwa [u64_add_0] at h
  refine ⟨hL0' ▸ hLive.1, hL0' ▸ hLive.2.1, hL0' ▸ hLive.2.2.1,
    ⟨gMkt1AccV, gMkt1AccV, ?_, Or.inl ⟨by decide, rfl⟩, by decide, ?_⟩, ?_⟩
  · simp only [hE'.2.1, hE'.2.2.1, show (1 : UInt64) > 0 by decide, ↓reduceIte]
    exact hArr
  · refine ⟨hV0, ?_, hE'.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPid0, hE'.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.1]
    · exact hM' ▸ hLive.2.2.2.2.1
    · exact hL0' ▸ hLive.2.2.2.2.2.1
    · exact hL0' ▸ hLive.2.2.2.2.2.2.1
    · exact hL0' ▸ hLive.2.1
    · exact hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.1
    · exact hM' ▸ hLive.2.2.2.2.2.2.2.2.1
    · exact hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.2.2.1
    · exact hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.2.2.2.1
    · exact hL0' ▸ hM' ▸ hH' ▸ hLive.2.2.2.2.2.2.2.2.2.2.2.2
  · dsimp only
    rw [hL0', hM']
    exact hLive.2.2.2.2.2.2.2.2.2.2.2.1

private theorem locked_mkt2_sib1 {t' : SvmState} {Hpost : PortfolioHeader}
    (hE' : gStaticEnv t') (hH' : PortfolioHeader.read t' gTakerDataV = Hpost)
    (hL1' : Leg.read t' (legPtrAt gTakerDataV 1) = gSibVal) (hFits : SyncFits gSibVal gMkt2Val Hpost) :
    let l := Leg.read t' (legPtrAt gTakerDataV 1)
    l.lastRefreshSlot = 100 ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
    ∃ sup : SuppliedLiveLeg gTakerDataV (legPtrAt gTakerDataV 1) gFreshCtxV 100 t',
      l.cachedIm.toNat = newMarginNat l (Market.read t' (AccountView.dataPtr sup.market))
        (Market.read t' (AccountView.dataPtr sup.market)).imBps := by
  have hMkL : readPubkey t' (legPtrAt gTakerDataV 1 + Leg.marketOff) = gMkt2Key :=
    (congrArg Leg.market hL1').trans rfl
  have hK1 : readPubkey t' (AccountView.keyPtr gMkt1AccV) = gMktKey := hE'.2.2.2.2.2.2.2.1
  have hM2' : Market.read t' (AccountView.dataPtr gMkt2AccV) = gMkt2Val :=
    hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hArr : findMktInArrLoop gMktArrV (legPtrAt gTakerDataV 1 + Leg.marketOff) 0 1 t' = .ok 0 t' := by
    rw [findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
      Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hE'.2.2.2.2.2.1,
      pubkeyEq_eval, hK1, hMkL, show (gMktKey == gMkt2Key) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [findMktInArrLoop]
    simp only [show ¬ ((0 : UInt64) + 1 < 1) by decide, ↓reduceDIte, Pure.pure, SolanaM.pure]
  have hNxt : AccountView.nextCursor gFeedAccV t' = .ok gMkt2AccV t' := by
    unfold AccountView.nextCursor
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64,
      rawLoadU8, hE'.2.2.2.2.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true,
      ↓reduceIte]
    congr 1
  have hTr : findMktInTrailLoop gFeedAccV (legPtrAt gTakerDataV 1 + Leg.marketOff) 2 t' =
      .ok gMkt2AccV t' := by
    rw [findMktInTrailLoop]
    simp only [show (2 : UInt64) > 0 by decide, ↓reduceDIte, Bind.bind, SolanaM.bind,
      rawLoadU8, hE'.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte,
      pubkeyEq_eval, hE'.2.2.2.2.2.2.2.2.2.2.2.1, hMkL,
      show (gFeedKey == gMkt2Key) = false by decide, Bool.false_eq_true, hNxt]
    rw [findMktInTrailLoop]
    simp only [show (2 : UInt64) - 1 > 0 by decide, ↓reduceDIte, Bind.bind, SolanaM.bind,
      rawLoadU8, hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte,
      pubkeyEq_eval, hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMkL, beq_self_eq_true,
      Pure.pure, SolanaM.pure]
  have hPid0 : t'.readU64 gFreshCtxV = gPidV := by
    have h := hE'.1
    rwa [u64_add_0] at h
  refine ⟨hL1' ▸ by decide, hL1' ▸ by decide, hL1' ▸ by decide, ⟨gMkt2AccV, 0, ?_,
    Or.inr ⟨rfl, by
      rw [hE'.2.2.2.2.1]
      decide, ?_⟩, by decide, ?_⟩, ?_⟩
  · simp only [hE'.2.1, hE'.2.2.1, show (1 : UInt64) > 0 by decide, ↓reduceIte]
    exact hArr
  · rw [hE'.2.2.2.1, hE'.2.2.2.2.1]
    exact hTr
  · refine ⟨sv_of_lt (by decide), ?_, hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPid0, hE'.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · exact hM2' ▸ by decide
    · exact hL1' ▸ by decide
    · exact hL1' ▸ by decide
    · exact hL1' ▸ by decide
    · exact hL1' ▸ hM2' ▸ by decide
    · exact hM2' ▸ by decide
    · exact hL1' ▸ hM2' ▸ by decide
    · exact hL1' ▸ hM2' ▸ by decide
    · exact hL1' ▸ hM2' ▸ hH' ▸ hFits
  · dsimp only
    rw [hL1', hM2']
    decide

/-- Multi-leg `LockedPortfolio` for LP slot 0 (active on Market 1) with slots 1..7 inactive. -/
theorem gLocked_lp_slot0 {t : SvmState} {Hpost : PortfolioHeader} {Lpost : Leg} {Mpost : Market}
    (hE : gStaticEnv t) (hSp : t.stackSp.toNat ≤ gArgsBufV.toNat)
    (hH : PortfolioHeader.read t gLpDataV = Hpost)
    (hL0 : Leg.read t (legPtrAt gLpDataV 0) = Lpost) (hM1 : Market.read t gMkt1DataV = Mpost)
    (hInact : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → (Leg.read t (legPtrAt gLpDataV j)).active = 0)
    (hLive : gMkt1LiveProp Hpost Lpost Mpost) :
    LockedPortfolio gLpDataV gFreshCtxV 100 t := by
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp (by decide)
  refine ⟨hSpHi, fun t' hBel j hj hAct _ => ?_⟩
  have hMem : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLeg : Leg.read t' (legPtrAt gLpDataV j) = Leg.read t (legPtrAt gLpDataV j) :=
    Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfS.leg hj).vl hMem fun _ _ h => h
  by_cases hj0 : j = 0
  · subst hj0
    exact locked_mkt1_at (gStaticEnv_pres hE hSp (fun _ h => h.elim) hBel) (sv_of_lt (by decide))
      ((PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMem fun _ _ h => h).trans hH)
      (hLeg.trans hL0) ((Market.read_eq_of_memStackOr gQuadFrame_tkLp.pfS.vm hMem fun _ _ h => h).trans hM1)
      hLive
  · exact absurd (hInact j hj hj0) (hLeg ▸ hAct)

/-- Multi-leg `LockedPortfolio` for Taker (slot 0 flat/closed, slot 1 = `gSibVal` on Market 2). -/
theorem gLocked_taker_sib1 {t : SvmState} {Hpost : PortfolioHeader}
    (hE : gStaticEnv t) (hSp : t.stackSp.toNat ≤ gArgsBufV.toNat)
    (hH : PortfolioHeader.read t gTakerDataV = Hpost)
    (hL0 : (Leg.read t (legPtrAt gTakerDataV 0)).active = 0 ∨
      (Leg.read t (legPtrAt gTakerDataV 0)).side = SIDE_FLAT)
    (hL1 : Leg.read t (legPtrAt gTakerDataV 1) = gSibVal)
    (hInact : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read t (legPtrAt gTakerDataV j)).active = 0)
    (hFits : SyncFits gSibVal gMkt2Val Hpost) :
    LockedPortfolio gTakerDataV gFreshCtxV 100 t := by
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp (by decide)
  refine ⟨hSpHi, fun t' hBel j hj hAct hSide => ?_⟩
  have hMem : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLeg : Leg.read t' (legPtrAt gTakerDataV j) = Leg.read t (legPtrAt gTakerDataV j) :=
    Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg hj).vl hMem fun _ _ h => h
  by_cases hj0 : j = 0
  · subst hj0
    rcases hL0 with ha | hs
    · exact absurd ha (hLeg ▸ hAct)
    · exact absurd hs (hLeg ▸ hSide)
  · by_cases hj1 : j = 1
    · subst hj1
      exact locked_mkt2_sib1 (gStaticEnv_pres hE hSp (fun _ h => h.elim) hBel)
        ((PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMem fun _ _ h => h).trans hH)
        (hLeg.trans hL1) hFits
    · exact absurd (hInact j hj hj0 hj1) (hLeg ▸ hAct)

/-- Multi-leg `LockedPortfolio` for Taker with BOTH slot 0 (Market 1) AND slot 1 (Market 2) active. -/
theorem gLocked_taker_01 {t : SvmState} {Hpost : PortfolioHeader} {L0 : Leg} {Mpost : Market}
    (hE : gStaticEnv t) (hSp : t.stackSp.toNat ≤ gArgsBufV.toNat)
    (hH : PortfolioHeader.read t gTakerDataV = Hpost)
    (hL0 : Leg.read t (legPtrAt gTakerDataV 0) = L0)
    (hL1 : Leg.read t (legPtrAt gTakerDataV 1) = gSibVal) (hM1 : Market.read t gMkt1DataV = Mpost)
    (hInact : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read t (legPtrAt gTakerDataV j)).active = 0)
    (hLive0 : gMkt1LiveProp Hpost L0 Mpost) (hFits1 : SyncFits gSibVal gMkt2Val Hpost) :
    LockedPortfolio gTakerDataV gFreshCtxV 100 t := by
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp (by decide)
  refine ⟨hSpHi, fun t' hBel j hj hAct _ => ?_⟩
  have hMem : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLeg : Leg.read t' (legPtrAt gTakerDataV j) = Leg.read t (legPtrAt gTakerDataV j) :=
    Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg hj).vl hMem fun _ _ h => h
  have hE' := gStaticEnv_pres hE hSp (fun _ h => h.elim) hBel
  have hH' := (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMem fun _ _ h => h).trans hH
  by_cases hj0 : j = 0
  · subst hj0
    exact locked_mkt1_at hE' (sv_of_lt (by decide)) hH' (hLeg.trans hL0)
      ((Market.read_eq_of_memStackOr gQuadFrame_tkLp.pfL.vm hMem fun _ _ h => h).trans hM1) hLive0
  · by_cases hj1 : j = 1
    · subst hj1
      exact locked_mkt2_sib1 hE' hH' (hLeg.trans hL1) hFits1
    · exact absurd (hInact j hj hj0 hj1) (hLeg ▸ hAct)

end Percolator.Verify.TypedOp23LpGrowWitnessLock

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessLock."
