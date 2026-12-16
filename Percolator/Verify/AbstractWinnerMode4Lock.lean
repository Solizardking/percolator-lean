import Percolator.Verify.AbstractWinnerMode4Fixture
import LeanSVM.Verify.Hygiene

/-!
Static-environment preservation (`m4StaticEnv_pres`) and multi-leg `LockedPortfolio`
constructors (`m4Locked_lp_slot0`, `m4Locked_taker_sib1`) for `m4Chain0` (Issue #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Lock

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqForwardHelpers (LiveMarketFacts SuppliedLiveLeg)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23LpGrowWitnessCommon
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerMode4Fixture

/-- Static environment bytes outside `QuadWall` and above `gArgsBufV`, preserved across `mode = 4`. -/
def m4StaticEnv (s : SvmState) : Prop :=
  s.readU64 (gFreshCtxV + 0) = gPidV ∧ s.readU64 (gFreshCtxV + 8) = gMktArrV ∧
  s.readU64 (gFreshCtxV + 16) = 1 ∧ s.readU64 (gFreshCtxV + 24) = gFeedAccV ∧
  s.readU64 (gFreshCtxV + 32) = 2 ∧ s.readU64 (gMktArrV + 0) = gMkt1AccV ∧
  readPubkey s gPidV = fProgId ∧ readPubkey s gMkt1KeyV = fMktKey ∧
  readPubkey s (AccountView.ownerPtr gMkt1AccV) = fProgId ∧
  s.readU64 (gMkt1AccV + ABI.accDataLenOffset) = Market.size ∧
  s.readU8 gFeedAccV = ABI.nonDupMarker ∧ readPubkey s (AccountView.keyPtr gFeedAccV) = fFeedKey ∧
  s.readU64 (gFeedAccV + ABI.accDataLenOffset) = 32 ∧
  s.readU8 gMkt2AccV = ABI.nonDupMarker ∧ readPubkey s (AccountView.keyPtr gMkt2AccV) = mEthMktKey ∧
  readPubkey s (AccountView.ownerPtr gMkt2AccV) = fProgId ∧
  s.readU64 (gMkt2AccV + ABI.accDataLenOffset) = Market.size ∧
  Market.read s gMkt2DataV = m4EthMktVal

instance (s : SvmState) : Decidable (m4StaticEnv s) := by
  unfold m4StaticEnv
  infer_instance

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

private theorem m4Below_bounds {s t : SvmState} (p n : UInt64)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + n.toNat ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + n.toNat ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + n.toNat ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + n.toNat ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    ∀ x, inSpan p n x → t.mem x = s.mem x := by
  intro x hx
  refine hB.1 x (fun h => h.elim (fun hlt => absurd hx.1 (by omega)) (fun hw => ?_))
  rcases hw with a | a | a | a
  · exact h1.elim (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le hx.2 h) a.1)
      (fun h => Nat.not_lt_of_ge (Nat.le_trans h hx.1) a.2)
  · exact h2.elim (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le hx.2 h) a.1)
      (fun h => Nat.not_lt_of_ge (Nat.le_trans h hx.1) a.2)
  · exact h3.elim (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le hx.2 h) a.1)
      (fun h => Nat.not_lt_of_ge (Nat.le_trans h hx.1) a.2)
  · exact h4.elim (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le hx.2 h) a.1)
      (fun h => Nat.not_lt_of_ge (Nat.le_trans h hx.1) a.2)

private theorem m4Bel_rd64 {s t : SvmState} (p : Ptr)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hV : p.toNat + 8 < 2 ^ 64)
    (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + 8 ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + 8 ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + 8 ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree (by omega) (m4Below_bounds p 8 hB hSp hGe h1 h2 h3 h4)

private theorem m4Bel_pub {s t : SvmState} (p : Ptr)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hV : p.toNat + 32 < 2 ^ 64)
    (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + 32 ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + 32 ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + 32 ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + 32 ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    readPubkey t p = readPubkey s p := by
  have h : ∀ o : UInt64, o.toNat + 8 ≤ 32 → t.readU64 (p + o) = s.readU64 (p + o) := fun o ho => by
    have hAdd : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact m4Bel_rd64 (p + o) hB hSp (by omega) (by omega)
      (h1.imp (by omega) (by omega)) (h2.imp (by omega) (by omega))
      (h3.imp (by omega) (by omega)) (h4.imp (by omega) (by omega))
  have h0 := h 0 (by decide)
  rw [u64_add_0] at h0
  unfold readPubkey
  rw [h0, h 8 (by decide), h 16 (by decide), h 24 (by decide)]

theorem m4StaticEnv_pres {s t : SvmState} (hE : m4StaticEnv s) (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV)) : m4StaticEnv t := by
  have hM2 : Market.read t gMkt2DataV = Market.read s gMkt2DataV := by
    have hMem : MemStackOr s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV) :=
      fun x hx => hB.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt
        (Nat.le_trans hSp (by decide)))) Or.inr)
    exact Market.read_eq_of_memStackOr
      (by
        unfold SpanValid
        decide) hMem fun x hx hqw => by
      have h1 : gDDataV.toNat + Dex.size.toNat ≤ gMkt2DataV.toNat := by decide
      have h2 : gMkt1DataV.toNat + Market.size.toNat ≤ gMkt2DataV.toNat := by decide
      have h3 : gTakerDataV.toNat + PflOff.size.toNat ≤ gMkt2DataV.toNat := by decide
      have h4 : gLpDataV.toNat + PflOff.size.toNat ≤ gMkt2DataV.toNat := by decide
      rcases hqw with a | a | a | a
      · exact absurd a.2 (Nat.not_lt_of_ge (Nat.le_trans h1 hx.1))
      · exact absurd a.2 (Nat.not_lt_of_ge (Nat.le_trans h2 hx.1))
      · exact absurd a.2 (Nat.not_lt_of_ge (Nat.le_trans h3 hx.1))
      · exact absurd a.2 (Nat.not_lt_of_ge (Nat.le_trans h4 hx.1))
  have bLo {p : Ptr} (hV : p.toNat + 8 < 2 ^ 64) (hG : gArgsBufV.toNat ≤ p.toNat)
      (hD : p.toNat + 8 ≤ gDDataV.toNat) (hM : p.toNat + 8 ≤ gMkt1DataV.toNat)
      (hT : p.toNat + 8 ≤ gTakerDataV.toNat) (hL : p.toNat + 8 ≤ gLpDataV.toNat) :
      t.readU64 p = s.readU64 p :=
    m4Bel_rd64 p hB hSp hV hG (Or.inl hD) (Or.inl hM) (Or.inl hT) (Or.inl hL)
  have bHi64 {p : Ptr} (hV : p.toNat + 8 < 2 ^ 64) (hG : gArgsBufV.toNat ≤ p.toNat)
      (hD : gDDataV.toNat + Dex.size.toNat ≤ p.toNat) (hM : gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
      (hT : gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat) (hL : gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
      t.readU64 p = s.readU64 p :=
    m4Bel_rd64 p hB hSp hV hG (Or.inr hD) (Or.inr hM) (Or.inr hT) (Or.inr hL)
  have bHiPub {p : Ptr} (hV : p.toNat + 32 < 2 ^ 64) (hG : gArgsBufV.toNat ≤ p.toNat)
      (hD : gDDataV.toNat + Dex.size.toNat ≤ p.toNat) (hM : gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
      (hT : gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat) (hL : gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
      readPubkey t p = readPubkey s p :=
    m4Bel_pub p hB hSp hV hG (Or.inr hD) (Or.inr hM) (Or.inr hT) (Or.inr hL)
  exact ⟨(bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.1,
    (bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.1,
    (bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.1,
    (bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.1,
    (bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.2.1,
    (bLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.2.2.1,
    (bHiPub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.2.2.2.1,
    (m4Bel_pub _ hB hSp (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
      (Or.inr (by decide)) (Or.inr (by decide))).trans hE.2.2.2.2.2.2.2.1,
    (m4Bel_pub _ hB hSp (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
      (Or.inr (by decide)) (Or.inr (by decide))).trans hE.2.2.2.2.2.2.2.2.1,
    (m4Bel_rd64 _ hB hSp (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
      (Or.inr (by decide)) (Or.inr (by decide))).trans hE.2.2.2.2.2.2.2.2.2.1,
    (m4Below_bounds gFeedAccV 1 hB hSp (by decide) (Or.inr (by decide)) (Or.inr (by decide))
      (Or.inr (by decide)) (Or.inr (by decide)) gFeedAccV ⟨Nat.le_refl _, by decide⟩).trans
      hE.2.2.2.2.2.2.2.2.2.2.1,
    (bHiPub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.1,
    (bHi64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (m4Below_bounds gMkt2AccV 1 hB hSp (by decide) (Or.inr (by decide)) (Or.inr (by decide))
      (Or.inr (by decide)) (Or.inr (by decide)) gMkt2AccV ⟨Nat.le_refl _, by decide⟩).trans
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (bHiPub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (bHiPub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (bHi64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hM2.trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Reusable `LockedPortfolio` for LP slot 0 (active on Market 1) with slots 1..7 empty. -/
theorem m4Locked_lp_slot0 {t : SvmState} {Hpost : PortfolioHeader} {Lpost : Leg} {Mpost : Market}
    (hE : m4StaticEnv t) (hSp : t.stackSp.toNat ≤ gArgsBufV.toNat)
    (hH : PortfolioHeader.read t gLpDataV = Hpost)
    (hL0 : Leg.read t (legPtrAt gLpDataV 0) = Lpost) (hM1 : Market.read t gMkt1DataV = Mpost)
    (hInact : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → (Leg.read t (legPtrAt gLpDataV j)).active = 0)
    (hLive : Lpost.lastRefreshSlot = 100 ∧ Lpost.bankruptMark = 0 ∧ Lpost.cachedMm ≤ Lpost.lockedMm ∧
      Lpost.market = fMktKey ∧ Mpost.magic = MAGIC_MARKET ∧ Lpost.side ≠ SIDE_FLAT ∧
      0 < Lpost.rawBasis.toNat ∧ Lpost.entryK = TypedGeneralLiveness.kSideOf Lpost Mpost ∧
      (if (100 : UInt64) ≥ Mpost.lastOracleSlot then 100 - Mpost.lastOracleSlot else 0) ≤ Mpost.maxStaleness ∧
      ((Mpost.lastOracleSlot != 100 || Lpost.postOracle == 1) = true) ∧
      Lpost.cachedMm.toNat = newMarginNat Lpost Mpost Mpost.mmBps ∧
      Lpost.cachedIm.toNat = newMarginNat Lpost Mpost Mpost.imBps ∧ SyncFits Lpost Mpost Hpost) :
    LockedPortfolio gLpDataV gFreshCtxV 100 t := by
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp (by decide)
  refine ⟨hSpHi, fun t' hBel j hj hAct _ => ?_⟩
  have hMem : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLeg : Leg.read t' (legPtrAt gLpDataV j) = Leg.read t (legPtrAt gLpDataV j) :=
    Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfS.leg hj).vl hMem fun _ _ h => h
  by_cases hj0 : j = 0
  · subst hj0
    have hE' := m4StaticEnv_pres hE hSp (Below.weaken (fun _ => False.elim) hBel)
    have hH' := (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMem fun _ _ h => h).trans hH
    have hM' := (Market.read_eq_of_memStackOr gQuadFrame_tkLp.pfS.vm hMem fun _ _ h => h).trans hM1
    have hL0' := hLeg.trans hL0
    have hMkL : readPubkey t' (legPtrAt gLpDataV 0 + Leg.marketOff) = fMktKey :=
      (congrArg Leg.market hL0').trans hLive.2.2.2.1
    have hK1 : readPubkey t' (AccountView.keyPtr gMkt1AccV) = fMktKey := hE'.2.2.2.2.2.2.2.1
    have hArr : findMktInArrLoop gMktArrV (legPtrAt gLpDataV 0 + Leg.marketOff) 0 1 t' = .ok gMkt1AccV t' := by
      rw [findMktInArrLoop]
      simp only [show (0 : UInt64) < 1 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
        Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hE'.2.2.2.2.2.1, pubkeyEq_eval,
        hK1, hMkL, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
    have hPid0 : t'.readU64 gFreshCtxV = gPidV := u64_add_0 gFreshCtxV ▸ hE'.1
    refine ⟨hL0' ▸ hLive.1, hL0' ▸ hLive.2.1, hL0' ▸ hLive.2.2.1, ⟨gMkt1AccV, gMkt1AccV, ?_,
      Or.inl ⟨by decide, rfl⟩, by decide, ⟨sv_of_lt (by decide),
      (by rw [hPid0, hE'.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.1]), hE'.2.2.2.2.2.2.2.2.2.1,
      hM' ▸ hLive.2.2.2.2.1, hL0' ▸ hLive.2.2.2.2.2.1, hL0' ▸ hLive.2.2.2.2.2.2.1, hL0' ▸ hLive.2.1,
      hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.1, hM' ▸ hLive.2.2.2.2.2.2.2.2.1,
      hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.2.2.1, hL0' ▸ hM' ▸ hLive.2.2.2.2.2.2.2.2.2.2.1,
      hL0' ▸ hM' ▸ hH' ▸ hLive.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩, ?_⟩
    · simp only [hE'.2.1, hE'.2.2.1, show (1 : UInt64) > 0 by decide, ↓reduceIte]
      exact hArr
    · dsimp only
      rw [show gMkt1AccV.dataPtr = gMkt1DataV from rfl, hL0', hM']
      exact hLive.2.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd (hInact j hj hj0) (hLeg ▸ hAct)

/-- Reusable `LockedPortfolio` for Taker (slot 0 closed/flat, slot 1 = `m4SibVal` on ETH market). -/
theorem m4Locked_taker_sib1 {t : SvmState} {Hpost : PortfolioHeader} (hE : m4StaticEnv t)
    (hSp : t.stackSp.toNat ≤ gArgsBufV.toNat) (hH : PortfolioHeader.read t gTakerDataV = Hpost)
    (hL0 : (Leg.read t (legPtrAt gTakerDataV 0)).active = 0 ∨ (Leg.read t (legPtrAt gTakerDataV 0)).side = SIDE_FLAT)
    (hL1 : Leg.read t (legPtrAt gTakerDataV 1) = m4SibVal)
    (hInact : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 → (Leg.read t (legPtrAt gTakerDataV j)).active = 0)
    (hFits : SyncFits m4SibVal m4EthMktVal Hpost) : LockedPortfolio gTakerDataV gFreshCtxV 100 t := by
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp (by decide)
  refine ⟨hSpHi, fun t' hBel j hj hAct hSide => ?_⟩
  have hMem : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLeg : Leg.read t' (legPtrAt gTakerDataV j) = Leg.read t (legPtrAt gTakerDataV j) :=
    Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg hj).vl hMem fun _ _ h => h
  by_cases hj0 : j = 0
  · subst hj0
    exact hL0.elim (fun ha => absurd ha (hLeg ▸ hAct)) (fun hs => absurd hs (hLeg ▸ hSide))
  · by_cases hj1 : j = 1
    · subst hj1
      have hE' := m4StaticEnv_pres hE hSp (Below.weaken (fun _ => False.elim) hBel)
      have hH' := (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) hMem fun _ _ h => h).trans hH
      have hL1' := hLeg.trans hL1
      have hMkL : readPubkey t' (legPtrAt gTakerDataV 1 + Leg.marketOff) = mEthMktKey :=
        (congrArg Leg.market hL1').trans rfl
      have hK1 : readPubkey t' (AccountView.keyPtr gMkt1AccV) = fMktKey := hE'.2.2.2.2.2.2.2.1
      have hM2' := hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hArr : findMktInArrLoop gMktArrV (legPtrAt gTakerDataV 1 + Leg.marketOff) 0 1 t' = .ok 0 t' := by
        rw [findMktInArrLoop]
        simp only [show (0 : UInt64) < 1 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
          Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hE'.2.2.2.2.2.1, pubkeyEq_eval,
          hK1, hMkL, show (fMktKey == mEthMktKey) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [findMktInArrLoop]
        simp only [show ¬ ((0 : UInt64) + 1 < 1) by decide, ↓reduceDIte, Pure.pure, SolanaM.pure]
      have hNxt : AccountView.nextCursor gFeedAccV t' = .ok gMkt2AccV t' := by
        unfold AccountView.nextCursor
        simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64, rawLoadU8,
          hE'.2.2.2.2.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte]
        congr 1
      have hTr : findMktInTrailLoop gFeedAccV (legPtrAt gTakerDataV 1 + Leg.marketOff) 2 t' =
          .ok gMkt2AccV t' := by
        rw [findMktInTrailLoop]
        simp only [show (2 : UInt64) > 0 by decide, ↓reduceDIte, Bind.bind, SolanaM.bind, rawLoadU8,
          hE'.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte, pubkeyEq_eval,
          hE'.2.2.2.2.2.2.2.2.2.2.2.1, hMkL, show (fFeedKey == mEthMktKey) = false by decide,
          Bool.false_eq_true, hNxt]
        rw [findMktInTrailLoop]
        simp only [show (2 : UInt64) - 1 > 0 by decide, ↓reduceDIte, Bind.bind, SolanaM.bind, rawLoadU8,
          hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte, pubkeyEq_eval,
          hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMkL, beq_self_eq_true, Pure.pure, SolanaM.pure]
      have hPid0 : t'.readU64 gFreshCtxV = gPidV := u64_add_0 gFreshCtxV ▸ hE'.1
      refine ⟨hL1' ▸ by decide, hL1' ▸ by decide, hL1' ▸ by decide, ⟨gMkt2AccV, 0, ?_,
        Or.inr ⟨rfl, (by
          rw [hE'.2.2.2.2.1]
          decide), ?_⟩, by decide, ?_⟩, ?_⟩
      · simp only [hE'.2.1, hE'.2.2.1, show (1 : UInt64) > 0 by decide, ↓reduceIte]
        exact hArr
      · rw [hE'.2.2.2.1, hE'.2.2.2.2.1]
        exact hTr
      · refine ⟨sv_of_lt (by decide), (by rw [hPid0, hE'.2.2.2.2.2.2.1, hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
          hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM2' ▸ by decide, hL1' ▸ by decide, hL1' ▸ by decide,
          hL1' ▸ by decide, hL1' ▸ hM2' ▸ by decide, hM2' ▸ by decide, hL1' ▸ hM2' ▸ by decide,
          hL1' ▸ hM2' ▸ by decide, hL1' ▸ hM2' ▸ hH' ▸ hFits⟩
      · dsimp only
        rw [show gMkt2AccV.dataPtr = gMkt2DataV from rfl, hL1', hM2']
        decide
    · exact absurd (hInact j hj hj0 hj1) (hLeg ▸ hAct)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Lock."

end Percolator.Verify.AbstractWinnerMode4Lock
