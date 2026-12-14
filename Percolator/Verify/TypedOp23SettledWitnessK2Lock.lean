import Percolator.Verify.TypedOp23SettledWitnessK2Offer

/-!
Helper `k2Lp_locked_mkt2` proving `LockedPortfolio` on LP's active sibling leg (Market 2, slot 1)
during Offer 0's off-mark `multiGateS` check in the `k = 2` witness (`TypedOp23SettledWitnessK2`),
using `BatchOtherMkts.2` (the P1 #2 sibling-market frame fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2Lock

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedLiqForwardHelpers (SuppliedLiveLeg)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledBatchModel
open Percolator.Verify.TypedOp23SettledBatchHyps Percolator.Verify.TypedOp23SettledWitnessOffer
open Percolator.Verify.TypedOp23SettledWitnessK2Fix Percolator.Verify.TypedOp23SettledWitnessK2Vals
open Percolator.Verify.TypedOp23SettledWitnessK2Offer

theorem k2Fin_cases (i : Fin k2Front.k.toNat) : i.val = 0 ∨ i.val = 1 := by
  have hlt : i.val < 2 := k2K_eq_two ▸ i.isLt
  omega

theorem k2Fin2 {P : Fin k2Front.k.toNat → Prop}
    (h0 : ∀ i, i.val = 0 → P i) (h1 : ∀ i, i.val = 1 → P i) (i : Fin k2Front.k.toNat) : P i :=
  (k2Fin_cases i).elim (h0 i) (h1 i)

theorem k2PairNe {P : Fin k2Front.k.toNat → Fin k2Front.k.toNat → Prop}
    (h01 : ∀ i j, i.val = 0 → j.val = 1 → P i j) (h10 : ∀ i j, i.val = 1 → j.val = 0 → P i j)
    (i j : Fin k2Front.k.toNat) (hNe : i ≠ j) : P i j := by
  rcases k2Fin_cases i with hi | hi
  · rcases k2Fin_cases j with hj | hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hNe
    · exact h01 i j hi hj
  · rcases k2Fin_cases j with hj | hj
    · exact h10 i j hi hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hNe

theorem k2InactTaker {j : UInt64} (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (Leg.read k2StateLoop (legPtrAt k2TakerDataV j)).active = 0 := by
  have hV := k2Loop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJ : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by
    have : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
    omega
  rcases hJ with h2 | h3 | h4 | h5 | h6 | h7
  · exact (show j = 2 from UInt64.toNat_inj.mp h2) ▸ hV.1
  · exact (show j = 3 from UInt64.toNat_inj.mp h3) ▸ hV.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp h4) ▸ hV.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp h5) ▸ hV.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp h6) ▸ hV.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp h7) ▸ hV.2.2.2.2.2

theorem k2InactLp {j : UInt64} (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (Leg.read k2StateLoop (legPtrAt k2LpDataV j)).active = 0 := by
  have hV := k2Loop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJ : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by
    have : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
    omega
  rcases hJ with h2 | h3 | h4 | h5 | h6 | h7
  · exact (show j = 2 from UInt64.toNat_inj.mp h2) ▸ hV.1
  · exact (show j = 3 from UInt64.toNat_inj.mp h3) ▸ hV.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp h4) ▸ hV.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp h5) ▸ hV.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp h6) ▸ hV.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp h7) ▸ hV.2.2.2.2.2

theorem k2NotWall {p n : Ptr}
    (hd : spansDisjoint p n k2DDataV Dex.size) (ht : spansDisjoint p n k2TakerDataV PflOff.size)
    (hl : spansDisjoint p n k2LpDataV PflOff.size)
    (hm1 : spansDisjoint p n (AccountView.dataPtr k2Mkt1AccV) MktOff.size)
    (hm2 : spansDisjoint p n (AccountView.dataPtr k2Mkt2AccV) MktOff.size)
    {x : Ptr} (hx : inSpan p n x) :
    ¬ BatchWall k2Front.dData k2Front.takerData k2Front.lpData
      (fun r : Fin k2Front.k.toNat => AccountView.dataPtr (k2Step0Offer r).o.mkt) x := by
  have hp := k2Prefix_ok
  rw [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
  intro hw
  rcases hw with h1 | h2 | h3 | ⟨r, h4⟩
  · exact not_inSpan_of_spansDisjoint hd h1 hx
  · exact not_inSpan_of_spansDisjoint ht h2 hx
  · exact not_inSpan_of_spansDisjoint hl h3 hx
  · rcases k2Fin_cases r with hr0 | hr1
    · simp only [k2Step0Offer, hr0, ↓reduceDIte, k2Step0Offer0, k2Offer0] at h4
      exact not_inSpan_of_spansDisjoint hm1 h4 hx
    · simp only [k2Step0Offer, show r.val ≠ 0 by omega, ↓reduceDIte, k2Step0Offer1, k2Offer1] at h4
      exact not_inSpan_of_spansDisjoint hm2 h4 hx

private theorem k2ReadPubkey_eq {s t : SvmState} {p : Ptr} (hv : SpanValid p 32)
    (h : ∀ x, inSpan p 32 x → t.mem x = s.mem x) : readPubkey t p = readPubkey s p := by
  have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) : t.readU64 (p + off) = s.readU64 (p + off) := by
    have hV := hv.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hA := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact h x ⟨by omega, by omega⟩
  unfold readPubkey
  have w0 := hW 0 (by decide)
  rw [u64_add_0] at w0
  rw [w0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

private theorem k2PubkeyEq_eval {s : SvmState} {a b : Ptr} :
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

theorem k2Step0_px_fq (i : Fin k2Front.k.toNat) :
    (i.val = 0 → (k2Step0Offer i).px0 = 1001000 ∧ (k2Step0Offer i).fq0 = 1000000) ∧
    (i.val = 1 → (k2Step0Offer i).px0 = 999000 ∧ (k2Step0Offer i).fq0 = 500000) := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · unfold BatchStep0Offer.px0 BatchStep0Offer.fq0
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, h0]
    exact ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · unfold BatchStep0Offer.px0 BatchStep0Offer.fq0
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, h1]
    exact ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem k2Fold1_eq :
    batchFold k2StateLoop.slot k2D0 k2Ht0 k2Hlp0 (fun r => (k2Step0Offer r).toFold) 1
      (by
        rw [k2K_eq_two]
        decide) =
      batchStepState k2D0 k2Ht0 k2Hlp0 k2M1 k2LL0 k2LS0 1 1 1000000 1001000 100 := by
  have h0lt : (0 : Nat) < k2Front.k.toNat := by
    rw [k2K_eq_two]
    decide
  rw [batchFold_succ, batchFold_zero]
  have hP0 := (k2Step0_px_fq ⟨0, h0lt⟩).1 rfl
  rw [k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.2.1]
  unfold BatchStep0Offer.toFold
  rw [hP0.1, hP0.2]
  simp only [k2Step0Offer, ↓reduceDIte, k2Step0Offer0, k2Offer0]

theorem k2Lp_locked_mkt2 {t : SvmState} {Hpost : PortfolioHeader}
    (hSpT : t.stackSp.toNat ≤ k2FreshCtxV.toNat)
    (hFresh : ∀ c : UInt64, c.toNat + 8 ≤ 40 →
      t.readU64 (k2FreshCtxV + c) = k2StateLoop.readU64 (k2FreshCtxV + c))
    (hMem : MemBelowBoundOr k2CtxBufV.toNat k2StateLoop t
      (BatchWall k2Front.dData k2Front.takerData k2Front.lpData
        (fun r : Fin k2Front.k.toNat => AccountView.dataPtr (k2Step0Offer r).o.mkt)))
    (hH : PortfolioHeader.read t k2LpDataV = Hpost)
    (hHVal : Hpost = postTradeHdrS k2M1 k2Ht0 k2Hlp0 k2LL0 k2LS0 1000000 1001000 100)
    (hL0 : (Leg.read t (legPtrAt k2LpDataV 0)).side = SIDE_FLAT)
    (hL1 : Leg.read t (legPtrAt k2LpDataV 1) = k2LS1)
    (hM2 : Market.read t (AccountView.dataPtr k2Mkt2AccV) = k2M2)
    (hRest : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read t (legPtrAt k2LpDataV j)).active = 0) :
    LockedPortfolio k2LpDataV k2FreshCtxV 100 t := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  have hSpHi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpT (by decide)
  have hPfS : PFrame k2DDataV (AccountView.dataPtr k2Mkt2AccV) k2LpDataV :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hRdOut (p n : Ptr) (hGe : k2CtxBufV.toNat ≤ p.toNat)
      (hDisj : ∀ x, inSpan p n x → ¬ BatchWall k2Front.dData k2Front.takerData k2Front.lpData
        (fun r : Fin k2Front.k.toNat => AccountView.dataPtr (k2Step0Offer r).o.mkt) x) :
      ∀ x, inSpan p n x → t.mem x = k2StateLoop.mem x :=
    fun x hx => hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hGe hx.1), hDisj x hx⟩)
  have hArr0 : t.readU64 (k2MktArrV + 0) = k2Mkt1AccV := by
    have hEq := readU64_eq_of_memEqRange (by decide) (hRdOut k2MktArrV 8 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))
    have hBase : k2StateLoop.readU64 k2MktArrV = k2Mkt1AccV := by
      have := hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [u64_add_0] at this
    simpa only [u64_add_0] using hEq.trans hBase
  have hArr1 : t.readU64 (k2MktArrV + 8) = k2Mkt2AccV := by
    have hEq := readU64_eq_of_memEqRange (by decide) (hRdOut (k2MktArrV + 8) 8 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))
    exact hEq.trans (hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hK1 : readPubkey t (AccountView.keyPtr k2Mkt1AccV) = k2Mkt1Key :=
    (k2ReadPubkey_eq (by decide) (hRdOut (AccountView.keyPtr k2Mkt1AccV) 32 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))).trans
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK2 : readPubkey t (AccountView.keyPtr k2Mkt2AccV) = k2Mkt2Key :=
    (k2ReadPubkey_eq (by decide) (hRdOut (AccountView.keyPtr k2Mkt2AccV) 32 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))).trans
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOwn2 : readPubkey t (AccountView.ownerPtr k2Mkt2AccV) = k2ProgId :=
    (k2ReadPubkey_eq (by decide) (hRdOut (AccountView.ownerPtr k2Mkt2AccV) 32 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))).trans
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPid : readPubkey t k2PidV = k2ProgId :=
    (k2ReadPubkey_eq (by decide) (hRdOut k2PidV 32 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))).trans
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLen2 : t.readU64 (k2Mkt2AccV + ABI.accDataLenOffset) = Market.size :=
    (readU64_eq_of_memEqRange (by decide) (hRdOut (k2Mkt2AccV + ABI.accDataLenOffset) 8 (by decide)
      (fun _ hx => k2NotWall (by decide) (by decide) (by decide) (by decide) (by decide) hx))).trans
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hSpHi, fun t' hBel j hj hAct hSide => ?_⟩
  have hMemT' : MemStackOr t t' (fun _ => False) := fun x hx =>
    hBel.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hSpHi)) Or.inr)
  have hLegT' : Leg.read t' (legPtrAt k2LpDataV j) = Leg.read t (legPtrAt k2LpDataV j) :=
    Leg.read_eq_of_memStackOr (hPfS.leg hj).vl hMemT' fun _ _ h => h
  by_cases hj0 : j = 0
  · subst hj0
    rw [hLegT', hL0] at hSide
    exact absurd rfl hSide
  · by_cases hj1 : j = 1
    · subst hj1
      have hL1' : Leg.read t' (legPtrAt k2LpDataV 1) = k2LS1 := hLegT'.trans hL1
      have hH' : PortfolioHeader.read t' k2LpDataV = Hpost :=
        (PortfolioHeader.read_eq_of_memStackOr (by decide) hMemT' fun _ _ h => h).trans hH
      have hM2' : Market.read t' (AccountView.dataPtr k2Mkt2AccV) = k2M2 :=
        (Market.read_eq_of_memStackOr hPfS.vm hMemT' fun _ _ h => h).trans hM2
      have hF0 : t'.readU64 k2FreshCtxV = k2PidV := by
        have h1 := readU64_eq_of_memEqRange (a := k2FreshCtxV) (by decide) fun x hx =>
          hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT hx.1), id⟩)
        simpa only [u64_add_0] using h1.trans ((hFresh 0 (by decide)).trans hv.2.2.2.2.2.1)
      have hF8 : t'.readU64 (k2FreshCtxV + 8) = k2MktArrV := by
        have h1 := readU64_eq_of_memEqRange (a := k2FreshCtxV + 8) (by decide) fun x hx =>
          hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT (Nat.le_trans (by decide) hx.1)), id⟩)
        exact h1.trans ((hFresh 8 (by decide)).trans hv.2.2.2.2.2.2.1)
      have hF16 : t'.readU64 (k2FreshCtxV + 16) = 2 := by
        have h1 := readU64_eq_of_memEqRange (a := k2FreshCtxV + 16) (by decide) fun x hx =>
          hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT (Nat.le_trans (by decide) hx.1)), id⟩)
        exact h1.trans ((hFresh 16 (by decide)).trans hv.2.2.2.2.2.2.2.1)
      have hA0' : t'.readU64 (k2MktArrV + 0) = k2Mkt1AccV :=
        (readU64_eq_of_memEqRange (by decide) fun x hx =>
          hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT (Nat.le_trans (by decide) hx.1)), id⟩)).trans hArr0
      have hA1' : t'.readU64 (k2MktArrV + 8) = k2Mkt2AccV :=
        (readU64_eq_of_memEqRange (by decide) fun x hx =>
          hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT (Nat.le_trans (by decide) hx.1)), id⟩)).trans hArr1
      have hK1' : readPubkey t' (AccountView.keyPtr k2Mkt1AccV) = k2Mkt1Key :=
        (k2ReadPubkey_eq (by decide) fun x hx =>
          hMemT' x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx.1), id⟩)).trans hK1
      have hK2' : readPubkey t' (AccountView.keyPtr k2Mkt2AccV) = k2Mkt2Key :=
        (k2ReadPubkey_eq (by decide) fun x hx =>
          hMemT' x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx.1), id⟩)).trans hK2
      have hOwn2' : readPubkey t' (AccountView.ownerPtr k2Mkt2AccV) = k2ProgId :=
        (k2ReadPubkey_eq (by decide) fun x hx =>
          hMemT' x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx.1), id⟩)).trans hOwn2
      have hPid' : readPubkey t' k2PidV = k2ProgId :=
        (k2ReadPubkey_eq (by decide) fun x hx =>
          hMemT' x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx.1), id⟩)).trans hPid
      have hLen2' : t'.readU64 (k2Mkt2AccV + ABI.accDataLenOffset) = Market.size :=
        (readU64_eq_of_memEqRange (by decide) fun x hx =>
          hMemT' x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx.1), id⟩)).trans hLen2
      have hMkL : readPubkey t' (legPtrAt k2LpDataV 1 + Leg.marketOff) = k2Mkt2Key :=
        congrArg Leg.market hL1'
      have hArr : findMktInArrLoop k2MktArrV (legPtrAt k2LpDataV 1 + Leg.marketOff) 0 2 t' =
          .ok k2Mkt2AccV t' := by
        rw [findMktInArrLoop]
        simp only [show (0 : UInt64) < 2 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
          Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hA0', k2PubkeyEq_eval, hK1', hMkL,
          show (k2Mkt1Key == k2Mkt2Key) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (0 : UInt64) + 1 = 1 from rfl]
        rw [findMktInArrLoop]
        simp only [show (1 : UInt64) < 2 by decide, ↓reduceDIte, show (1 : UInt64) * 8 = 8 from rfl,
          Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hA1', k2PubkeyEq_eval, hK2', hMkL,
          beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
      refine ⟨hL1' ▸ rfl, hL1' ▸ rfl, hL1' ▸ by decide,
        ⟨k2Mkt2AccV, k2Mkt2AccV, ?_, Or.inl ⟨by decide, rfl⟩, by decide, ?_⟩, ?_⟩
      · simp only [hF8, hF16, show (2 : UInt64) > 0 by decide, ↓reduceIte]
        exact hArr
      · refine ⟨(hPfS.leg hj).vl, ?_, hLen2', hM2' ▸ rfl, hL1' ▸ by decide, hL1' ▸ by decide,
          hL1' ▸ rfl, hL1' ▸ hM2' ▸ rfl, hM2' ▸ by decide, hM2' ▸ hL1' ▸ by decide,
          hL1' ▸ hM2' ▸ by decide, hL1' ▸ hM2' ▸ hH' ▸ hHVal ▸ by decide⟩
        rw [hF0, hOwn2', hPid']
      · dsimp only
        rw [hL1', hM2']
        decide
    · rw [hLegT', hRest j hj hj0 hj1] at hAct
      exact absurd rfl hAct

end Percolator.Verify.TypedOp23SettledWitnessK2Lock

#print axioms Percolator.Verify.TypedOp23SettledWitnessK2Lock.k2Lp_locked_mkt2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2Lock."
