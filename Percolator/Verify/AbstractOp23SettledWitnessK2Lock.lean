import Percolator.Verify.AbstractOp23SettledWitnessK2Offer

/-!
Helper `k2Lp_locked_mkt2` proving `LockedPortfolio` on LP's active sibling leg (Market 2, slot 1)
during Offer 0's off-mark `multiGateS` check in the `k = 2` witness (`AbstractOp23SettledWitnessK2`),
using `BatchOtherMkts.2` (the P1 #2 sibling-market frame fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledWitnessK2Lock

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractOp23SettledBatchModel Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledWitnessK2Fix Percolator.Verify.AbstractOp23SettledWitnessK2Vals
open Percolator.Verify.AbstractOp23SettledWitnessK2Offer

theorem k2Fin_cases (i : Fin k2Front.k.toNat) : i.val = 0 ∨ i.val = 1 := by
  have hlt : i.val < 2 := k2K_eq_two ▸ i.isLt
  omega

theorem k2Fin2 {P : Fin k2Front.k.toNat → Prop}
    (h0 : ∀ i, i.val = 0 → P i) (h1 : ∀ i, i.val = 1 → P i) (i : Fin k2Front.k.toNat) : P i :=
  (k2Fin_cases i).elim (h0 i) (h1 i)

theorem k2PairNe {P : Fin k2Front.k.toNat → Fin k2Front.k.toNat → Prop}
    (h01 : ∀ i j, i.val = 0 → j.val = 1 → P i j) (h10 : ∀ i j, i.val = 1 → j.val = 0 → P i j)
    (i j : Fin k2Front.k.toNat) (hNe : i ≠ j) : P i j :=
  k2Fin2 (P := fun i => ∀ j, i ≠ j → P i j)
    (fun i hi => k2Fin2 (fun _ hj hNe => absurd (Fin.ext (hi.trans hj.symm)) hNe) fun j hj _ => h01 i j hi hj)
    (fun i hi => k2Fin2 (fun j hj _ => h10 i j hi hj) fun _ hj hNe => absurd (Fin.ext (hi.trans hj.symm)) hNe)
    i j hNe

/-- A leg-slot predicate known at slots `2 .. 7` holds at every slot other than `0` and `1`. -/
private theorem k2Slots_ge2 {P : UInt64 → Prop} (hV : P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7)
    {j : UInt64} (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : P j := by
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

theorem k2InactTaker {j : UInt64} (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (Leg.read k2StateLoop (legPtrAt k2TakerDataV j)).active = 0 :=
  k2Slots_ge2 (P := fun j => (Leg.read k2StateLoop (legPtrAt k2TakerDataV j)).active = 0)
    k2Loop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hj h0 h1

theorem k2InactLp {j : UInt64} (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (Leg.read k2StateLoop (legPtrAt k2LpDataV j)).active = 0 :=
  k2Slots_ge2 (P := fun j => (Leg.read k2StateLoop (legPtrAt k2LpDataV j)).active = 0)
    k2Loop_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hj h0 h1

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

theorem k2Step0_px_fq (i : Fin k2Front.k.toNat) :
    (i.val = 0 → (k2Step0Offer i).px0 = 1001000 ∧ (k2Step0Offer i).fq0 = 1000000) ∧
    (i.val = 1 → (k2Step0Offer i).px0 = 999000 ∧ (k2Step0Offer i).fq0 = 500000) := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  unfold BatchStep0Offer.px0 BatchStep0Offer.fq0
  rw [hp.2.2.2.2.2.2.2.2.2.2.1]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0]
    exact ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · rw [h1]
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
      have hFr (c : UInt64) (hc : c.toNat + 8 ≤ 40) (hV : (k2FreshCtxV + c).toNat + 8 ≤ 2 ^ 64)
          (hGe : k2FreshCtxV.toNat ≤ (k2FreshCtxV + c).toNat) :
          t'.readU64 (k2FreshCtxV + c) = k2StateLoop.readU64 (k2FreshCtxV + c) :=
        (readU64_eq_of_memEqRange hV fun x hx => hBel.1 x
          (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpT (Nat.le_trans hGe hx.1)), id⟩)).trans (hFresh c hc)
      have hF0 : t'.readU64 k2FreshCtxV = k2PidV := by
        simpa only [u64_add_0] using (hFr 0 (by decide) (by decide) (by decide)).trans hv.2.2.2.2.2.1
      have hF8 : t'.readU64 (k2FreshCtxV + 8) = k2MktArrV :=
        (hFr 8 (by decide) (by decide) (by decide)).trans hv.2.2.2.2.2.2.1
      have hF16 : t'.readU64 (k2FreshCtxV + 16) = 2 :=
        (hFr 16 (by decide) (by decide) (by decide)).trans hv.2.2.2.2.2.2.2.1
      have hOut (p n : Ptr) (hD : k2CtxBufV.toNat ≤ p.toNat ∧ spansDisjoint p n k2DDataV Dex.size ∧
          spansDisjoint p n k2TakerDataV PflOff.size ∧ spansDisjoint p n k2LpDataV PflOff.size ∧
          spansDisjoint p n (AccountView.dataPtr k2Mkt1AccV) MktOff.size ∧
          spansDisjoint p n (AccountView.dataPtr k2Mkt2AccV) MktOff.size) :
          memEqRange t'.mem k2StateLoop.mem p n := fun x hx =>
        (hBel.1 x (not_or.mpr ⟨Nat.not_lt.mpr
          (Nat.le_trans hSpT (Nat.le_trans (by decide) (Nat.le_trans hD.1 hx.1))), id⟩)).trans
          (hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hD.1 hx.1),
            k2NotWall hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2 hx⟩))
      have hKeys := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hA0' : t'.readU64 (k2MktArrV + 0) = k2Mkt1AccV :=
        (readU64_eq_of_memEqRange (by decide) (hOut (k2MktArrV + 0) 8 (by decide))).trans
          (hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      have hA1' : t'.readU64 (k2MktArrV + 8) = k2Mkt2AccV :=
        (readU64_eq_of_memEqRange (by decide) (hOut (k2MktArrV + 8) 8 (by decide))).trans
          (hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      have hK1' : readPubkey t' (AccountView.keyPtr k2Mkt1AccV) = k2Mkt1Key :=
        (readPubkey_eq_of_memEqRange (by decide) (hOut _ 32 (by decide))).trans hKeys.1
      have hK2' : readPubkey t' (AccountView.keyPtr k2Mkt2AccV) = k2Mkt2Key :=
        (readPubkey_eq_of_memEqRange (by decide) (hOut _ 32 (by decide))).trans hKeys.2.1
      have hOwn2' : readPubkey t' (AccountView.ownerPtr k2Mkt2AccV) = k2ProgId :=
        (readPubkey_eq_of_memEqRange (by decide) (hOut _ 32 (by decide))).trans hKeys.2.2.1
      have hPid' : readPubkey t' k2PidV = k2ProgId :=
        (readPubkey_eq_of_memEqRange (by decide) (hOut _ 32 (by decide))).trans hKeys.2.2.2.1
      have hLen2' : t'.readU64 (k2Mkt2AccV + ABI.accDataLenOffset) = Market.size :=
        (readU64_eq_of_memEqRange (by decide) (hOut _ 8 (by decide))).trans hKeys.2.2.2.2.1
      have hPk (a b : Ptr) : pubkeyEq a b t' = .ok (decide (readPubkey t' a = readPubkey t' b)) t' :=
        (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩
      have hMkL : readPubkey t' (legPtrAt k2LpDataV 1 + Leg.marketOff) = k2Mkt2Key :=
        congrArg Leg.market hL1'
      have hArr : findMktInArrLoop k2MktArrV (legPtrAt k2LpDataV 1 + Leg.marketOff) 0 2 t' =
          .ok k2Mkt2AccV t' := by
        rw [findMktInArrLoop]
        simp only [show (0 : UInt64) < 2 by decide, ↓reduceDIte, show (0 : UInt64) * 8 = 0 from rfl,
          Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hA0', hPk, hK1', hMkL,
          show decide (k2Mkt1Key = k2Mkt2Key) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (0 : UInt64) + 1 = 1 from rfl]
        rw [findMktInArrLoop]
        simp only [show (1 : UInt64) < 2 by decide, ↓reduceDIte, show (1 : UInt64) * 8 = 8 from rfl,
          Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hA1', hPk, hK2', hMkL,
          decide_true, ↓reduceIte, Pure.pure, SolanaM.pure]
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

end Percolator.Verify.AbstractOp23SettledWitnessK2Lock

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledWitnessK2Lock."
