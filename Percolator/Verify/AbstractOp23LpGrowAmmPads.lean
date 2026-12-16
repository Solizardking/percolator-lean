import Percolator.Verify.AbstractOp23LpGrowAmmBody

/-!
Quadratic impact (`quad_cont_ok`) and EWMA vol / VPIN toxic-flow / basis-lag surcharge (`vol_cont_ok`,
`tox_cont_ok`, `bas_cont_ok`) continuation lemmas for the `isReducing = false` branch of `oracleAmmQuoteBody`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowAmmPads

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractOp23LpGrowAmmBody

theorem u64_ofNat_eq {q : UInt64} {n : Nat} (h : q.toNat = n) : q = UInt64.ofNat n :=
  h ▸ UInt64.ofNat_toNat.symm

theorem quad_cont_ok (postInv maxInv quadBps : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (hInv : 0 < maxInv.toNat)
    (hFit : quadBps > 0 → floorMulDiv postInv.toNat BPS_DEN.toNat maxInv.toNat < 2 ^ 64)
    (room : StackRoom s 24)
    (hK : ∀ t, Fr s t 24 → ∃ u, K (lpGrowQuadVal postInv maxInv quadBps) t = .ok () u ∧ P u) :
    ∃ u, (do
      let quadImp ←
        if quadBps > 0 then do
          let uRaw ← LeanSVM.Math.mulDiv64 postInv BPS_DEN maxInv
          let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
          let uSq ← LeanSVM.Math.mulDiv64 u u BPS_DEN
          LeanSVM.Math.mulDiv64 uSq quadBps BPS_DEN
        else pure 0
      K quadImp) s = .ok () u ∧ P u := by
  unfold lpGrowQuadVal at hK
  by_cases hQ : quadBps > 0
  · simp only [hQ, ↓reduceIte] at hK ⊢
    refine seq_mul (fun e => absurd (e ▸ hInv) (by decide)) (hFit hQ) (room.mono (by omega)) fun uRaw t1 f1 huR => ?_
    have huLe : (if uRaw < BPS_DEN then uRaw else BPS_DEN).toNat ≤ BPS_DEN.toNat := by
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    have huSqLe := floorMulDiv_le_right _ (if uRaw < BPS_DEN then uRaw else BPS_DEN).toNat BPS_DEN.toNat huLe
    refine seq_mul (by decide) (Nat.lt_of_le_of_lt huSqLe (UInt64.toNat_lt _))
      (f1.1.room_after room |>.mono (by omega)) fun uSq t2 f2 huSq => ?_
    refine seq_mul (by decide) (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (huSq ▸ Nat.le_trans huSqLe huLe))
      quadBps.toNat_lt) ((f1.1.trans f2.1).room_after room |>.mono (by omega)) fun qv t3 f3 hqv => ?_
    rw [u64_ofNat_eq hqv, u64_ofNat_eq huSq, u64_ofNat_eq huR]
    exact hK t3 ((f1.trans f2).trans f3)
  · simp only [hQ, ↓reduceIte] at hK ⊢
    exact seq_pure (hK s (Fr.refl s 24))

theorem vol_cont_ok (decaySlots volMult toxMax curVol : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop)
    (hFit : decaySlots > 0 → volMult > 0 → curVol > 0 →
      floorMulDiv curVol.toNat volMult.toNat (BPS_DEN * VOL_SUB_SCALE).toNat < 2 ^ 64)
    (room : StackRoom s 8)
    (hK : ∀ t, Fr s t 8 → ∃ u, K (lpGrowVolPadVal decaySlots volMult toxMax curVol) t = .ok () u ∧ P u) :
    ∃ u, (do
      let volPad ←
        if decaySlots > 0 && volMult > 0 && curVol > 0 then do
          let vp ← LeanSVM.Math.mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
          pure (if toxMax > 0 && vp > toxMax then toxMax else vp)
        else pure 0
      K volPad) s = .ok () u ∧ P u := by
  unfold lpGrowVolPadVal at hK
  by_cases hc : decaySlots > 0 ∧ volMult > 0 ∧ curVol > 0
  · simp only [hc, and_self, decide_true, Bool.and_self, ↓reduceIte] at hK ⊢
    refine seq_mul (by decide) (hFit hc.1 hc.2.1 hc.2.2) room fun vp t f hvp => seq_pure ?_
    simp only [u64_ofNat_eq hvp, Bool.and_eq_true, decide_eq_true_eq]
    exact hK t f
  · simp only [hc, ↓reduceIte] at hK
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, hc, ↓reduceIte]
    exact seq_pure (hK s (Fr.refl s 8))

theorem tox_cont_ok (isBuying : Bool) (decaySlots toxMax curFlow : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop)
    (hFit : decaySlots > 0 → toxMax > 0 →
      let hitMag := if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
        else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
      floorMulDiv hitMag.toNat toxMax.toNat FLOW_ZERO.toNat < 2 ^ 64)
    (room : StackRoom s 8)
    (hK : ∀ t, Fr s t 8 → ∃ u, K (lpGrowToxicPadVal isBuying decaySlots toxMax curFlow) t = .ok () u ∧ P u) :
    ∃ u, (do
      let toxicPad ←
        if decaySlots > 0 && toxMax > 0 then do
          let hitMag :=
            if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
            else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
          let tp ← LeanSVM.Math.mulDiv64 hitMag toxMax FLOW_ZERO
          pure (if tp < toxMax then tp else toxMax)
        else pure 0
      K toxicPad) s = .ok () u ∧ P u := by
  unfold lpGrowToxicPadVal at hK
  by_cases hc : decaySlots > 0 ∧ toxMax > 0
  · simp only [hc, and_self, decide_true, Bool.and_self, ↓reduceIte] at hK ⊢
    refine seq_mul (by decide) (hFit hc.1 hc.2) room fun tp t f htp => seq_pure ?_
    rw [u64_ofNat_eq htp]
    exact hK t f
  · simp only [hc, ↓reduceIte] at hK
    simp only [Bool.and_eq_true, decide_eq_true_eq, hc, ↓reduceIte]
    exact seq_pure (hK s (Fr.refl s 8))

theorem bas_cont_ok (basMult markP feedP : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop)
    (hFit : basMult > 0 → feedP > 0 →
      let gap := if markP > feedP then markP - feedP else feedP - markP
      let bBps := floorMulDiv gap.toNat BPS_DEN.toNat feedP.toNat
      bBps < 2 ^ 64 ∧ floorMulDiv bBps basMult.toNat BPS_DEN.toNat < 2 ^ 64)
    (room : StackRoom s 16)
    (hK : ∀ t, Fr s t 16 → ∃ u, K (lpGrowBasisPadVal basMult markP feedP) t = .ok () u ∧ P u) :
    ∃ u, (do
      let basisPad ←
        if basMult > 0 && feedP > 0 then do
          let gap := if markP > feedP then markP - feedP else feedP - markP
          let bBps ← LeanSVM.Math.mulDiv64 gap BPS_DEN feedP
          let bp ← LeanSVM.Math.mulDiv64 bBps basMult BPS_DEN
          pure (if bp < BPS_DEN then bp else BPS_DEN)
        else pure 0
      K basisPad) s = .ok () u ∧ P u := by
  unfold lpGrowBasisPadVal at hK
  by_cases hc : basMult > 0 ∧ feedP > 0
  · obtain ⟨hb1, hb2⟩ := hFit hc.1 hc.2
    simp only [hc, and_self, decide_true, Bool.and_self, ↓reduceIte] at hK ⊢
    refine seq_mul (gt_ne hc.2) hb1 (room.mono (by omega)) fun bBps t1 f1 hbb => ?_
    refine seq_mul (by decide) (hbb.symm ▸ hb2) (f1.1.room_after room) fun bp t2 f2 hbp => seq_pure ?_
    rw [u64_ofNat_eq hbp, u64_ofNat_eq hbb]
    exact hK t2 (f1.trans f2)
  · simp only [hc, ↓reduceIte] at hK
    simp only [Bool.and_eq_true, decide_eq_true_eq, hc, ↓reduceIte]
    exact seq_pure (hK s (Fr.refl s 16))

end Percolator.Verify.AbstractOp23LpGrowAmmPads

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowAmmPads."
