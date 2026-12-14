import Percolator.Verify.TypedOp23LpGrowAmmBody

/-!
Quadratic impact (`quad_cont_ok`) and EWMA vol / VPIN toxic-flow / basis-lag surcharge
(`pads_cont_ok`) continuation lemmas for the `isReducing = false` branch of `oracleAmmQuoteBody`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowAmmPads

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedOp23LpGrowAmmBody

theorem u64_ofNat_eq {q : UInt64} {n : Nat} (h : q.toNat = n) : q = UInt64.ofNat n := by
  rw [← h]
  exact UInt64.ofNat_toNat.symm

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
  by_cases hQ : quadBps > 0
  · simp only [hQ, ↓reduceIte]
    have hInvNz : maxInv ≠ 0 := fun e => by
      subst e
      exact absurd hInv (by decide)
    refine seq_mul hInvNz (hFit hQ) (room.mono (by omega)) fun uRaw t1 f1 huR => ?_
    let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
    have huLe : u.toNat ≤ BPS_DEN.toNat := by
      dsimp only [u]
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    have huSqFit : floorMulDiv u.toNat u.toNat BPS_DEN.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_right u.toNat u.toNat BPS_DEN.toNat huLe) u.toNat_lt
    refine seq_mul bpsDen_ne_zero huSqFit (f1.1.room_after room |>.mono (by omega)) fun uSq t2 f2 huSq => ?_
    have huSqLe : uSq.toNat ≤ BPS_DEN.toNat := by
      rw [huSq]
      exact Nat.le_trans (floorMulDiv_le_right u.toNat u.toNat BPS_DEN.toNat huLe) huLe
    have hQFit : floorMulDiv uSq.toNat quadBps.toNat BPS_DEN.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_right uSq.toNat quadBps.toNat BPS_DEN.toNat huSqLe) quadBps.toNat_lt
    refine seq_mul bpsDen_ne_zero hQFit ((f1.1.trans f2.1).room_after room |>.mono (by omega))
      fun qv t3 f3 hqv => ?_
    have hEq : qv = lpGrowQuadVal postInv maxInv quadBps := by
      rw [u64_ofNat_eq hqv]
      unfold lpGrowQuadVal
      simp only [hQ, ↓reduceIte]
      have huR' : uRaw = UInt64.ofNat (floorMulDiv postInv.toNat BPS_DEN.toNat maxInv.toNat) := u64_ofNat_eq huR
      have huSq' : uSq = UInt64.ofNat (floorMulDiv u.toNat u.toNat BPS_DEN.toNat) := u64_ofNat_eq huSq
      rw [huSq', ← huR']
    rw [hEq]
    exact hK t3 ((f1.trans f2).trans f3)
  · simp only [hQ, ↓reduceIte]
    have hEq : (0 : UInt64) = lpGrowQuadVal postInv maxInv quadBps := by
      unfold lpGrowQuadVal
      simp only [hQ, ↓reduceIte]
    exact seq_pure (hEq ▸ hK s (Fr.refl s 24))

theorem pads_cont_ok (d sPtr : Ptr) (isBuying : Bool)
    (markP feedP decaySlots curVol curFlow : UInt64) (s : SvmState)
    (hd : SpanValid d AmmOff.size) (hs : SpanValid sPtr AmmOff.slotStride)
    (K : UInt64 → UInt64 → UInt64 → SolanaM Unit) (P : SvmState → Prop)
    (hVol : decaySlots > 0 → (s.readU16 (d + AmmOff.volMultBps)).toUInt64 > 0 → curVol > 0 →
      floorMulDiv curVol.toNat (s.readU16 (d + AmmOff.volMultBps)).toUInt64.toNat
        (BPS_DEN * VOL_SUB_SCALE).toNat < 2 ^ 64)
    (hTox : decaySlots > 0 → (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 > 0 →
      let hitMag := if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
        else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
      floorMulDiv hitMag.toNat (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64.toNat FLOW_ZERO.toNat < 2 ^ 64)
    (hBas : (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 > 0 → feedP > 0 →
      let gap := if markP > feedP then markP - feedP else feedP - markP
      let bBps := floorMulDiv gap.toNat BPS_DEN.toNat feedP.toNat
      bBps < 2 ^ 64 ∧ floorMulDiv bBps (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64.toNat BPS_DEN.toNat < 2 ^ 64)
    (room : StackRoom s 32)
    (hK : ∀ t, Fr s t 32 →
      ∃ u, K (lpGrowVolPadVal decaySlots (s.readU16 (d + AmmOff.volMultBps)).toUInt64
          (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curVol)
        (lpGrowToxicPadVal isBuying decaySlots (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curFlow)
        (lpGrowBasisPadVal (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 markP feedP) t =
        .ok () u ∧ P u) :
    ∃ u, (do
      let toxMax := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
      let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
      let volPad ←
        if decaySlots > 0 && volMult > 0 && curVol > 0 then do
          let vp ← LeanSVM.Math.mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
          pure (if toxMax > 0 && vp > toxMax then toxMax else vp)
        else pure 0
      let toxicPad ←
        if decaySlots > 0 && toxMax > 0 then do
          let hitMag :=
            if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
            else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
          let tp ← LeanSVM.Math.mulDiv64 hitMag toxMax FLOW_ZERO
          pure (if tp < toxMax then tp else toxMax)
        else pure 0
      let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
      let basisPad ←
        if basMult > 0 && feedP > 0 then do
          let gap := if markP > feedP then markP - feedP else feedP - markP
          let bBps ← LeanSVM.Math.mulDiv64 gap BPS_DEN feedP
          let bp ← LeanSVM.Math.mulDiv64 bBps basMult BPS_DEN
          pure (if bp < BPS_DEN then bp else BPS_DEN)
        else pure 0
      K volPad toxicPad basisPad) s = .ok () u ∧ P u := by
  have _ := hs
  refine seq_ld rfl (seq_ld rfl ?_)
  let toxMax := (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64
  let volMult := (s.readU16 (d + AmmOff.volMultBps)).toUInt64
  have contB : ∀ (volPad toxicPad : UInt64) (t2 : SvmState), Fr s t2 16 →
      volPad = lpGrowVolPadVal decaySlots volMult toxMax curVol →
      toxicPad = lpGrowToxicPadVal isBuying decaySlots toxMax curFlow →
      ∃ u, (do
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if basMult > 0 && feedP > 0 then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← LeanSVM.Math.mulDiv64 gap BPS_DEN feedP
            let bp ← LeanSVM.Math.mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        K volPad toxicPad basisPad) t2 = .ok () u ∧ P u := by
    intro volPad toxicPad t2 f02 hvp htp
    subst hvp
    subst htp
    refine seq_ld rfl ?_
    rw [rd16 f02.2 hd (by decide)]
    let basMult := (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64
    by_cases hB0 : basMult > 0 ∧ feedP > 0
    · obtain ⟨h1, h2⟩ := hB0
      have hBt : (decide ((s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 > 0) && decide (feedP > 0)) = true := by
        have h1' : (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 > 0 := h1
        simp [h1', h2]
      have hFnz : feedP ≠ 0 := fun e => by
        subst e
        exact absurd h2 (by decide)
      obtain ⟨hb1, hb2⟩ := hBas h1 h2
      simp only [hBt, ↓reduceIte]
      have r2 : StackRoom t2 16 := f02.1.room_after room
      refine seq_mul hFnz hb1 (r2.mono (by omega)) fun bBps t2a f2a hbb => ?_
      refine seq_mul bpsDen_ne_zero (hbb.symm ▸ hb2) (f2a.1.room_after r2) fun bp t3 f3 hbp => ?_
      refine seq_pure ?_
      have hEq : (if bp < BPS_DEN then bp else BPS_DEN) = lpGrowBasisPadVal basMult markP feedP := by
        rw [u64_ofNat_eq hbp, hbb]
        unfold lpGrowBasisPadVal
        simp only [h1, h2, and_self, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb1]
        rfl
      rw [hEq]
      exact hK t3 ((f02.trans f2a).trans f3)
    · have hBf : (decide ((s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 > 0) && decide (feedP > 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Classical.byContradiction fun hn => hB0 ⟨Classical.byContradiction fun h => hn (Or.inl h),
          Classical.byContradiction fun h => hn (Or.inr h)⟩
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      have hEq : (0 : UInt64) = lpGrowBasisPadVal basMult markP feedP := by
        unfold lpGrowBasisPadVal
        simp only [hB0, ↓reduceIte]
      exact seq_pure (hEq ▸ hK t2 (f02.mono (by omega)))
  have contT : ∀ (volPad : UInt64) (t1 : SvmState), Fr s t1 8 →
      volPad = lpGrowVolPadVal decaySlots volMult toxMax curVol →
      ∃ u, (do
        let toxicPad ←
          if decaySlots > 0 && toxMax > 0 then do
            let hitMag :=
              if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
              else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
            let tp ← LeanSVM.Math.mulDiv64 hitMag toxMax FLOW_ZERO
            pure (if tp < toxMax then tp else toxMax)
          else pure 0
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if basMult > 0 && feedP > 0 then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← LeanSVM.Math.mulDiv64 gap BPS_DEN feedP
            let bp ← LeanSVM.Math.mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        K volPad toxicPad basisPad) t1 = .ok () u ∧ P u := by
    intro volPad t1 f1 hvp
    by_cases hT : decaySlots > 0 ∧ toxMax > 0
    · obtain ⟨h1, h2⟩ := hT
      have hBt : (decide (decaySlots > 0) && decide (toxMax > 0)) = true := by simp [h1, h2]
      simp only [hBt, ↓reduceIte]
      refine seq_mul flowZero_ne_zero (hTox h1 h2) (f1.1.room_after room |>.mono (by omega)) fun tp t2 f2 htp => ?_
      refine seq_pure (contB volPad _ t2 (f1.trans f2) hvp ?_)
      rw [u64_ofNat_eq htp]
      unfold lpGrowToxicPadVal
      simp only [h1, h2, and_self, ↓reduceIte]
    · have hBf : (decide (decaySlots > 0) && decide (toxMax > 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Classical.byContradiction fun hn => hT ⟨Classical.byContradiction fun h => hn (Or.inl h),
          Classical.byContradiction fun h => hn (Or.inr h)⟩
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      refine seq_pure (contB volPad 0 t1 (f1.mono (by omega)) hvp ?_)
      unfold lpGrowToxicPadVal
      simp only [hT, ↓reduceIte]
  by_cases hV : decaySlots > 0 ∧ volMult > 0 ∧ curVol > 0
  · obtain ⟨h1, h2, h3⟩ := hV
    have hBt : (decide (decaySlots > 0) && decide ((s.readU16 (d + AmmOff.volMultBps)).toUInt64 > 0) &&
        decide (curVol > 0)) = true := by
      have h2' : (s.readU16 (d + AmmOff.volMultBps)).toUInt64 > 0 := h2
      simp [h1, h2', h3]
    simp only [hBt, ↓reduceIte]
    refine seq_mul volScale_ne_zero (hVol h1 h2 h3) (room.mono (by omega)) fun vp t1 f1 hvp => ?_
    refine seq_pure (contT _ t1 f1 ?_)
    rw [u64_ofNat_eq hvp]
    unfold lpGrowVolPadVal
    simp only [h1, h2, h3, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  · have hBf : (decide (decaySlots > 0) && decide ((s.readU16 (d + AmmOff.volMultBps)).toUInt64 > 0) &&
        decide (curVol > 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Classical.byContradiction fun hn => hV ⟨Classical.byContradiction fun h => hn (Or.inl (Or.inl h)),
        Classical.byContradiction fun h => hn (Or.inl (Or.inr h)),
        Classical.byContradiction fun h => hn (Or.inr h)⟩
    simp only [hBf, Bool.false_eq_true, ↓reduceIte]
    refine seq_pure (contT 0 s (Fr.refl s 8) ?_)
    unfold lpGrowVolPadVal
    simp only [hV, ↓reduceIte]

end Percolator.Verify.TypedOp23LpGrowAmmPads

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowAmmPads."
