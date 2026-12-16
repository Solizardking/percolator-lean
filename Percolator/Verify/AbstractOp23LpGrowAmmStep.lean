import Percolator.Verify.AbstractOp23LpGrowAmmPads

/-!
Continuation lemma `lpGrow_branch_cont_ok` for the `isReducing = false` branch of compiled
`OracleAmmMatcher.oracleAmmQuoteBody` (`OracleAmmMatcher.lean:1089-1204`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowAmmStep

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractOp23LpGrowAmmBody
open Percolator.Verify.AbstractOp23LpGrowAmmPads

private theorem util_cont_ok (d : Ptr) (postInv markP feedP lpEquity nAllowed : UInt64)
    (s : SvmState) (K : SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 16)
    (hUtil : s.readU64 (d + AmmOff.maxUtilBps) > 0 →
      let refNotP := if markP > feedP then markP else feedP
      ceilMulDiv postInv.toNat refNotP.toNat POS_SCALE.toNat < 2 ^ 64 ∧
      floorMulDiv lpEquity.toNat (s.readU64 (d + AmmOff.maxUtilBps)).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      UInt64.ofNat (ceilMulDiv postInv.toNat refNotP.toNat POS_SCALE.toNat) ≤
        UInt64.ofNat (floorMulDiv lpEquity.toNat (s.readU64 (d + AmmOff.maxUtilBps)).toNat BPS_DEN.toNat) / nAllowed)
    (hK : ∀ t1, Fr s t1 16 → ∃ u, K t1 = .ok () u ∧ P u) :
    ∃ u, (do
      let maxUtil ← loadU64 d AmmOff.maxUtilBps
      if maxUtil > 0 then
        let refNotP := if markP > feedP then markP else feedP
        let postNot ← LeanSVM.Math.mulDiv64Ceil postInv refNotP POS_SCALE
        let maxNotTotal ← LeanSVM.Math.mulDiv64 lpEquity maxUtil BPS_DEN
        let maxNotSlot := maxNotTotal / nAllowed
        SolanaM.require (postNot <= maxNotSlot) AErr.utilCapExceeded
      K) s = .ok () u ∧ P u := by
  refine seq_ld rfl ?_
  by_cases hU : s.readU64 (d + AmmOff.maxUtilBps) > 0
  · obtain ⟨hN, hM, hLe⟩ := hUtil hU
    simp only [hU, ↓reduceIte]
    refine seq_mulCeil (by decide) hN (room.mono (by omega)) fun pN t1a f1a hpN => ?_
    refine seq_mul (by decide) hM (f1a.1.room_after room |>.mono (by omega)) fun mN t1 f1b hmN => ?_
    rw [u64_ofNat_eq hpN, u64_ofNat_eq hmN]
    exact seq_req (decide_eq_true hLe) (hK t1 (f1a.trans f1b))
  · simp only [hU, ↓reduceIte]
    exact hK s (Fr.refl s 16)

/-- Continuation lemma for the ENTIRE `isReducing = false` branch of `oracleAmmQuoteBody`. -/
theorem lpGrow_branch_cont_ok (d sPtr fData : Ptr) (isBuying : Bool) (mode : UInt8)
    (curSlot ammInv fillQty maxInv maxSkew markP feedP confPad markLo markHi
      lpEquity lpIm slotImBps slotMinMm mSlot nAllowed decaySlots curVol curFlow : UInt64)
    (s : SvmState) (hd : SpanValid d AmmOff.size) (hs : SpanValid sPtr AmmOff.slotStride)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 128)
    (H : LpGrowBranchHyps d sPtr isBuying mode curSlot ammInv fillQty maxInv maxSkew markP feedP
      confPad markLo markHi lpEquity lpIm slotImBps slotMinMm nAllowed decaySlots curVol curFlow s)
    (hK : ∀ t, Fr s t 128 →
      ∃ u, K (lpGrowExecPxVal isBuying markP feedP confPad
        (lpGrowEdgeVal d sPtr isBuying ammInv fillQty maxInv maxSkew markP feedP
          decaySlots curVol curFlow s)) t = .ok () u ∧ P u) :
    ∃ u, (do
      requireAmmExitOpen d curSlot
      SolanaM.require ((← loadU8 d AmmOff.paused) == 0) AErr.paused
      let postInv ← checkedAdd64 ammInv fillQty
      SolanaM.require (postInv <= maxInv) AErr.invCapExceeded
      let maxUtil ← loadU64 d AmmOff.maxUtilBps
      if maxUtil > 0 then
        let refNotP := if markP > feedP then markP else feedP
        let postNot ← LeanSVM.Math.mulDiv64Ceil postInv refNotP POS_SCALE
        let maxNotTotal ← LeanSVM.Math.mulDiv64 lpEquity maxUtil BPS_DEN
        let maxNotSlot := maxNotTotal / nAllowed
        SolanaM.require (postNot <= maxNotSlot) AErr.utilCapExceeded
      requireAmmImEntryCap lpIm slotImBps slotMinMm fillQty (if markP > feedP then markP else feedP) lpEquity
      let effInvI := if ammInv < maxInv then ammInv else maxInv
      let rawSkew ← LeanSVM.Math.mulDiv64 effInvI maxSkew maxInv
      let skewBps := if rawSkew < maxSkew then rawSkew else maxSkew
      let baseSp ← loadU64 d AmmOff.baseSpreadBps
      let impBps ← loadU64 d AmmOff.impactBps
      let imp ← LeanSVM.Math.mulDiv64 postInv impBps maxInv
      let quadBps := (← loadU16 d AmmOff.quadImpactBps).toUInt64
      let quadImp ←
        if quadBps > 0 then do
          let uRaw ← LeanSVM.Math.mulDiv64 postInv BPS_DEN maxInv
          let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
          let uSq ← LeanSVM.Math.mulDiv64 u u BPS_DEN
          LeanSVM.Math.mulDiv64 uSq quadBps BPS_DEN
        else pure 0
      let crossMax := (← loadU16 d AmmOff.crossBetaBps).toUInt64
      let grp ← loadU8 sPtr AmmSlotOff.corrGroup
      let adjBase ←
        if crossMax > 0 && grp != 0 && lpEquity > 0 then do
          let grpL ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_LONG 0 0
          let grpS ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_SHORT 0 0
          if grpL != grpS then do
            let netMm := if grpL > grpS then grpL - grpS else grpS - grpL
            let refMm := if lpEquity >= 20 then lpEquity / 20 else 1
            let rawC ← LeanSVM.Math.mulDiv64 netMm crossMax refMm
            let cBps := if rawC < crossMax then rawC else crossMax
            let grpIsLong := grpL > grpS
            let isCrossHedge := (isBuying && grpIsLong) || (!isBuying && !grpIsLong)
            if isCrossHedge then pure (if baseSp > cBps then baseSp - cBps else 0)
            else checkedAdd64 baseSp cBps
          else pure baseSp
        else pure baseSp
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
      let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
      let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
      let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
      let edgeBps ← checkedAdd64 edge0 edge1
      let execPrice ←
        if isBuying then do
          let refP ← checkedAdd64 (if markP > feedP then markP else feedP) confPad
          let dlt ← LeanSVM.Math.mulDiv64Ceil refP edgeBps BPS_DEN
          let ask ← checkedAdd64 refP dlt
          if mode != 1 then SolanaM.require (ask <= markHi) AErr.oracleDiverged
          pure ask
        else do
          let lo := if markP < feedP then markP else feedP
          SolanaM.require (lo > confPad) AErr.oracleDiverged
          let refP := lo - confPad
          let dlt ← LeanSVM.Math.mulDiv64Ceil refP edgeBps BPS_DEN
          SolanaM.require (refP > dlt) AErr.oracleDiverged
          let bid := refP - dlt
          if mode != 1 then SolanaM.require (bid >= markLo) AErr.oracleDiverged
          pure bid
      K execPrice) s = .ok () u ∧ P u := by
  have hInvNz : maxInv ≠ 0 := fun e => absurd (e ▸ H.maxInvPos) (by decide)
  refine seq_u ⟨s, requireAmmExitOpen_ok H.exitOpen, rfl⟩ fun _ ht => ?_
  subst ht
  refine seq_ld rfl (seq_req (beq_iff_eq.mpr H.notPaused) (seq_add H.postInvOvf
    (seq_req (decide_eq_true H.postInvLe) ?_)))
  refine util_cont_ok d (ammInv + fillQty) markP feedP lpEquity nAllowed s _ P (room.mono (by omega))
    H.utilOk fun t1 f1 => ?_
  have r1 : StackRoom t1 112 := f1.1.room_after room
  refine seq_u (requireAmmImEntryCap_ok (r1.mono (by omega)) H.imCapOk) fun t2 f2 => ?_
  have f02 : Fr s t2 32 := f1.trans f2
  have r2 : StackRoom t2 96 := f02.1.room_after room
  refine seq_mul hInvNz H.skewFit (r2.mono (by omega)) fun rs t3 f3 hrs => ?_
  have f03 : Fr s t3 40 := f02.trans f3
  have r3 : StackRoom t3 88 := f03.1.room_after room
  refine seq_ld rfl (seq_ld rfl ?_)
  rw [rd64 f03.2 hd (by decide), rd64 f03.2 hd (by decide)]
  refine seq_mul hInvNz H.impFit (r3.mono (by omega)) fun impV t4 f4 himp => ?_
  have f04 : Fr s t4 48 := f03.trans f4
  have r4 : StackRoom t4 80 := f04.1.room_after room
  refine seq_ld rfl ?_
  rw [rd16 f04.2 hd (by decide)]
  refine quad_cont_ok (ammInv + fillQty) maxInv _ t4 _ P H.maxInvPos H.quadFit (r4.mono (by omega)) fun t5 f5 => ?_
  have f05 : Fr s t5 72 := f04.trans f5
  have r5 : StackRoom t5 56 := f05.1.room_after room
  refine seq_ld rfl (seq_ld rfl ?_)
  rw [rd16 f05.2 hd (by decide), rd8 f05.2 hs (by decide)]
  have hCrossF : (decide ((s.readU16 (d + AmmOff.crossBetaBps)).toUInt64 > 0) &&
      (s.readU8 (sPtr + AmmSlotOff.corrGroup) != 0) && decide (lpEquity > 0)) = false := by
    rcases H.noCrossBeta with h | h | h
    all_goals simp [h]
  simp only [hCrossF, Bool.false_eq_true, ↓reduceIte]
  refine seq_pure (seq_ld rfl (seq_ld rfl ?_))
  rw [rd16 f05.2 hd (by decide), rd16 f05.2 hd (by decide)]
  refine vol_cont_ok _ _ _ curVol t5 _ P H.volFit (r5.mono (by omega)) fun t6 f6 => ?_
  have f06 : Fr s t6 80 := f05.trans f6
  refine tox_cont_ok isBuying _ _ curFlow t6 _ P H.toxFit (f06.1.room_after room |>.mono (by omega)) fun t7 f7 => ?_
  have f07 : Fr s t7 88 := f06.trans f7
  refine seq_ld rfl ?_
  rw [rd16 f07.2 hd (by decide)]
  refine bas_cont_ok _ markP feedP t7 _ P H.basFit (f07.1.room_after room |>.mono (by omega)) fun t8 f8 => ?_
  have f08 : Fr s t8 104 := f07.trans f8
  have r8 : StackRoom t8 24 := f08.1.room_after room
  refine seq_ld rfl ?_
  rw [rd16 f08.2 hs (by decide)]
  rw [u64_ofNat_eq hrs, u64_ofNat_eq himp]
  obtain ⟨he1, he2, he3, he4, he5, he6, he7⟩ := H.edgeOvf
  refine seq_add he1 (seq_add he2 (seq_add he3 (seq_add he4 (seq_add he5 (seq_add he6 (seq_add he7 ?_))))))
  have hPx := H.priceOk
  cases isBuying
  · dsimp only [Bool.false_eq_true, ↓reduceIte] at hPx ⊢
    obtain ⟨hLoGt, hDltFit, hRefGt, hGeLo, _, _⟩ := hPx
    refine seq_req (decide_eq_true hLoGt)
      (seq_mulCeil (by decide) hDltFit (r8.mono (by omega)) fun dlt t9 f9 hdlt => ?_)
    rw [u64_ofNat_eq hdlt]
    refine seq_req (decide_eq_true hRefGt) ?_
    by_cases hm : mode = 1
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact seq_pure (hK t9 ((f08.trans f9).mono (by omega)))
    · simp only [bne_iff_ne.mpr hm, ↓reduceIte]
      exact seq_req (decide_eq_true (hGeLo hm)) (seq_pure (hK t9 ((f08.trans f9).mono (by omega))))
  · dsimp only [↓reduceIte] at hPx ⊢
    obtain ⟨hRefOvf, hDltFit, hAskOvf, hLeHi, _, _⟩ := hPx
    refine seq_add hRefOvf (seq_mulCeil (by decide) hDltFit (r8.mono (by omega)) fun dlt t9 f9 hdlt => ?_)
    rw [u64_ofNat_eq hdlt]
    refine seq_add (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mod_le _ _) _) hAskOvf) ?_
    by_cases hm : mode = 1
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact seq_pure (hK t9 ((f08.trans f9).mono (by omega)))
    · simp only [bne_iff_ne.mpr hm, ↓reduceIte]
      exact seq_req (decide_eq_true (hLeHi hm)) (seq_pure (hK t9 ((f08.trans f9).mono (by omega))))

end Percolator.Verify.AbstractOp23LpGrowAmmStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowAmmStep."
