import Percolator.Verify.AbstractReduceOnlySeq

/-! Confidence padding, EWMA volatility/flow, and reward-counter continuation lemmas. -/

namespace Percolator.Verify.AbstractReduceOnlyEwma

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ExecAuto Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq

def confPadNat (feedC confMult : UInt64) : Nat :=
  if feedC > 0 ∧ confMult > 0 then ceilMulDiv feedC.toNat confMult.toNat BPS_DEN.toNat else 0
theorem confPad_cont_ok (feedC confMult : UInt64) (s : SvmState) (K : UInt64 → SolanaM Unit)
    (P : SvmState → Prop) (bound : confPadNat feedC confMult < 2 ^ 64) (room : StackRoom s 8)
    (hK : ∀ pad t, Fr s t 8 → pad.toNat = confPadNat feedC confMult → ∃ u, K pad t = .ok () u ∧ P u) :
    ∃ u, (if (decide (feedC > 0) && decide (confMult > 0)) = true then
        LeanSVM.Math.mulDiv64Ceil feedC confMult BPS_DEN >>= K else pure 0 >>= K) s = .ok () u ∧ P u := by
  by_cases c : feedC > 0 ∧ confMult > 0
  · have cb : (decide (feedC > 0) && decide (confMult > 0)) = true := by simpa [Bool.and_eq_true] using c
    exact (ite_eq_left cb) ▸ seq_mulCeil (by decide) (by simpa [confPadNat, c] using bound) room
      fun r t' fr hr => hK r t' fr (by simpa [confPadNat, c] using hr)
  · simp only [show ¬ ((decide (feedC > 0) && decide (confMult > 0)) = true) by simpa [Bool.and_eq_true] using c]
    exact hK 0 s (Fr.refl s 8) (by simp [confPadNat, c])
private theorem vol_clamp (x : UInt64) :
    (if x < BPS_DEN * VOL_SUB_SCALE then x else BPS_DEN * VOL_SUB_SCALE).toNat ≤ 10 ^ 9 := by
  split
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp ‹_›) (by decide))
  · exact Nat.le_of_eq (by decide)
theorem ewma_vol_cont_ok (decaySlots dt prevVol prevP feedP authMag prevSlot : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 16) (hv : prevVol.toNat < 2 ^ 32)
    (bound : prevP > 0 ∧ (authMag > 0 ∨ prevSlot ≠ 0 ∧ dt < decaySlots) →
      floorMulDiv (if feedP > prevP then feedP - prevP else prevP - feedP).toNat
        (BPS_DEN * VOL_SUB_SCALE).toNat prevP.toNat < 2 ^ 64)
    (hK : ∀ v t, Fr s t 16 → v.toNat ≤ 10 ^ 9 → ∃ u, K v t = .ok () u ∧ P u) :
    ∃ u, (do
      let curVol ← if decaySlots > 0 then do
          let decVol ← if dt >= decaySlots then pure 0
            else LeanSVM.Math.mulDiv64Ceil prevVol (decaySlots - dt) decaySlots
          let instVol ← if prevP > 0 && (authMag > 0 || (prevSlot != 0 && dt < decaySlots)) then do
              let rawV ← LeanSVM.Math.mulDiv64 (if feedP > prevP then feedP - prevP else prevP - feedP)
                (BPS_DEN * VOL_SUB_SCALE) prevP
              pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
            else pure 0
          pure (if decVol + instVol < BPS_DEN * VOL_SUB_SCALE then decVol + instVol else BPS_DEN * VOL_SUB_SCALE)
        else pure 0
      K curVol) s = .ok () u ∧ P u := by
  by_cases hd : decaySlots > 0
  · simp only [hd, ↓reduceIte, pure_bind, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    have inst : ∀ (decV : UInt64) t, Fr s t 8 → StackRoom t 8 → ∃ u, (do
        let instVol ← if prevP > 0 ∧ (authMag > 0 ∨ ¬prevSlot = 0 ∧ dt < decaySlots) then do
            let rawV ← LeanSVM.Math.mulDiv64 (if feedP > prevP then feedP - prevP else prevP - feedP)
              (BPS_DEN * VOL_SUB_SCALE) prevP
            pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
          else pure 0
        K (if decV + instVol < BPS_DEN * VOL_SUB_SCALE then decV + instVol else BPS_DEN * VOL_SUB_SCALE)) t =
        .ok () u ∧ P u := fun decV t hf rt => by
      by_cases c : prevP > 0 ∧ (authMag > 0 ∨ ¬prevSlot = 0 ∧ dt < decaySlots)
      · simp only [c, and_self, ↓reduceIte, pure_bind]
        exact seq_mul (gt_ne c.1) (bound c) rt fun _ t' hf' _ =>
          hK _ t' ((hf.trans hf').mono (by omega : 8 + 8 ≤ 16)) (vol_clamp _)
      · simp only [c, ↓reduceIte, pure_bind]
        exact hK _ t (hf.mono (by omega)) (vol_clamp _)
    by_cases h1 : dt ≥ decaySlots
    · exact (ite_eq_left h1) ▸ inst 0 s (Fr.refl s 8) (room.mono (by omega))
    · exact (ite_eq_right h1) ▸ seq_mulCeil (gt_ne hd) (Nat.lt_of_le_of_lt (ceilMulDiv_le_left _ _ _ (sub_le_nat
        (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge h1))))) (by omega)) (room.mono (by omega))
        fun _ t hf _ => inst _ t hf (hf.1.room_after room)
  · simpa only [hd, ↓reduceIte, pure_bind] using hK 0 s (Fr.refl s 16) (by decide)
theorem ewma_flow_cont_ok (decaySlots dt prevFlow maxInv authMag : UInt64) (authIsBuy : Bool)
    (s : SvmState) (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 16)
    (hv : prevFlow.toNat < 2 ^ 32) (hm : decaySlots > 0 → authMag > 0 → maxInv > 0)
    (hK : ∀ v t, Fr s t 16 → ∃ u, K v t = .ok () u ∧ P u) :
    ∃ u, (do
      let curFlow ← if decaySlots > 0 then do
          let decFlow ← if dt >= decaySlots then pure FLOW_ZERO
            else if prevFlow >= FLOW_ZERO then do
              let decMag ← LeanSVM.Math.mulDiv64Ceil (prevFlow - FLOW_ZERO) (decaySlots - dt) decaySlots
              pure (FLOW_ZERO + decMag)
            else do
              let decMag ← LeanSVM.Math.mulDiv64Ceil (FLOW_ZERO - prevFlow) (decaySlots - dt) decaySlots
              pure (FLOW_ZERO - decMag)
          if authMag > 0 then do
            let flowStep ← LeanSVM.Math.mulDiv64 (if authMag < maxInv then authMag else maxInv) FLOW_ZERO maxInv
            if authIsBuy then
              pure (if flowStep <= FLOW_MAX && decFlow <= FLOW_MAX - flowStep then decFlow + flowStep else FLOW_MAX)
            else pure (if decFlow >= flowStep then decFlow - flowStep else 0)
          else pure decFlow
        else pure FLOW_ZERO
      K curFlow) s = .ok () u ∧ P u := by
  by_cases hd : decaySlots > 0
  · simp only [hd, ↓reduceIte, pure_bind]
    have auth : ∀ (dF : UInt64) t, Fr s t 8 → StackRoom t 8 → ∃ u, (if authMag > 0 then do
          let flowStep ← LeanSVM.Math.mulDiv64 (if authMag < maxInv then authMag else maxInv) FLOW_ZERO maxInv
          if authIsBuy = true then
            K (if flowStep <= FLOW_MAX && dF <= FLOW_MAX - flowStep then dF + flowStep else FLOW_MAX)
          else K (if dF >= flowStep then dF - flowStep else 0)
        else K dF) t = .ok () u ∧ P u := fun dF t hf rt => by
      by_cases a : authMag > 0
      · refine (ite_eq_left a) ▸ seq_mul (gt_ne (hm hd a)) (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (by
          split
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
          · exact Nat.le_refl _)) (by decide)) rt fun _ t' hf' _ => by
          cases authIsBuy
          all_goals exact hK _ t' ((hf.trans hf').mono (by omega : 8 + 8 ≤ 16))
      · exact (ite_eq_right a) ▸ hK dF t (hf.mono (by omega))
    by_cases h1 : dt ≥ decaySlots
    · exact (ite_eq_left h1) ▸ auth FLOW_ZERO s (Fr.refl s 8) (room.mono (by omega))
    · have hs := sub_le_nat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge h1)))
      simp only [h1, ↓reduceIte]
      by_cases h2 : prevFlow ≥ FLOW_ZERO
      · exact (ite_eq_left h2) ▸ seq_mulCeil (gt_ne hd) (Nat.lt_of_le_of_lt (ceilMulDiv_le_left _ _ _ hs)
          (Nat.lt_of_le_of_lt (sub_le_nat h2) (by omega))) (room.mono (by omega))
          fun _ t hf _ => auth _ t hf (hf.1.room_after room)
      · exact (ite_eq_right h2) ▸ seq_mulCeil (gt_ne hd) (Nat.lt_of_le_of_lt (ceilMulDiv_le_left _ _ _ hs)
          (Nat.lt_of_le_of_lt (sub_le_nat (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp
            (Nat.lt_of_not_ge h2))))) (by decide))) (room.mono (by omega))
          fun _ t hf _ => auth _ t hf (hf.1.room_after room)
  · simpa only [hd, ↓reduceIte, pure_bind] using hK _ s (Fr.refl s 16)
theorem updateAmmRewardCounters_exists (d : Ptr) (authMag feedP equity slot : UInt64)
    (s : SvmState) (hv : SpanValid d AmmOff.size) (room : StackRoom s 8)
    (bound : authMag.toNat * feedP.toNat / POS_SCALE.toNat < 2 ^ 64) :
    ∃ t, updateAmmRewardCounters d authMag feedP equity slot s = .ok () t ∧
      MemStackOr s t (inSpan d AmmOff.size) ∧ StackStep s t 8 := by
  have w64 (off v : UInt64) (h : off.toNat + 8 ≤ AmmOff.size.toNat) := storeU64_writesWithin (v := v) hv h
  have step2 (t1 : SvmState) (m1 : MemStackOr s t1 (inSpan d AmmOff.size)) (sp1 : t1.stackSp = s.stackSp) :
      ∃ t2, (if authMag > 0 then do
        let __do_lift ← loadU64 d AmmOff.exitRequestSlot
        if (__do_lift == 0) = true then do
          let oldFills ← loadU64 d AmmOff.totalFillCount
          let oldVol ← loadU64 d AmmOff.totalVolumeQty
          let oldNot ← loadU64 d AmmOff.totalVolumeNotional
          let oldSlots ← loadU64 d AmmOff.cumActiveSlots
          let lastRew ← loadU64 d AmmOff.lastRewardSlot
          let notional ← LeanSVM.Math.mulDiv64 authMag feedP POS_SCALE
          have dtRew : UInt64 := if slot > lastRew then slot - lastRew else 0
          storeU64 d AmmOff.totalFillCount (ammSatAdd64 oldFills 1)
          storeU64 d AmmOff.totalVolumeQty (ammSatAdd64 oldVol authMag)
          storeU64 d AmmOff.totalVolumeNotional (ammSatAdd64 oldNot notional)
          storeU64 d AmmOff.cumActiveSlots (ammSatAdd64 oldSlots dtRew)
          storeU64 d AmmOff.lastRewardSlot slot
        else pure () else pure ()) t1 = .ok () t2 ∧ MemStackOr s t2 (inSpan d AmmOff.size) ∧ StackStep s t2 8 := by
    by_cases ha : authMag > 0
    · simp only [ha, ↓reduceIte]
      refine seq_ld rfl ?_
      by_cases hex : (t1.readU64 (d + AmmOff.exitRequestSlot) == 0) = true
      · simp only [hex, ↓reduceIte]
        refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_mul (by decide) bound
          (by simpa only [StackRoom, sp1] using room) fun notional t2 fr _ => ?_)))))
        have ⟨u, hRun, mU⟩ : ∃ u, (do
              storeU64 d AmmOff.totalFillCount (ammSatAdd64 (t1.readU64 (d + AmmOff.totalFillCount)) 1)
              storeU64 d AmmOff.totalVolumeQty (ammSatAdd64 (t1.readU64 (d + AmmOff.totalVolumeQty)) authMag)
              storeU64 d AmmOff.totalVolumeNotional (ammSatAdd64 (t1.readU64 (d + AmmOff.totalVolumeNotional)) notional)
              storeU64 d AmmOff.cumActiveSlots (ammSatAdd64 (t1.readU64 (d + AmmOff.cumActiveSlots))
                (if slot > t1.readU64 (d + AmmOff.lastRewardSlot) then
                  slot - t1.readU64 (d + AmmOff.lastRewardSlot) else 0))
              storeU64 d AmmOff.lastRewardSlot slot : SolanaM Unit) t2 = .ok () u ∧
              MemStackOr s u (inSpan d AmmOff.size) :=
          seq_wr (storeU64_self_ok ..) (w64 AmmOff.totalFillCount _ (by decide)) (m1.trans_same
            (fr.2.weaken fun _ h => h.elim)) fun ma => seq_wr (storeU64_self_ok ..)
            (w64 AmmOff.totalVolumeQty _ (by decide)) ma fun mb => seq_wr (storeU64_self_ok ..)
            (w64 AmmOff.totalVolumeNotional _ (by decide)) mb fun mc => seq_wr (storeU64_self_ok ..)
            (w64 AmmOff.cumActiveSlots _ (by decide)) mc fun md => ⟨_, storeU64_self_ok ..,
            md.trans_same (MemStackOr.of_acc_writesWithin (w64 AmmOff.lastRewardSlot slot (by decide))
            (storeU64_self_ok ..))⟩
        have spU : u.stackSp = t2.stackSp := by
          simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64] at hRun
          cases hRun
          simp [writeU64_stackSp]
        exact ⟨u, hRun, mU, ⟨spU ▸ sp1 ▸ fr.1.1, spU ▸ sp1 ▸ fr.1.2⟩⟩
      · exact ⟨t1, by simp [hex], m1, ⟨sp1 ▸ Nat.sub_le _ _, sp1 ▸ Nat.le_refl _⟩⟩
    · exact ⟨t1, by simp [ha], m1, ⟨sp1 ▸ Nat.sub_le _ _, sp1 ▸ Nat.le_refl _⟩⟩
  unfold updateAmmRewardCounters
  by_cases he : equity > 0
  · refine (ite_eq_left he) ▸ seq_ld rfl ?_
    by_cases hm : (s.readU64 (d + AmmOff.minEquity) == 0 || decide (equity < s.readU64 (d + AmmOff.minEquity))) = true
    · exact (ite_eq_left hm) ▸ seq_wr (storeU64_self_ok ..) (w64 AmmOff.minEquity equity (by decide))
        (MemStackOr.refl s (inSpan d AmmOff.size)) fun m1 => step2 _ m1 (writeU64_stackSp ..)
    · exact (ite_eq_right hm) ▸ step2 s (MemStackOr.refl s _) rfl
  · exact (ite_eq_right he) ▸ step2 s (MemStackOr.refl s _) rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyEwma."

end Percolator.Verify.AbstractReduceOnlyEwma
