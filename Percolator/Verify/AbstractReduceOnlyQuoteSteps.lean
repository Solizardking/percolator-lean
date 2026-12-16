import Percolator.Verify.AbstractReduceOnlyWriteback

/-! Pure reducing price/quantity defs and continuation lemma (`reducing_price_and_fill_cont_ok`). -/

namespace Percolator.Verify.AbstractReduceOnlyQuoteSteps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ExecAuto Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq

def execQty (reqQty maxFillQty oppInv : Nat) : Nat := min (min reqQty maxFillQty) oppInv
def reducingDelta (refP skewBps redSp : UInt64) : Nat :=
  if skewBps ≥ redSp then floorMulDiv refP.toNat (skewBps - redSp).toNat BPS_DEN.toNat
  else ceilMulDiv refP.toNat (redSp - skewBps).toNat BPS_DEN.toNat
def reducingAdds (buying : Bool) (skewBps redSp : UInt64) : Bool := if skewBps ≥ redSp then !buying else buying
def reducingRawValue (buying : Bool) (refP skewBps redSp : UInt64) : UInt64 :=
  let dlt := UInt64.ofNat (reducingDelta refP skewBps redSp)
  if reducingAdds buying skewBps redSp then refP + dlt else if refP > dlt then refP - dlt else 1
def reducingBandValue (mode : UInt8) (buying : Bool) (rawExec markLo markHi : UInt64) : UInt64 :=
  if mode == 1 then rawExec else if buying then if rawExec < markLo then markLo else rawExec
  else if rawExec > markHi then markHi else rawExec
def redRef (buying : Bool) (markP feedP pad : UInt64) : UInt64 :=
  if buying then (if markP > feedP then markP else feedP) + pad
  else
    let lo := if markP < feedP then markP else feedP
    if lo > pad then lo - pad else 1
def redSkew (isRamping : UInt8) (rs maxSkew : UInt64) : UInt64 :=
  if (isRamping &&& 2 != 0) = true then 0 else if rs < maxSkew then rs else maxSkew
def PriceOk (buying : Bool) (mode : UInt8) (refP skewBps redSp markLo markHi : UInt64) : Prop :=
  reducingDelta refP skewBps redSp < 2 ^ 64 ∧
  (reducingAdds buying skewBps redSp = true → refP.toNat + reducingDelta refP skewBps redSp < 2 ^ 64) ∧
  (mode ≠ 1 → if buying then reducingRawValue buying refP skewBps redSp ≤ markHi
    else reducingRawValue buying refP skewBps redSp ≥ markLo) ∧
  0 < (reducingBandValue mode buying (reducingRawValue buying refP skewBps redSp) markLo markHi).toNat ∧
  (reducingBandValue mode buying (reducingRawValue buying refP skewBps redSp) markLo markHi).toNat ≤ MAX_PRICE.toNat
def isBuyingB (mode takerIsLong : UInt8) : Bool := mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0
theorem amm_reducing_facts (s : SvmState) (p : Ptr) (k : UInt64) (mode tl : UInt8) (hk : k < MAX_LEGS)
    (h : AmmReducing s p k mode tl) :
    (isBuyingB mode tl && s.readU8 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.side) == SIDE_LONG &&
      decide (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) > 0) ||
      !isBuyingB mode tl && s.readU8 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.side) == SIDE_SHORT &&
      decide (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) > 0)) = true ∧
    0 < (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)).toNat := by
  simp only [AmmReducing, hk, ↓reduceIte] at h
  refine ⟨h, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals exact UInt64.lt_iff_toNat_lt.mp h
theorem fill_of_reducing (b : Bool) (hb : b = true) (q cap inv : UInt64) (hq : 0 < q.toNat) (hc : 0 < cap.toNat)
    (hi : 0 < inv.toNat) :
    0 < (if (b && decide ((if q < cap then q else cap) > inv)) = true then inv else if q < cap then q else cap).toNat ∧
    (if (b && decide ((if q < cap then q else cap) > inv)) = true then inv else if q < cap then q else cap).toNat =
      execQty q.toNat cap.toNat inv.toNat := by
  subst hb
  simp only [Bool.true_and, decide_eq_true_eq]
  split
  all_goals split
  all_goals simp only [UInt64.lt_iff_toNat_lt] at *
  all_goals unfold execQty
  all_goals omega
def VolBound (s : SvmState) (d sPtr fData : Ptr) (k feedP : UInt64) : Prop :=
  let prevP := s.readU64 (sPtr + AmmSlotOff.lastFeedPrice)
  let prevSlot := s.readU64 (sPtr + AmmSlotOff.lastQuoteSlot)
  prevP > 0 ∧ (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide))
    (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side))
    (s.readU64 (sPtr + AmmSlotOff.lastAmmInv))
    (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)) > 0 ∨ prevSlot ≠ 0 ∧
    (if s.slot > prevSlot then s.slot - prevSlot else 0) < (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64) →
  floorMulDiv (if feedP > prevP then feedP - prevP else prevP - feedP).toNat
    (BPS_DEN * VOL_SUB_SCALE).toNat prevP.toNat < 2 ^ 64
private theorem jp_band (mode : UInt8) (buying : Bool) (rawExec markLo markHi : UInt64)
    (K : UInt64 → SolanaM Unit) (s : SvmState) (P : SvmState → Prop)
    (g : mode ≠ 1 → if buying then rawExec ≤ markHi else rawExec ≥ markLo)
    (hK : ∃ u, K (reducingBandValue mode buying rawExec markLo markHi) s = .ok () u ∧ P u) :
    ∃ u, (if (mode == 1) = true then pure rawExec >>= K
      else if buying then SolanaM.require (decide (rawExec ≤ markHi)) AErr.oracleDiverged >>= fun _ =>
        pure (if rawExec < markLo then markLo else rawExec) >>= K
      else SolanaM.require (decide (rawExec ≥ markLo)) AErr.oracleDiverged >>= fun _ =>
        pure (if rawExec > markHi then markHi else rawExec) >>= K) s = .ok () u ∧ P u := by
  by_cases hm : (mode == 1) = true
  · simpa only [hm, ↓reduceIte, reducingBandValue] using seq_pure hK
  · have hg := g fun e => hm (by simp only [e, beq_self_eq_true])
    simp only [hm, ↓reduceIte, reducingBandValue, Bool.false_eq_true] at hK ⊢
    cases buying
    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at *
    all_goals exact (seq (Q := fun _ t => t = s) ⟨(), s, require_succeeds _ _ _ (decide_eq_true hg), rfl⟩
      fun _ _ h => h ▸ seq_pure hK)
theorem reducing_price_and_fill_cont_ok (buying : Bool) (mode isRamping : UInt8) (d : Ptr)
    (markP feedP pad markLo markHi fillQty ammInv maxInv maxSkew : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (hd : SpanValid d AmmOff.size) (room : StackRoom s 16)
    (hmode : (mode == 1 || mode == 4) = true) (hramp : (mode == 1 || isRamping &&& 2 == 0) = true)
    (hfill : 0 < fillQty.toNat) (hinv : 0 < maxInv.toNat)
    (hadd : buying = true → (if markP > feedP then markP else feedP).toNat + pad.toNat < 2 ^ 64)
    (hpx : ∀ rs : UInt64, rs.toNat = floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat
      maxSkew.toNat maxInv.toNat → PriceOk buying mode (redRef buying markP feedP pad)
      (redSkew isRamping rs maxSkew) (s.readU64 (d + AmmOff.reduceSpreadBps)) markLo markHi)
    (hK : ∀ rs px t, Fr s t 16 → rs.toNat = floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat
      maxSkew.toNat maxInv.toNat → px = reducingBandValue mode buying (reducingRawValue buying
      (redRef buying markP feedP pad) (redSkew isRamping rs maxSkew)
      (s.readU64 (d + AmmOff.reduceSpreadBps))) markLo markHi → ∃ u, K px t = .ok () u ∧ P u) :
    ∃ u, (do
      SolanaM.require (mode == 1 || mode == 4) PErr.invalidParams
      SolanaM.require (mode == 1 || isRamping &&& 2 == 0) AErr.paused
      SolanaM.require (decide (fillQty > 0)) PErr.invalidParams
      let rawSkew ← LeanSVM.Math.mulDiv64 (if ammInv < maxInv then ammInv else maxInv) maxSkew maxInv
      have skewBps : UInt64 :=
        if (isRamping &&& 2 != 0) = true then 0 else if rawSkew < maxSkew then rawSkew else maxSkew
      let redSp ← loadU64 d AmmOff.reduceSpreadBps
      if buying = true then do
        let refP ← checkedAdd64 (if markP > feedP then markP else feedP) pad
        have jp : UInt64 → SolanaM Unit := fun rawExec =>
          if (mode == 1) = true then pure rawExec >>= K
          else SolanaM.require (decide (rawExec ≤ markHi)) AErr.oracleDiverged >>= fun _ =>
            pure (if rawExec < markLo then markLo else rawExec) >>= K
        if skewBps ≥ redSp then
          LeanSVM.Math.mulDiv64 refP (skewBps - redSp) BPS_DEN >>= fun dlt => jp (if refP > dlt then refP - dlt else 1)
        else
          LeanSVM.Math.mulDiv64Ceil refP (redSp - skewBps) BPS_DEN >>= fun dlt => checkedAdd64 refP dlt >>= jp
      else
        have refP := if (if markP < feedP then markP else feedP) > pad
          then (if markP < feedP then markP else feedP) - pad else 1
        have jp : UInt64 → SolanaM Unit := fun rawExec =>
          if (mode == 1) = true then pure rawExec >>= K
          else SolanaM.require (decide (rawExec ≥ markLo)) AErr.oracleDiverged >>= fun _ =>
            pure (if rawExec > markHi then markHi else rawExec) >>= K
        if skewBps ≥ redSp then
          LeanSVM.Math.mulDiv64 refP (skewBps - redSp) BPS_DEN >>= fun dlt => checkedAdd64 refP dlt >>= jp
        else LeanSVM.Math.mulDiv64Ceil refP (redSp - skewBps) BPS_DEN >>=
          fun dlt => jp (if refP > dlt then refP - dlt else 1)) s = .ok () u ∧ P u := by
  have b1 : floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (by
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _)) maxSkew.toNat_lt
  refine seq_req hmode (seq_req hramp (seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hfill))
    (seq_mul (fun e => absurd (e ▸ hinv) (by decide)) b1 (room.mono (by omega)) fun rs w fr hrs => ?_)))
  have hpx := hpx rs hrs
  have hK := fun px t fr => hK rs px t fr hrs
  refine seq_ld rfl ?_
  rw [fr.2.readU64_outside hd (off := AmmOff.reduceSpreadBps) (by decide) (fun _ _ h => h),
    show (if (isRamping &&& 2 != 0) = true then 0 else if rs < maxSkew then rs else maxSkew) =
      redSkew isRamping rs maxSkew from rfl]
  generalize redSkew isRamping rs maxSkew = skew at hpx hK ⊢
  generalize s.readU64 (d + AmmOff.reduceSpreadBps) = redSp at hpx hK ⊢
  have r1 : StackRoom w 8 := fr.1.room_after (room.mono (by omega))
  let jp (b : Bool) (rawExec : UInt64) : SolanaM Unit := if (mode == 1) = true then pure rawExec >>= K
    else if b then SolanaM.require (decide (rawExec ≤ markHi)) AErr.oracleDiverged >>=
      fun _ => pure (if rawExec < markLo then markLo else rawExec) >>= K
    else SolanaM.require (decide (rawExec ≥ markLo)) AErr.oracleDiverged >>=
      fun _ => pure (if rawExec > markHi then markHi else rawExec) >>= K
  have stepRef (b : Bool) (refP : UInt64) (hb : PriceOk b mode refP skew redSp markLo markHi)
      (hKb : ∀ px t, Fr s t 16 → px = reducingBandValue mode b (reducingRawValue b refP skew redSp) markLo markHi →
        ∃ u, K px t = .ok () u ∧ P u) :
      ∃ u, (if skew ≥ redSp then do
          let dlt ← LeanSVM.Math.mulDiv64 refP (skew - redSp) BPS_DEN
          let rawExec ← if b then pure (if refP > dlt then refP - dlt else 1) else checkedAdd64 refP dlt
          jp b rawExec
        else do
          let dlt ← LeanSVM.Math.mulDiv64Ceil refP (redSp - skew) BPS_DEN
          let rawExec ← if b then checkedAdd64 refP dlt else pure (if refP > dlt then refP - dlt else 1)
          jp b rawExec) w = .ok () u ∧ P u := by
    have fin (w2 : SvmState) (raw : UInt64) (fr' : Fr s w2 16) (h : raw = reducingRawValue b refP skew redSp) :=
      jp_band mode b raw markLo markHi K w2 P (fun hm => h ▸ hb.2.2.1 hm) (h ▸ hKb _ w2 fr' rfl)
    have stepAdd (dl : UInt64) (w2 : SvmState) (fr2 : Fr w w2 8) (hdl : dl.toNat = reducingDelta refP skew redSp) :
        ∃ u, ((if reducingAdds b skew redSp then checkedAdd64 refP dl
          else pure (if refP > dl then refP - dl else 1)) >>= jp b) w2 = .ok () u ∧ P u := by
      have fr' : Fr s w2 16 := ⟨fr.1.trans fr2.1, MemStackOr.trans_same fr.2 fr2.2⟩
      have hw : dl = UInt64.ofNat dl.toNat := UInt64.ofNat_toNat.symm
      by_cases ha : reducingAdds b skew redSp = true
      · have hbAdd := hb.2.1 ha
        simp only [ha, ↓reduceIte]
        exact seq_add (by omega) (fin w2 _ fr' (by
          rw [hw, hdl]
          simp only [reducingRawValue, ha, ↓reduceIte]))
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact seq_pure (fin w2 _ fr' (by
          rw [hw, hdl]
          simp only [reducingRawValue, ha, Bool.false_eq_true, ↓reduceIte]))
    by_cases hg : skew ≥ redSp
    · simp only [hg, ↓reduceIte]
      refine seq_mul (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hb.1) r1 fun dl w2 fr2 hdl => ?_
      have h' := stepAdd dl w2 fr2 (by simpa only [reducingDelta, hg, ↓reduceIte] using hdl)
      cases b
      · simpa only [reducingAdds, hg, ↓reduceIte, Bool.not_false, Bool.false_eq_true, pure_bind] using h'
      · simpa only [reducingAdds, hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, pure_bind] using h'
    · simp only [hg, ↓reduceIte]
      refine seq_mulCeil (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hb.1) r1
        fun dl w2 fr2 hdl => ?_
      have h' := stepAdd dl w2 fr2 (by simpa only [reducingDelta, hg, ↓reduceIte] using hdl)
      cases b
      · simpa only [reducingAdds, hg, ↓reduceIte, Bool.false_eq_true, pure_bind] using h'
      · simpa only [reducingAdds, hg, ↓reduceIte, pure_bind] using h'
  cases buying
  · simpa only [jp, Bool.false_eq_true, ↓reduceIte, redRef, pure_bind] using
      stepRef false (redRef false markP feedP pad) hpx hK
  · exact (ite_eq_left rfl) ▸ seq_add (hadd rfl)
      (by simpa only [jp, ↓reduceIte, redRef, pure_bind] using stepRef true (redRef true markP feedP pad) hpx hK)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyQuoteSteps."

end Percolator.Verify.AbstractReduceOnlyQuoteSteps
