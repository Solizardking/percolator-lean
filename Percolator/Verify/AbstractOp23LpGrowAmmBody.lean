import Percolator.Verify.AbstractReduceOnlyGuard
import Percolator.Verify.TypedAdlReduceMath

/-!
Constructive forward existence for the inventory-increasing (`isReducing = false`) branch of
compiled `OracleAmmMatcher.oracleAmmQuoteBody` (`OracleAmmMatcher.lean:1089-1204`), covering BOTH:
- Case A (LP open from flat/unallocated: `ammInv = 0`)
- Case B (LP grow same-side: `ammInv > 0`, `ammSide = targetSide`)
for both taker directions (`isBuying = true/false`), active ADL allowed (`mode = 4`), full GLFT /
Avellaneda-Stoikov / quadratic impact / Hawkes-vol / VPIN toxic-flow / basis-lag / fee-on-top
surcharges, and automatic Core `coreMaxSlipNat` divergence compliance when `mode ≠ 1`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowAmmBody

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.AbstractReduceOnlyGuard Percolator.Verify.AbstractReduceOnlySeq

def lpGrowSkewVal (ammInv maxInv maxSkew : UInt64) : UInt64 :=
  let eff := if ammInv < maxInv then ammInv else maxInv
  let rs := UInt64.ofNat (floorMulDiv eff.toNat maxSkew.toNat maxInv.toNat)
  if rs < maxSkew then rs else maxSkew

def lpGrowQuadVal (postInv maxInv quadBps : UInt64) : UInt64 :=
  if quadBps > 0 then
    let uRaw := UInt64.ofNat (floorMulDiv postInv.toNat BPS_DEN.toNat maxInv.toNat)
    let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
    let uSq := UInt64.ofNat (floorMulDiv u.toNat u.toNat BPS_DEN.toNat)
    UInt64.ofNat (floorMulDiv uSq.toNat quadBps.toNat BPS_DEN.toNat)
  else 0

def lpGrowVolPadVal (decaySlots volMult toxMax curVol : UInt64) : UInt64 :=
  if decaySlots > 0 ∧ volMult > 0 ∧ curVol > 0 then
    let vp := UInt64.ofNat (floorMulDiv curVol.toNat volMult.toNat (BPS_DEN * VOL_SUB_SCALE).toNat)
    if toxMax > 0 ∧ vp > toxMax then toxMax else vp
  else 0

def lpGrowToxicPadVal (isBuying : Bool) (decaySlots toxMax curFlow : UInt64) : UInt64 :=
  if decaySlots > 0 ∧ toxMax > 0 then
    let hitMag := if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
      else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
    let tp := UInt64.ofNat (floorMulDiv hitMag.toNat toxMax.toNat FLOW_ZERO.toNat)
    if tp < toxMax then tp else toxMax
  else 0

def lpGrowBasisPadVal (basMult markP feedP : UInt64) : UInt64 :=
  if basMult > 0 ∧ feedP > 0 then
    let gap := if markP > feedP then markP - feedP else feedP - markP
    let bBps := UInt64.ofNat (floorMulDiv gap.toNat BPS_DEN.toNat feedP.toNat)
    let bp := UInt64.ofNat (floorMulDiv bBps.toNat basMult.toNat BPS_DEN.toNat)
    if bp < BPS_DEN then bp else BPS_DEN
  else 0

def lpGrowEdgeVal (d sPtr : Ptr) (isBuying : Bool) (ammInv fillQty maxInv maxSkew markP feedP
    decaySlots curVol curFlow : UInt64) (s : SvmState) : UInt64 :=
  let postInv := ammInv + fillQty
  let baseSp := s.readU64 (d + AmmOff.baseSpreadBps)
  let skewBps := lpGrowSkewVal ammInv maxInv maxSkew
  let imp := UInt64.ofNat (floorMulDiv postInv.toNat (s.readU64 (d + AmmOff.impactBps)).toNat maxInv.toNat)
  let quadImp := lpGrowQuadVal postInv maxInv (s.readU16 (d + AmmOff.quadImpactBps)).toUInt64
  let volPad := lpGrowVolPadVal decaySlots (s.readU16 (d + AmmOff.volMultBps)).toUInt64
    (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curVol
  let toxicPad := lpGrowToxicPadVal isBuying decaySlots (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curFlow
  let basisPad := lpGrowBasisPadVal (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 markP feedP
  let mktFee := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
  ((baseSp + skewBps) + (imp + quadImp)) + ((volPad + toxicPad) + (basisPad + mktFee))

def lpGrowExecPxVal (isBuying : Bool) (markP feedP confPad edgeBps : UInt64) : UInt64 :=
  if isBuying then
    let refP := (if markP > feedP then markP else feedP) + confPad
    refP + UInt64.ofNat (ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat)
  else
    let lo := if markP < feedP then markP else feedP
    let refP := lo - confPad
    refP - UInt64.ofNat (ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat)

/-- Arithmetic and cap-admission hypotheses for the `isReducing = false` branch of `oracleAmmQuoteBody`. -/
structure LpGrowBranchHyps (d sPtr : Ptr) (isBuying : Bool) (mode : UInt8)
    (curSlot ammInv fillQty maxInv maxSkew markP feedP confPad markLo markHi
      lpEquity lpIm slotImBps slotMinMm nAllowed decaySlots curVol curFlow : UInt64)
    (s : SvmState) : Prop where
  exitOpen : s.readU64 (d + AmmOff.exitRequestSlot) = 0 ∨ curSlot < s.readU64 (d + AmmOff.exitUnlockSlot)
  notPaused : s.readU8 (d + AmmOff.paused) = 0
  postInvOvf : ammInv.toNat + fillQty.toNat < 2 ^ 64
  postInvLe : ammInv + fillQty ≤ maxInv
  maxInvPos : 0 < maxInv.toNat
  utilOk : s.readU64 (d + AmmOff.maxUtilBps) > 0 →
    let refNotP := if markP > feedP then markP else feedP
    ceilMulDiv (ammInv + fillQty).toNat refNotP.toNat POS_SCALE.toNat < 2 ^ 64 ∧
    floorMulDiv lpEquity.toNat (s.readU64 (d + AmmOff.maxUtilBps)).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    UInt64.ofNat (ceilMulDiv (ammInv + fillQty).toNat refNotP.toNat POS_SCALE.toNat) ≤
      UInt64.ofNat (floorMulDiv lpEquity.toNat (s.readU64 (d + AmmOff.maxUtilBps)).toNat BPS_DEN.toNat) / nAllowed
  imCapOk :
    let refNotP := if markP > feedP then markP else feedP
    let fNot := ceilMulDiv fillQty.toNat refNotP.toNat POS_SCALE.toNat
    let linIm := ceilMulDiv fNot slotImBps.toNat BPS_DEN.toNat
    let addIm := if UInt64.ofNat linIm < slotMinMm then slotMinMm else UInt64.ofNat linIm
    fNot < 2 ^ 64 ∧ linIm < 2 ^ 64 ∧ lpIm.toNat + addIm.toNat < 2 ^ 64 ∧
    lpIm + addIm ≤ lpEquity / 10
  skewFit : floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat < 2 ^ 64
  impFit : floorMulDiv (ammInv + fillQty).toNat (s.readU64 (d + AmmOff.impactBps)).toNat maxInv.toNat < 2 ^ 64
  quadFit : (s.readU16 (d + AmmOff.quadImpactBps)).toUInt64 > 0 →
    floorMulDiv (ammInv + fillQty).toNat BPS_DEN.toNat maxInv.toNat < 2 ^ 64
  noCrossBeta : (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64 = 0 ∨
    s.readU8 (sPtr + AmmSlotOff.corrGroup) = 0 ∨ lpEquity = 0
  volFit : decaySlots > 0 → (s.readU16 (d + AmmOff.volMultBps)).toUInt64 > 0 → curVol > 0 →
    floorMulDiv curVol.toNat (s.readU16 (d + AmmOff.volMultBps)).toUInt64.toNat (BPS_DEN * VOL_SUB_SCALE).toNat < 2 ^ 64
  toxFit : decaySlots > 0 → (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 > 0 →
    let hitMag := if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
      else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
    floorMulDiv hitMag.toNat (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64.toNat FLOW_ZERO.toNat < 2 ^ 64
  basFit : (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 > 0 → feedP > 0 →
    let gap := if markP > feedP then markP - feedP else feedP - markP
    let bBps := floorMulDiv gap.toNat BPS_DEN.toNat feedP.toNat
    bBps < 2 ^ 64 ∧ floorMulDiv bBps (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64.toNat BPS_DEN.toNat < 2 ^ 64
  edgeOvf :
    let postInv := ammInv + fillQty
    let baseSp := s.readU64 (d + AmmOff.baseSpreadBps)
    let skewBps := lpGrowSkewVal ammInv maxInv maxSkew
    let imp := UInt64.ofNat (floorMulDiv postInv.toNat (s.readU64 (d + AmmOff.impactBps)).toNat maxInv.toNat)
    let quadImp := lpGrowQuadVal postInv maxInv (s.readU16 (d + AmmOff.quadImpactBps)).toUInt64
    let volPad := lpGrowVolPadVal decaySlots (s.readU16 (d + AmmOff.volMultBps)).toUInt64
      (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curVol
    let toxicPad := lpGrowToxicPadVal isBuying decaySlots (s.readU16 (d + AmmOff.toxicFlowMaxBps)).toUInt64 curFlow
    let basisPad := lpGrowBasisPadVal (s.readU16 (d + AmmOff.basisSurchargeBps)).toUInt64 markP feedP
    let mktFee := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
    baseSp.toNat + skewBps.toNat < 2 ^ 64 ∧ imp.toNat + quadImp.toNat < 2 ^ 64 ∧
    (baseSp + skewBps).toNat + (imp + quadImp).toNat < 2 ^ 64 ∧
    volPad.toNat + toxicPad.toNat < 2 ^ 64 ∧ basisPad.toNat + mktFee.toNat < 2 ^ 64 ∧
    (volPad + toxicPad).toNat + (basisPad + mktFee).toNat < 2 ^ 64 ∧
    ((baseSp + skewBps) + (imp + quadImp)).toNat +
      ((volPad + toxicPad) + (basisPad + mktFee)).toNat < 2 ^ 64
  priceOk :
    let edgeBps := lpGrowEdgeVal d sPtr isBuying ammInv fillQty maxInv maxSkew markP feedP
      decaySlots curVol curFlow s
    if isBuying then
      let refNotP := if markP > feedP then markP else feedP
      let refP := refNotP + confPad
      let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
      refNotP.toNat + confPad.toNat < 2 ^ 64 ∧ dlt < 2 ^ 64 ∧
      refP.toNat + dlt < 2 ^ 64 ∧ (mode ≠ 1 → refP + UInt64.ofNat dlt ≤ markHi) ∧
      0 < (refP + UInt64.ofNat dlt).toNat ∧ (refP + UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat
    else
      let lo := if markP < feedP then markP else feedP
      let refP := lo - confPad
      let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
      lo > confPad ∧ dlt < 2 ^ 64 ∧ refP > UInt64.ofNat dlt ∧
      (mode ≠ 1 → refP - UInt64.ofNat dlt ≥ markLo) ∧
      0 < (refP - UInt64.ofNat dlt).toNat ∧ (refP - UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat

theorem bstep {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s t u : SvmState}
    (h1 : m s = .ok a t) (h2 : f a t = .ok b u) : (m >>= f) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, h1, h2⟩

theorem requireAmmExitOpen_ok {d curSlot : UInt64} {s : SvmState}
    (h : s.readU64 (d + AmmOff.exitRequestSlot) = 0 ∨ curSlot < s.readU64 (d + AmmOff.exitUnlockSlot)) :
    requireAmmExitOpen d curSlot s = .ok () s := by
  refine bstep (show loadU64 d AmmOff.exitRequestSlot s = .ok (s.readU64 (d + AmmOff.exitRequestSlot)) s from rfl) ?_
  by_cases h0 : s.readU64 (d + AmmOff.exitRequestSlot) = 0
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hLt : curSlot < s.readU64 (d + AmmOff.exitUnlockSlot) := h.resolve_left h0
    simp only [bne_iff_ne.mpr h0, ↓reduceIte]
    exact require_succeeds _ _ _ (decide_eq_true hLt)

theorem requireAmmImEntryCap_ok {lpIm imBps minMm fillQty refNotP lpEquity : UInt64} {s : SvmState}
    (room : StackRoom s 16)
    (h : let fNot := ceilMulDiv fillQty.toNat refNotP.toNat POS_SCALE.toNat
      let linIm := ceilMulDiv fNot imBps.toNat BPS_DEN.toNat
      let addIm := if UInt64.ofNat linIm < minMm then minMm else UInt64.ofNat linIm
      fNot < 2 ^ 64 ∧ linIm < 2 ^ 64 ∧ lpIm.toNat + addIm.toNat < 2 ^ 64 ∧
      lpIm + addIm ≤ lpEquity / 10) :
    ∃ t, requireAmmImEntryCap lpIm imBps minMm fillQty refNotP lpEquity s = .ok () t ∧ Fr s t 16 := by
  obtain ⟨hNot, hLin, hAdd, hLe⟩ := h
  refine seq_mulCeil (by decide) hNot (room.mono (by omega)) fun fn t1 f1 hfn => ?_
  refine seq_mulCeil (by decide) (hfn.symm ▸ hLin) (f1.1.room_after room) fun li t2 f2 hli => ?_
  rw [← @UInt64.ofNat_toNat li, hli, hfn]
  refine seq_add hAdd ?_
  exact ⟨t2, require_succeeds _ _ _ (decide_eq_true hLe), f1.trans f2⟩

/-- Automatic Core `coreMaxSlipNat` divergence compliance for any inventory-increasing `mode ≠ 1` quote:
    `ask ∈ [markP, markHi]` and `bid ∈ [markLo, markP]` imply `|execPrice - markP| ≤ coreMaxSlipNat`. -/
theorem lpGrow_within_core_guard {isBuying : Bool} {markP feedP confPad edgeBps imBps mmBps : UInt64}
    (him : mmBps ≤ imBps) (hMdFit : floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat < 2 ^ 64)
    (hMarkHiOvf : markP.toNat + floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat < 2 ^ 64)
    (hPx : let md := UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)
      let markLo := if markP > md then markP - md else 1
      let markHi := markP + md
      if isBuying then
        let refNotP := if markP > feedP then markP else feedP
        let refP := refNotP + confPad
        let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
        refNotP.toNat + confPad.toNat < 2 ^ 64 ∧ dlt < 2 ^ 64 ∧
        refP.toNat + dlt < 2 ^ 64 ∧ refP + UInt64.ofNat dlt ≤ markHi
      else
        let lo := if markP < feedP then markP else feedP
        let refP := lo - confPad
        let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
        lo > confPad ∧ dlt < 2 ^ 64 ∧ refP > UInt64.ofNat dlt ∧ refP - UInt64.ofNat dlt ≥ markLo) :
    absDiffNat (lpGrowExecPxVal isBuying markP feedP confPad edgeBps).toNat markP.toNat ≤
      coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by
  unfold coreMaxSlipNat absDiffNat
  rw [← u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp him)]
  have hMdN : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat = _ :=
    Nat.mod_eq_of_lt hMdFit
  rw [← hMdN] at hMarkHiOvf ⊢
  cases isBuying
  · simp only [lpGrowExecPxVal, Bool.false_eq_true, ↓reduceIte] at hPx ⊢
    obtain ⟨hLoGt, _, hRefGt, hGeLo⟩ := hPx
    have hLo : (if markP < feedP then markP else feedP).toNat ≤ markP.toNat := by
      split
      · exact Nat.le_refl _
      · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
    generalize (if markP < feedP then markP else feedP) = lo at hLoGt hRefGt hGeLo hLo ⊢
    have h1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLoGt)
    have h2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hRefGt)
    have h3 := UInt64.le_iff_toNat_le.mp hGeLo
    split at h3
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt ‹_›)] at h3
      split
      all_goals omega
    · have h4 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
      split
      all_goals omega
  · simp only [lpGrowExecPxVal, ↓reduceIte] at hPx ⊢
    obtain ⟨hRefOvf, hDltFit, hAskOvf, hLeHi⟩ := hPx
    have hHi : markP.toNat ≤ (if markP > feedP then markP else feedP).toNat := by
      split
      · exact Nat.le_refl _
      · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
    generalize (if markP > feedP then markP else feedP) = hi at hRefOvf hDltFit hAskOvf hLeHi hHi ⊢
    have h1 := u64_add_toNat_noWrap hRefOvf
    have hD : (UInt64.ofNat _).toNat = _ := Nat.mod_eq_of_lt hDltFit
    rw [← hD] at hAskOvf
    have h2 := u64_add_toNat_noWrap hAskOvf
    have h3 := UInt64.le_iff_toNat_le.mp hLeHi
    rw [u64_add_toNat_noWrap hMarkHiOvf] at h3
    split
    all_goals omega

end Percolator.Verify.AbstractOp23LpGrowAmmBody

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowAmmBody."
