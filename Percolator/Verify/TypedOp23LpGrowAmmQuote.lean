import Percolator.Verify.TypedOp23LpGrowAmmStep
import Percolator.Verify.TypedOp23OracleAmmQuote

/-!
Compiled `OracleAmmMatcher.oracleAmmQuoteBody` forward existence on LP-opening/growing quotes
(`isReducing = false`: Case A flat/unallocated LP and Case B same-side LP, both directions).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowAmmQuote

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.ExecAuto LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedCompanionSuite
open Percolator.Verify.TypedReduceOnlyAdmission Percolator.Verify.TypedReduceOnlyForwardPrefix
open Percolator.Verify.TypedReduceOnlyForwardStep Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23LpGrowAmmBody Percolator.Verify.TypedOp23LpGrowAmmPads
open Percolator.Verify.TypedOp23LpGrowAmmStep

/-- AMM leg side read by `oracleAmmQuoteBody` (`SIDE_FLAT` when unallocated). -/
def ammSideOf (s : SvmState) (fData : Ptr) (k : UInt64) : UInt8 :=
  if k < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side) else SIDE_FLAT

/-- AMM leg `rawBasis` read by `oracleAmmQuoteBody` (`0` when unallocated). -/
def ammInvU64 (s : SvmState) (fData : Ptr) (k : UInt64) : UInt64 :=
  if k < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) else 0

/-- Exact `isReducing = false` condition of compiled `oracleAmmQuoteBody` (Case A or Case B). -/
def AmmNonReducing (s : SvmState) (fData : Ptr) (k : UInt64) (mode takerIsLong : UInt8) : Prop :=
  ((isBuyingB mode takerIsLong && ammSideOf s fData k == SIDE_LONG && ammInvU64 s fData k > 0) ||
    (!isBuyingB mode takerIsLong && ammSideOf s fData k == SIDE_SHORT && ammInvU64 s fData k > 0)) = false

private theorem load_side_inv_cont_ok (fData : Ptr) (k : UInt64) (s : SvmState)
    (K : UInt8 → UInt64 → SolanaM Unit) (P : SvmState → Prop)
    (hK : ∃ u, K (ammSideOf s fData k) (ammInvU64 s fData k) s = .ok () u ∧ P u) :
    ∃ u, (do
      let ammSide ← if k < MAX_LEGS then loadU8 (fData + PflOff.headerSize + k * PflOff.legStride) LegOff.side
        else pure SIDE_FLAT
      let ammInv ← if k < MAX_LEGS then loadU64 (fData + PflOff.headerSize + k * PflOff.legStride) LegOff.rawBasis
        else pure 0
      K ammSide ammInv) s = .ok () u ∧ P u := by
  by_cases h : k < MAX_LEGS
  · simp only [ammSideOf, ammInvU64, h, ↓reduceIte] at hK ⊢
    exact seq_ld rfl (seq_ld rfl hK)
  · simp only [ammSideOf, ammInvU64, h, ↓reduceIte] at hK ⊢
    exact hK

private theorem active_fresh_cont_ok (fData : Ptr) (k curSlot : UInt64) (ammSide isRamping : UInt8)
    (s : SvmState) (K : SolanaM Unit) (P : SvmState → Prop)
    (hFresh : k < MAX_LEGS → ammSide ≠ SIDE_FLAT →
      let lp := fData + PflOff.headerSize + k * PflOff.legStride
      (s.readU8 (lp + LegOff.bankruptMark) == 0 && s.readU64 (lp + LegOff.lastRefreshSlot) == curSlot) = true ∧
      ((isRamping &&& 4) == 0 || s.readU8 (lp + LegOff.postOracle) == 1) = true)
    (hK : ∃ u, K s = .ok () u ∧ P u) :
    ∃ u, (if (decide (k < MAX_LEGS) && ammSide != SIDE_FLAT) = true then do
        let legPtr := fData + PflOff.headerSize + k * PflOff.legStride
        let legSlot ← loadU64 legPtr LegOff.lastRefreshSlot
        let legBank ← loadU8 legPtr LegOff.bankruptMark
        SolanaM.require (legBank == 0 && legSlot == curSlot) AErr.stalePortfolio
        SolanaM.require ((isRamping &&& 4) == 0 || (← loadU8 legPtr LegOff.postOracle) == 1) AErr.stalePortfolio
        K
      else K) s = .ok () u ∧ P u := by
  by_cases hc : (decide (k < MAX_LEGS) && ammSide != SIDE_FLAT) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨h1, h2⟩ := hFresh hc.1 hc.2
    exact seq_ld rfl (seq_ld rfl (seq_req h1 (seq_ld rfl (seq_req h2 hK))))
  · rw [ite_eq_right hc]
    exact hK

private theorem lpGrow_priceOk_bounds {isBuying : Bool} {mode : UInt8}
    {markP feedP confPad markLo markHi edgeBps : UInt64}
    (hp : if isBuying then
        let refP := (if markP > feedP then markP else feedP) + confPad
        let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
        (if markP > feedP then markP else feedP).toNat + confPad.toNat < 2 ^ 64 ∧ dlt < 2 ^ 64 ∧
        refP.toNat + dlt < 2 ^ 64 ∧ (mode ≠ 1 → refP + UInt64.ofNat dlt ≤ markHi) ∧
        0 < (refP + UInt64.ofNat dlt).toNat ∧ (refP + UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat
      else
        let lo := if markP < feedP then markP else feedP
        let dlt := ceilMulDiv (lo - confPad).toNat edgeBps.toNat BPS_DEN.toNat
        lo > confPad ∧ dlt < 2 ^ 64 ∧ (lo - confPad) > UInt64.ofNat dlt ∧
        (mode ≠ 1 → (lo - confPad) - UInt64.ofNat dlt ≥ markLo) ∧
        0 < ((lo - confPad) - UInt64.ofNat dlt).toNat ∧ ((lo - confPad) - UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat) :
    0 < (lpGrowExecPxVal isBuying markP feedP confPad edgeBps).toNat ∧
    (lpGrowExecPxVal isBuying markP feedP confPad edgeBps).toNat ≤ MAX_PRICE.toNat := by
  cases isBuying
  · exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩

/-- Complete hypotheses for compiled `oracleAmmQuoteBody` on a non-reducing (LP open/grow) quote. -/
structure LpGrowQuoteHyps (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8)
    (s st : SvmState) (k feedP feedC : UInt64) : Prop where
  hd : SpanValid d AmmOff.size
  hs : sPtr = d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
  hm : mSlot < MAX_LEGS
  acc : FeedWith s sPtr feedAcc feedP feedC st
  slot : findPflLegSlotLoop fData mid 0 s = .ok k s
  hNonRed : AmmNonReducing s fData k mode takerIsLong
  hFresh : k < MAX_LEGS → ammSideOf s fData k ≠ SIDE_FLAT →
    let lp := fData + PflOff.headerSize + k * PflOff.legStride
    SpanValid lp PflOff.legStride ∧
    s.readU64 (lp + LegOff.lastRefreshSlot) = s.slot ∧
    (s.readU8 (lp + LegOff.bankruptMark) == 0) = true ∧
    ((isRamping &&& 4) == 0 || s.readU8 (lp + LegOff.postOracle) == 1) = true
  cap : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64
  mhb : markP.toNat + floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  mmb : floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  cpb : confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) < 2 ^ 64
  hvol :
    let prevP := s.readU64 (sPtr + AmmSlotOff.lastFeedPrice)
    let authMag := ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) (ammSideOf s fData k)
      (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) (ammInvU64 s fData k)
    let prevSlot := s.readU64 (sPtr + AmmSlotOff.lastQuoteSlot)
    let dt := if s.slot > prevSlot then s.slot - prevSlot else 0
    prevP > 0 ∧ (authMag > 0 ∨ prevSlot ≠ 0 ∧ dt < (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64) →
      floorMulDiv (if feedP > prevP then feedP - prevP else prevP - feedP).toNat
        (BPS_DEN * VOL_SUB_SCALE).toNat prevP.toNat < 2 ^ 64
  hinv : 0 < (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
  hq : 0 < maxQty.toNat
  hmf : 0 < (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat
  hrew : (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) (ammSideOf s fData k)
    (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) (ammInvU64 s fData k)).toNat * feedP.toNat /
      POS_SCALE.toNat < 2 ^ 64
  branchOk : ∀ (pad md curVol curFlow : UInt64),
    pad.toNat = confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) →
    md.toNat = floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat →
    curVol.toNat ≤ 10 ^ 9 →
    let fillQty := if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
      else s.readU64 (sPtr + AmmSlotOff.maxFillQty)
    let lpEq := s.readU64 (fData + PflOff.capital) + s.readU64 (fData + PflOff.totalLockedMm)
    LpGrowBranchHyps d sPtr (isBuyingB mode takerIsLong) mode s.slot (ammInvU64 s fData k)
      fillQty (s.readU64 (sPtr + AmmSlotOff.maxInvQty)) (s.readU64 (d + AmmOff.maxSkewBps))
      markP feedP pad (if markP > md then markP - md else 1) (markP + md)
      lpEq (s.readU64 (fData + PflOff.totalIm)) (s.readU16 (sPtr + AmmSlotOff.imBps)).toUInt64
      (s.readU64 (sPtr + AmmSlotOff.minMm)) nAllowed
      (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64 curVol curFlow s
  room : 400 ≤ s.stackSp.toNat
  hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  align : s.stackSp.toNat % 8 = 0

/-- Forward existence of compiled `OracleAmmMatcher.oracleAmmQuoteBody` on a non-reducing (Case A/B) quote. -/
theorem oracleAmmQuoteBody_lpGrow_exists {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : LpGrowQuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode
      takerIsLong isRamping s st k feedP feedC) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))) =
        (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
          else s.readU64 (sPtr + AmmSlotOff.maxFillQty)) ∧
      ∃ curVol curFlow : UInt64, curVol.toNat ≤ 10 ^ 9 ∧
        let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
        let fillQty := if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
          else s.readU64 (sPtr + AmmSlotOff.maxFillQty)
        let edge := lpGrowEdgeVal d sPtr (isBuyingB mode takerIsLong) (ammInvU64 s fData k) fillQty
          (s.readU64 (sPtr + AmmSlotOff.maxInvQty)) (s.readU64 (d + AmmOff.maxSkewBps))
          markP feedP (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64 curVol curFlow s
        t.readU64 (d + AmmOff.quotesBase) =
          lpGrowExecPxVal (isBuyingB mode takerIsLong) markP feedP pad edge ∧
        0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
        (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
        t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        t.readU32 (d + AmmOff.status) = 0 ∧
        t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨hd, hs, hm, acc, slot, hNonRed, hFresh, cap, mhb, mmb, cpb, hvol, hinv, hq, hmf, hrew,
    hBr, room, hi, align⟩ := H
  obtain ⟨b, cs, ct, mc, hclock, hparse, hmul, hconf⟩ := acc
  obtain ⟨hcs, hb1, hb2, clockC⟩ := clock_cert (by omega) hi align hclock
  obtain ⟨hmq, hq1, hq2, mulC⟩ := mul_cert (by omega) (by omega) hmul
  unfold oracleAmmQuoteBody
  svm_fwd_step using [fwd_of_eq slot]
  refine load_side_inv_cont_ok fData k s _ _ ?_
  iterate 18 svm_fwd_step using [clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  refine good_have _ _ _ _ fun jp hjp => ?_
  subst hjp
  have cst : MemStackOr s st (fun _ => False) := by svm_wire_commit
  have rst : StackRoom st 352 :=
    StackStep.room_after (StackStep.room_after (k := 40) ⟨room, hi⟩ ⟨hb1, hb2⟩) ⟨hq1, hq2⟩
  refine confPad_cont_ok feedC _ _ _ _ ((rd64 cst hd (off := AmmOff.confMultBps) (by decide)).symm ▸ cpb)
    (rst.mono (by decide)) fun pad t1 fr1 hpad => ?_
  rw [rd64 cst hd (by decide)] at hpad
  obtain ⟨fs1, fm1⟩ := fr1
  have rt1 : StackRoom t1 344 := fs1.room_after rst
  refine seq_mul (by decide) mmb (rt1.mono (by decide)) fun md w fr hmd => ?_
  have rw0 : StackRoom w 336 := fr.1.room_after rt1
  have cum : MemStackOr s w (fun _ => False) := (cst.trans_same fm1).trans_same fr.2
  refine seq_add (by omega) (seq_ld rfl (seq_ld rfl (good_have _ _ _ _ fun jp hjp => ?_)))
  subst hjp
  refine active_fresh_cont_ok fData k cs (ammSideOf s fData k) isRamping w _ _ ?_ ?_
  · intro hk hns
    dsimp only
    obtain ⟨hlv, hls, hbk, hpo⟩ := hFresh hk hns
    rw [rd8 cum hlv (by decide), rd64 cum hlv (by decide), rd8 cum hlv (by decide), hcs]
    exact ⟨by simp only [hbk, hls, beq_self_eq_true, Bool.and_self], hpo⟩
  show ∃ u, _ = _ ∧ _
  iterate 5 svm_fwd_step using [clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  obtain ⟨hS, hSin⟩ := ammSlot_in_context d mSlot hd hm
  rw [← hs] at hS hSin
  refine ewma_vol_cont_ok _ _ _ _ _ _ _ _ _ _ (rw0.mono (by decide))
    ((rd32 cum hS (off := AmmSlotOff.volEwmaBps) (by decide)).symm ▸ UInt32.toNat_lt _)
    (by
      simp (disch := decide) only [rd64 cum hS, rd8 cum hS, rd16 cum hd, hcs]
      exact hvol)
    fun vol w2 fr2 hvol2 => ?_
  show ∃ u, _ = _ ∧ _
  have cum2 : MemStackOr s w2 (fun _ => False) := cum.trans_same fr2.2
  have rw2 : StackRoom w2 320 := fr2.1.room_after rw0
  refine ewma_flow_cont_ok _ _ _ _ _ _ _ _ _ (rw2.mono (by decide))
    (by
      split
      · decide
      · exact UInt32.toNat_lt _)
    (fun _ _ => (rd64 cst hS (off := AmmSlotOff.maxInvQty) (by decide)).symm ▸ hinv)
    fun flow w3 fr3 => ?_
  show ∃ u, _ = _ ∧ _
  have cum3 : MemStackOr s w3 (fun _ => False) := cum2.trans_same fr3.2
  have rw3 : StackRoom w3 304 := fr3.1.room_after rw2
  have hNonRed' : ((mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) &&
      ammSideOf s fData k == SIDE_LONG && decide (ammInvU64 s fData k > 0) ||
      !(mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) &&
      ammSideOf s fData k == SIDE_SHORT && decide (ammInvU64 s fData k > 0)) = false := by
    simpa only [AmmNonReducing, isBuyingB] using hNonRed
  rw [ite_eq_right (Bool.eq_false_iff.mp hNonRed')]
  simp only [hNonRed', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  let fillSt := if maxQty < st.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
    else st.readU64 (sPtr + AmmSlotOff.maxFillQty)
  have hFillEq : fillSt = (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
      else s.readU64 (sPtr + AmmSlotOff.maxFillQty)) := by
    dsimp only [fillSt]
    rw [rd64 cst hS (by decide)]
  have hBr3 : LpGrowBranchHyps d sPtr (isBuyingB mode takerIsLong) mode cs (ammInvU64 s fData k)
      fillSt (st.readU64 (sPtr + AmmSlotOff.maxInvQty)) (st.readU64 (d + AmmOff.maxSkewBps))
      markP feedP pad (if markP > md then markP - md else 1) (markP + md)
      (s.readU64 (fData + PflOff.capital) + s.readU64 (fData + PflOff.totalLockedMm))
      (s.readU64 (fData + PflOff.totalIm)) (s.readU16 (sPtr + AmmSlotOff.imBps)).toUInt64
      (s.readU64 (sPtr + AmmSlotOff.minMm)) nAllowed
      (w.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64 vol flow w3 := by
    have hb := hBr pad md vol flow hpad hmd hvol2
    rw [hcs, hFillEq, rd64 cst hS (by decide), rd64 cst hd (by decide), rd16 cum hd (by decide)]
    refine ⟨?_, ?_, hb.postInvOvf, hb.postInvLe, hb.maxInvPos, ?_, hb.imCapOk, hb.skewFit,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [lpGrowEdgeVal, rd64 cum3 hd, rd16 cum3 hd, rd8 cum3 hd,
      rd16 cum3 hS, rd8 cum3 hS]
    exact hb.exitOpen
    exact hb.notPaused
    exact hb.utilOk
    exact hb.impFit
    exact hb.quadFit
    exact hb.noCrossBeta
    exact hb.volFit
    exact hb.toxFit
    exact hb.basFit
    exact hb.edgeOvf
    exact hb.priceOk
  refine lpGrow_branch_cont_ok d sPtr fData (isBuyingB mode takerIsLong) mode cs (ammInvU64 s fData k)
    _ _ _ markP feedP pad _ _ _ _ _ _ mSlot nAllowed _ vol flow w3 hd hS _ _ (rw3.mono (by decide))
    hBr3 fun t fr4 => ?_
  have cum4 : MemStackOr s t (fun _ => False) := cum3.trans_same fr4.2
  have rt : StackRoom t 176 := fr4.1.room_after rw3
  let edge3 := lpGrowEdgeVal d sPtr (isBuyingB mode takerIsLong) (ammInvU64 s fData k) fillSt
    (st.readU64 (sPtr + AmmSlotOff.maxInvQty)) (st.readU64 (d + AmmOff.maxSkewBps))
    markP feedP (w.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64 vol flow w3
  have hEdgeEq3 : edge3 = lpGrowEdgeVal d sPtr (isBuyingB mode takerIsLong) (ammInvU64 s fData k)
      (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
        else s.readU64 (sPtr + AmmSlotOff.maxFillQty))
      (s.readU64 (sPtr + AmmSlotOff.maxInvQty)) (s.readU64 (d + AmmOff.maxSkewBps))
      markP feedP (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64 vol flow s := by
    dsimp only [edge3]
    rw [hFillEq, rd64 cst hS (by decide), rd64 cst hd (by decide), rd16 cum hd (by decide)]
    simp (disch := decide) only [lpGrowEdgeVal, rd64 cum3 hd, rd16 cum3 hd, rd16 cum3 hS]
  let px3 := lpGrowExecPxVal (isBuyingB mode takerIsLong) markP feedP pad edge3
  have hBounds : 0 < px3.toNat ∧ px3.toNat ≤ MAX_PRICE.toNat := lpGrow_priceOk_bounds hBr3.priceOk
  have hreq : (decide (px3 > 0) && decide (px3 ≤ MAX_PRICE)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact hBounds
  refine seq_u (updateAmmRewardCounters_exists d _ feedP _ cs t hd (rt.mono (by decide)) ?_) fun t1 ⟨m1, _⟩ => ?_
  · simp (disch := decide) only [rd64 cum hS, rd8 cum hS]
    exact hrew
  refine seq_req hreq (seq_u (persistAmmInvLegacy_exists d sPtr _ _ _ _ t1 hd hS hSin) fun t2 ⟨m2, _⟩ => ?_)
  refine persist_writeback_cont_ok sPtr _ _ _ _ _ _ _ _ _ _ t2 (inSpan d AmmOff.size) (fun _ => _) _ hS hSin
    fun t3 m3 => ?_
  obtain ⟨u, run, m, rbPx, rbFq, rbMag, rbSt, rbSeq⟩ :=
    response_writes_rb_full d _ _ reqSeq t3 (inSpan d AmmOff.size) hd fun _ h => h
  dsimp only [edge3, fillSt] at hEdgeEq3
  exact ⟨u, run, ((cum4.weaken fun _ h => h.elim).trans_same m1).trans_same (m2.trans_same (m3.trans_same m)),
    rbFq.trans hFillEq, vol, flow, hvol2, by rw [rbPx, u64_ofNat_eq hpad, hEdgeEq3],
    rbPx ▸ hBounds.1, rbPx ▸ hBounds.2, rbMag, rbSt, rbSeq⟩

end Percolator.Verify.TypedOp23LpGrowAmmQuote

#print axioms Percolator.Verify.TypedOp23LpGrowAmmQuote.oracleAmmQuoteBody_lpGrow_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowAmmQuote."
