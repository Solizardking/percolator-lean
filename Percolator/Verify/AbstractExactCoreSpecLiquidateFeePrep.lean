import Percolator.Verify.AbstractLiqMode1HeadlineA
import LeanSVM.Verify.Hygiene
/-!
# Exact spec of the liquidation fee computation `liqFeePrep` (Op 12) (Issue #171, keystone)

`liqFeePrep_exact` steps the fee computation of `handleLiquidate` ONCE: the two no-wrap equity
sums, the trigger and mode guards, the three fee kernel calls in source order (`sideEffQty`,
`mulDiv64Ceil`, `mulDiv64`) with exact arguments, the closed-form fee value, and on a partial close
the three remainder kernel calls (`effQtyCeil`, `legCloseCap`, `computeMarginWithAdlFloor`) with the
post-fee solvency guards. The remainder calls take their open-interest arguments as raw reads of the
market account at the state after the fee kernels (stack-only away from the entry state).
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidateFeePrep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedLiqPhases AbstractLiqMode1Base AbstractLiqMode1HeadlineA TypedLiqMeta AbstractCoreExactRules

/-- Guards and kernel calls of the partial-close remainder check: `s3` is the state after the fee
    kernels, `sF` the final state, `avail` the fee cap `freeCap + legLock`. -/
def RemCheck (m : Ptr) (side : UInt8) (remRaw posPnl avail fee mark : UInt64) (s3 sF : SvmState) : Prop :=
  (remRaw = 0 ∧ sF = s3) ∨
  (0 < remRaw.toNat ∧ ∃ (remEff remCap remMm : UInt64) (s4 s5 : SvmState),
    effQtyCeil remRaw (s3.readU64 (m + if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff))
      (s3.readU64 (m + if side == SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)) s3 =
      .ok remEff s4 ∧
    legCloseCap remRaw (s3.readU64 (m + if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff))
      (s3.readU64 (m + if side == SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)) s4 =
      .ok remCap s5 ∧
    computeMarginWithAdlFloor remEff
      (s3.readU64 (m + if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff))
      (s3.readU64 (m + if side == SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)) mark
      (Market.read s3 m).mmBps (Market.read s3 m).minMm s5 = .ok remMm sF ∧
    0 < remCap.toNat ∧ 0 < remEff.toNat ∧ 0 < (avail - fee).toNat ∧
    (avail - fee).toNat + posPnl.toNat < 2 ^ 64 ∧
    remMm.toNat ≤ (avail - fee).toNat + posPnl.toNat ∧ (Market.read s3 m).minMm.toNat ≤ remMm.toNat)

/-- Exact outcome of a successful `liqFeePrep` run from `s0` to `sF` returning `fee`. -/
structure FeePrep (m : Ptr) (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (s0 sF : SvmState) (fee : UInt64) : Prop where
  availNoWrap : freeCap.toNat + legLock.toNat < 2 ^ 64
  eqNoWrap : freeCap.toNat + legLock.toNat + posPnl.toNat < 2 ^ 64
  trigger : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat
  modeOk : mode = 1 ∨ 0 < shortfall.toNat
  feeEq : fee.toNat = liqFeeExact (sideEffQtyNat (Market.read s0 m) side rawClose)
    (Market.read s0 m).markPrice.toNat (Market.read s0 m).liqFeeBps.toNat (freeCap.toNat + legLock.toNat)
  bound : fee.toNat ≤ freeCap.toNat + legLock.toNat
  step : StepOK s0 sF 56
  quiet : MPq s0 sF
  calls : ∃ (closeEff notional maxFee : UInt64) (s1 s2 s3 : SvmState),
    sideEffQty m side rawClose s0 = .ok closeEff s1 ∧
    mulDiv64Ceil closeEff (Market.read s0 m).markPrice POS_SCALE s1 = .ok notional s2 ∧
    mulDiv64 notional (Market.read s0 m).liqFeeBps BPS_DEN s2 = .ok maxFee s3 ∧
    fee = (if maxFee < freeCap + legLock then maxFee else freeCap + legLock) ∧
    StepOK s0 s3 24 ∧
    RemCheck m side remRaw posPnl (freeCap + legLock) fee (Market.read s0 m).markPrice s3 sF

/-- The fee computation of `handleLiquidate`, stepped once. -/
theorem liqFeePrep_exact (mkt : AccountView) (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64)
    (mode side : UInt8) {s0 sF : SvmState} {fee : UInt64} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqFeePrep mkt posPnl rawClose remRaw freeCap legLock legMm shortfall mode side s0 = .ok fee sF) :
    FeePrep (AccountView.dataPtr mkt) posPnl rawClose remRaw freeCap legLock legMm shortfall mode side s0 sF fee := by
  unfold liqFeePrep at h
  revert hSp
  svm_peel_body h
  intro hSp
  have hAv := hadd_1
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq hreq_1
  have hTrig : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat :=
    hreq.imp UInt64.lt_iff_toNat_lt.mp fun hlt => by
      exact hnat ▸ UInt64.lt_iff_toNat_lt.mp hlt
  obtain ⟨closeEff, s1, hSEff, h⟩ := (bind_ok_iff ..).mp h
  have hEffVal : closeEff.toNat = sideEffQtyNat (Market.read s0 (AccountView.dataPtr mkt)) side rawClose := by
    have hS := hSEff
    unfold sideEffQty at hS
    replace hS := SvmPeel.bind_loadU64_ok hS
    replace hS := SvmPeel.bind_loadU64_ok hS
    have hE := (effQtyCeil_spec (hSp.mono (by omega)) hS).1
    unfold sideEffQtyNat
    by_cases hl : side = SIDE_LONG
    · simp only [hl, beq_self_eq_true, ↓reduceIte] at hE ⊢
      exact hE
    · simp only [hl, beq_iff_eq, ↓reduceIte] at hE ⊢
      exact hE
  have steps1 : StepOK s0 s1 8 ∧ MPq s0 s1 :=
    ⟨sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) hSEff, MPq.of_pres (mp_sEff _ _ _) (pp_sEff _ _ _) hSEff⟩
  obtain ⟨notional, s2, hNot, h⟩ := (bind_ok_iff ..).mp h
  have hNotSp := mulDiv64Ceil_step (steps1.1.1.room_after (need := 8) (hSp.mono (by omega))) hNot
  have steps2 : StepOK s0 s2 (8 + 8) ∧ MPq s0 s2 :=
    ⟨steps1.1.trans hNotSp.2.2, steps1.2.trans (MPq.of_pres (SvmMetaPres.mdc _ _ _) (PrivPres.mdc _ _ _) hNot)⟩
  replace h := bind_loadU64_ok h
  have hBpsEq : s2.readU64 (AccountView.dataPtr mkt + Market.liqFeeBpsOff) =
      (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps :=
    congrArg Market.liqFeeBps (Market.read_eq_of_memStackOr hvm steps2.1.2.1 (fun _ _ b => b))
  rw [hBpsEq] at h
  obtain ⟨maxFee, s3, hMax, h⟩ := (bind_ok_iff ..).mp h
  have hMaxSp := mulDiv64_step (steps2.1.1.room_after (need := 8) (hSp.mono (by omega))) hMax
  have steps3 : StepOK s0 s3 (8 + 8 + 8) ∧ MPq s0 s3 :=
    ⟨steps2.1.trans hMaxSp.2.2, steps2.2.trans (MPq.of_pres (SvmMetaPres.md _ _ _) (PrivPres.md _ _ _) hMax)⟩
  have hFeeDef : (if maxFee < freeCap + legLock then maxFee else freeCap + legLock).toNat =
      liqFeeExact (sideEffQtyNat (Market.read s0 (AccountView.dataPtr mkt)) side rawClose)
        (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) := by
    have hM := minU_toNat maxFee (freeCap + legLock)
    unfold minU at hM
    rw [hM, hMaxSp.2.1, hNotSp.2.1, hEffVal, hAv]
    rfl
  by_cases more : remRaw > 0
  · simp only [more, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨remEff, s4, h4, h⟩ := (bind_ok_iff ..).mp h
    have steps4 : StepOK s0 s4 (8 + 8 + 8 + 8) ∧ MPq s0 s4 :=
      ⟨steps3.1.trans (effQtyCeil_spec (steps3.1.1.room_after (need := 8) (hSp.mono (by omega))) h4).2,
        steps3.2.trans (MPq.of_pres (mp_eqc _ _ _) (pp_eqc _ _ _) h4)⟩
    obtain ⟨remCap, s5, h5, h⟩ := (bind_ok_iff ..).mp h
    have steps5 : StepOK s0 s5 (8 + 8 + 8 + 8 + 8) ∧ MPq s0 s5 :=
      ⟨steps4.1.trans (legCloseCap_spec (steps4.1.1.room_after (need := 8) (hSp.mono (by omega))) h5).2,
        steps4.2.trans (MPq.of_pres (mp_lcc _ _ _) (pp_lcc _ _ _) h5)⟩
    obtain ⟨remMm, s6, h6, h⟩ := (bind_ok_iff ..).mp h
    have steps6 : StepOK s0 s6 (8 + 8 + 8 + 8 + 8 + 16) ∧ MPq s0 s6 :=
      ⟨steps5.1.trans (computeMarginWithAdlFloor_spec (steps5.1.1.room_after (need := 16) (hSp.mono (by omega))) h6).2,
        steps5.2.trans (MPq.of_pres (mp_cmaf _ _ _ _ _ _) (pp_cmaf _ _ _ _ _ _) h6)⟩
    obtain ⟨hPostAdd, h⟩ := bind_checkedAdd64_ok h
    obtain ⟨hRem, h⟩ := bind_require_ok h
    obtain ⟨hFeEq, hStEq⟩ := (pure_ok_iff ..).mp h
    subst hFeEq
    subst hStEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRem
    obtain ⟨⟨⟨⟨gCap, gEff⟩, gAvail⟩, gEq⟩, gMin⟩ := hRem
    exact ⟨hadd, hbound, hTrig, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, steps6.1.mono (by decide), steps6.2,
      closeEff, notional, maxFee, s1, s2, s3, hSEff, hNot, hMax, rfl, steps3.1,
      Or.inr ⟨UInt64.lt_iff_toNat_lt.mp more, remEff, remCap, remMm, s4, s5, h4, h5, h6,
        UInt64.lt_iff_toNat_lt.mp gCap, UInt64.lt_iff_toNat_lt.mp gEff, UInt64.lt_iff_toNat_lt.mp gAvail,
        hPostAdd.1, hPostAdd.2 ▸ UInt64.le_iff_toNat_le.mp gEq, UInt64.le_iff_toNat_le.mp gMin⟩⟩
  · simp only [more, ↓reduceIte] at h
    obtain ⟨hFeEq, hStEq⟩ := (pure_ok_iff ..).mp h
    subst hFeEq
    subst hStEq
    exact ⟨hadd, hbound, hTrig, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, steps3.1.mono (by decide), steps3.2,
      closeEff, notional, maxFee, s1, s2, _, hSEff, hNot, hMax, rfl, steps3.1,
      Or.inl ⟨u64_eq_zero_of_not_pos more, rfl⟩⟩

end Percolator.Verify.AbstractExactCoreSpecLiquidateFeePrep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidateFeePrep."
