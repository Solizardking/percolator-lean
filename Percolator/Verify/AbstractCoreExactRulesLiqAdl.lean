import Percolator.Verify.AbstractCoreExactRulesOracle
import Percolator.Verify.AbstractExactCoreSpecLiquidateMode0
/-! # Exact rules for the compiled Core handlers: liquidation ADL floor or wind-down -/
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
namespace Percolator.Verify.AbstractCoreExactRules
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqPhases
  Percolator.Verify.AbstractLiqMode1Base LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.AbstractExactCoreSpecLiquidateMode0
/-- `ADL_MIN` healthy-leg invariant on one side. -/
def HealthyLeg (raw oi : UInt64) : Prop :=
  (raw = 0 ∧ oi = 0) ∨ (0 < raw.toNat ∧ ADL_MIN.toNat ≤ oi.toNat * ADL_ONE.toNat / raw.toNat)
/-- Active-market arm: the liquidated side's leg is healthy, and if any liquidated-side basis remains both sides are. -/
def ActArm (side : UInt8) (M' : Market) : Prop :=
  (if side == SIDE_LONG then HealthyLeg M'.rawBasisLong M'.oiLong else HealthyLeg M'.rawBasisShort M'.oiShort) ∧
  (0 < (if side == SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat →
    HealthyLeg M'.rawBasisLong M'.oiLong ∧ HealthyLeg M'.rawBasisShort M'.oiShort)
/-- Wind-down arm: status `WINDDOWN`, only the liquidated side's `rawBasis` dropped (by `rawClose`), the
opposite side's `oi` / `rawBasis` / `adl` untouched. -/
def WdArm (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop := M'.status = STATUS_WINDDOWN ∧
  (if side == SIDE_LONG then
    M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧ M'.adlShort = M.adlShort ∧
      M'.rawBasisLong = M.rawBasisLong - rawClose
   else
    M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.adlLong = M.adlLong ∧
      M'.rawBasisShort = M.rawBasisShort - rawClose)
/-- Post-state shape of the mode-0 ADL / wind-down tail, relative to the market `M` at tail entry. -/
def LiqTailPost (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  WdArm side rawClose M M' ∨ (M.status ≠ STATUS_WINDDOWN ∧ M'.status = M.status ∧ ActArm side M')
/-- Exact value of the compiled `deriveAdlU64 oi raw` (`ADL_ONE` when `raw = 0 ∨ raw ≤ oi`, else
`floor(ADL_ONE * oi / raw)`). -/
def adlOfNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat
/-- The exact compiled ADL-floor guard `belowFloor` of the active-market ADL body, on the market's
`oiLong` / `oiShort` / `rawBasisLong` / `rawBasisShort`, with `effProp` the proportional-OI quantity:
`eff = min effProp minOi` and either the equality edge `eff = minOi ∧ sameSideRem > 0`, or
`eff < minOi` with a surviving side (`rL' > 0` / `rS' > 0`) whose derived ADL falls below `ADL_MIN`. -/
def AdlGuardVals (oiL oiS rBL rBS : UInt64) (side : UInt8) (rawClose effProp : UInt64) : Prop :=
  let mn := if oiL < oiS then oiL else oiS
  let eff := if effProp < mn then effProp else mn
  let rL := rBL - (if side = SIDE_LONG then rawClose else 0)
  let rS := rBS - (if side = SIDE_SHORT then rawClose else 0)
  (eff = mn ∧ 0 < (if side = SIDE_LONG then rL else rS)) ∨
    (eff < mn ∧ ((0 < rL ∧ adlOfNat (mn - eff) rL < ADL_MIN.toNat) ∨
      (0 < rS ∧ adlOfNat (mn - eff) rS < ADL_MIN.toNat)))
/-- `AdlGuardVals` on a market record. -/
def AdlFloorGuard (M : Market) (side : UInt8) (rawClose effProp : UInt64) : Prop :=
  AdlGuardVals M.oiLong M.oiShort M.rawBasisLong M.rawBasisShort side rawClose effProp
set_option hygiene false in
local notation "PropOi(" e "," side "," rawClose "," M ")" => UInt64.toNat e =
  (let oi := if side = SIDE_LONG then Market.oiLong M else Market.oiShort M
   let raw := if side = SIDE_LONG then Market.rawBasisLong M else Market.rawBasisShort M
   if oi = 0 ∨ raw = 0 then 0 else if oi = raw then min (UInt64.toNat rawClose) oi.toNat
     else Percolator.Core.Kernels.Specs.propClampNat (UInt64.toNat rawClose) oi.toNat raw.toNat oi.toNat)
set_option hygiene false in
local notation "WdIffGuard(" side "," rawClose "," M "," M' ")" =>
  ∃ effProp : UInt64, PropOi(effProp, side, rawClose, M) ∧
    (Market.status M' = STATUS_WINDDOWN ↔ AdlFloorGuard M side rawClose effProp) ∧
    (AdlFloorGuard M side rawClose effProp → WdArm side rawClose M M') ∧
    (¬ AdlFloorGuard M side rawClose effProp → Market.status M' = STATUS_ACTIVE ∧ ActArm side M')
private theorem cb_adl {oi raw r : UInt64} {s s' : SvmState} (room : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  have h' := deriveAdlU64_spec room h
  ⟨h'.1, h'.2.2.1, h'.2.2.2.1⟩
private theorem cb_poi {a b c r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r s') : StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec hSp h).2.1, (proportionalOiForRawU64_spec hSp h).2.2.1⟩
private theorem cb_close {m : Ptr} {raw : UInt64} {side : UInt8} {s t : SvmState}
    (hv : SpanValid m Market.size) (room : StackRoom s 16) (status : (Market.read s m).status = STATUS_WINDDOWN)
    (h : (if side == SIDE_LONG then
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
    else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true) s = .ok () t) :
    WdArm side raw (Market.read s m) (Market.read t m) := by
  have run : closeSingleLegSide m (InvMkt.sOi (side == SIDE_LONG)) (InvMkt.sRaw (side == SIDE_LONG))
      (InvMkt.sAdl (side == SIDE_LONG)) raw true s = .ok () t := by
    split at h
    all_goals simp only [InvMkt.sOi, InvMkt.sRaw, InvMkt.sAdl, *, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨oi, adl, _, read, -⟩ := InvMkt.closeSide_effect _ hv room run
  rw [read]
  unfold WdArm InvMkt.closedSide
  split
  all_goals exact ⟨status, rfl, rfl, rfl, rfl⟩
private theorem cb_healthy {oi mn eff raw a : UInt64} (hmn : mn.toNat ≤ oi.toNat) (hEff : eff.toNat ≤ mn.toNat)
    (hle : oi - eff ≤ raw)
    (ha : a.toNat = if raw = 0 ∨ raw ≤ mn - eff then 1000000000 else 1000000000 * (mn - eff).toNat / raw.toNat)
    (hchk : eff < mn → raw > 0 → ¬ a < ADL_MIN) (hlt : 0 < raw.toNat → eff < mn) : HealthyLeg raw (oi - eff) := by
  have e1 := MathAuto.toNat_sub_eq (Nat.le_trans hEff hmn)
  have e2 := MathAuto.toNat_sub_eq hEff
  have h2 := UInt64.le_iff_toNat_le.mp hle
  rcases Nat.eq_zero_or_pos raw.toNat with hr | hr
  · exact Or.inl ⟨UInt64.toNat_inj.mp hr, UInt64.toNat_inj.mp (show (oi - eff).toNat = 0 by omega)⟩
  · refine Or.inr ⟨hr, ?_⟩
    have hA := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr (hchk (hlt hr) (u64_pos_iff.mpr hr)))
    change 1000000 ≤ (oi - eff).toNat * 1000000000 / raw.toNat
    split at ha
    · have := UInt64.le_iff_toNat_le.mp ((‹_ ∨ _›).resolve_left (fun h0 => by simp [h0] at hr))
      exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    · exact Nat.le_trans (ha ▸ hA) (Nat.div_le_div_right (by omega))
private theorem cb_act_spec {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8) (rawClose : UInt64)
    {s1 s' : SvmState} (hSp : StackRoom s1 48) (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ effProp : UInt64, PropOi(effProp, side, rawClose, Market.read s1 m) ∧
      (AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        WdArm side rawClose (Market.read s1 m) (Market.read s' m)) ∧
      (¬ AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        (Market.read s' m).status = (Market.read s1 m).status ∧ ActArm side (Market.read s' m)) := by
  unfold adlActive at h
  svm_symexec +split h using [cb_adl, cb_poi]
  all_goals
    refine ⟨a, (proportionalOiForRawU64_spec (hSp.mono (by omega)) hproportionalOiForRawU64).1, ?_⟩
    have hG := hc
    simp only [UInt64.lt_iff_toNat_lt, hderiveAdlU64_1, hderiveAdlU64_1_1] at hG
  rotate_right
  · simp only [beq_iff_eq] at hs1₆ hs1₇
    replace hG : ¬ AdlFloorGuard (Market.read s1 m) side rawClose a := hG
    generalize s1.readU64 (m + Market.oiLongOff) = oiL at *
    generalize s1.readU64 (m + Market.oiShortOff) = oiS at *
    generalize hmn : (if oiL < oiS then oiL else oiS) = mn at *
    generalize heff : (if a < mn then a else mn) = eff at *
    generalize s1.readU64 (m + Market.rawBasisLongOff) - (if side = SIDE_LONG then rawClose else 0) = rL at *
    generalize s1.readU64 (m + Market.rawBasisShortOff) - (if side = SIDE_SHORT then rawClose else 0) = rS at *
    obtain ⟨hst, hL, hS, hRL, hRS⟩ : (Market.read s' m).status = (Market.read s1 m).status ∧
        (Market.read s' m).oiLong = oiL - eff ∧ (Market.read s' m).oiShort = oiS - eff ∧
        (Market.read s' m).rawBasisLong = rL ∧ (Market.read s' m).rawBasisShort = rS := by svm_pres_close
    have e1 : mn.toNat = min oiL.toNat oiS.toNat := hmn ▸ minU_toNat oiL oiS
    have e2 : eff.toNat = min a.toNat mn.toNat := heff ▸ minU_toNat a mn
    have HL := cb_healthy (oi := oiL) (by omega) (by omega) hreq.1 hderiveAdlU64_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩))
    have HS := cb_healthy (oi := oiS) (by omega) (by omega) hreq.2 hderiveAdlU64_1_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩))
    have hsame : 0 < (if side = SIDE_LONG then rL else rS).toNat → eff < mn := fun hp =>
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne (by omega) fun he =>
        hc (Or.inl ⟨UInt64.toNat_inj.mp he, u64_pos_iff.mpr hp⟩))
    refine ⟨fun g => absurd g hG, fun _ => ⟨hst, ?_⟩⟩
    rw [ActArm, hL, hS, hRL, hRS]
    by_cases hSL : side = SIDE_LONG
    all_goals
      simp only [hSL, beq_iff_eq, ↓reduceIte] at hsame ⊢
      first
      | exact ⟨HL hsame, fun hp => ⟨HL hsame, HS fun _ => hsame hp⟩⟩
      | exact ⟨HS hsame, fun hp => ⟨HL fun _ => hsame hp, HS hsame⟩⟩
  all_goals
    have hW : Market.read s1₄ m = {Market.read s1 m with status := STATUS_WINDDOWN} := by svm_pres_close
    have hWd := cb_close (side := side) (t := s') hv
      (StackStep.room_after (need := 16) (hSp.mono (by omega)) hstack) (by rw [hW]) (by simpa [hc_1] using h)
    rw [hW] at hWd
    exact ⟨fun _ => hWd, fun hn => absurd hG hn⟩
theorem cb_mode0 {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqTailPost side rawClose (Market.read s m) (Market.read s' m) := by
  obtain ⟨mid, v, hc, stack, debit, free⟩ := mode0Phase_split pf side rawClose curSlot hSp h
  obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi mid v (stack.room_after (hSp.mono (by decide))) debit
  rw [((freeLegIfEmpty_preserves_lockedMm pf hi v s' free).2.2.2.1).trans hM1]
  rcases hc with ⟨wd, close⟩ | ⟨act, run⟩
  · exact Or.inl (cb_close pf.vm (hSp.mono (by decide)) wd close)
  · obtain ⟨e, -, hWd, hA⟩ := cb_act_spec pf.vm side rawClose (hSp.mono (by decide)) run
    by_cases hG : AdlFloorGuard (Market.read s m) side rawClose e
    · exact Or.inl (hWd hG)
    · exact Or.inr ⟨act, hA hG⟩
/-- **P0.5 (compiled ADL body): wind-down iff the exact ADL-floor guard.** For a successful compiled
proportional-OI quantity `effProp` (compiled `proportionalOiForRawU64`) such that the market ends in
`STATUS_WINDDOWN` **if and only if** the compiled guard `AdlFloorGuard` holds, i.e.
`(eff = minOi ∧ sameSideRem > 0) ∨ (eff < minOi ∧ (rL' > 0 ∧ adlL < ADL_MIN ∨ rS' > 0 ∧ adlS < ADL_MIN))`.
When it holds, only the liquidated leg was closed (`WdArm`). Otherwise the market is still `STATUS_ACTIVE` and
the `ADL_MIN` healthy-leg invariant `ActArm` holds. -/
theorem adlActive_winddown_iff_adl_guard {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8)
    (rawClose : UInt64) {s1 s' : SvmState} (hSp : StackRoom s1 48)
    (hAct : (Market.read s1 m).status = STATUS_ACTIVE) (h : adlActive m side rawClose s1 = .ok () s') :
    WdIffGuard(side, rawClose, Market.read s1 m, Market.read s' m) := by
  obtain ⟨e, he, hWd, hA⟩ := cb_act_spec hv side rawClose hSp h
  have hne : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  refine ⟨e, he, ⟨fun hw => Classical.byContradiction fun hn => hne ((hAct ▸ (hA hn).1).symm.trans hw),
    fun g => (hWd g).1⟩, hWd, fun hn => ⟨(hA hn).1.trans hAct, (hA hn).2⟩⟩
/-- **P0.5 (compiled mode-0 phase): wind-down iff the exact ADL-floor guard.** For a successful compiled
`mode0Phase` (ADL body, then debit and free of the victim leg) entered on a `STATUS_ACTIVE` market `M`, there
is the exact proportional-OI quantity `effProp` such that the market ends in `STATUS_WINDDOWN` **if and only
if** `AdlFloorGuard M side rawClose effProp` — the compiled `belowFloor` test, covering both the
`eff = minOi ∧ sameSideRem > 0` equality edge and the `< ADL_MIN` ratio check on either surviving side. When it
holds, only the liquidated leg is closed (`WdArm`: `closeSingleLegSide`, opposite side untouched). Otherwise
the market stays `STATUS_ACTIVE` and the `ADL_MIN` healthy-leg invariant `ActArm` holds. -/
theorem mode0_winddown_iff_adl_guard {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 128) (hAct : (Market.read s m).status = STATUS_ACTIVE)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    WdIffGuard(side, rawClose, Market.read s m, Market.read s' m) := by
  obtain ⟨mid, v, hc, stack, debit, free⟩ := mode0Phase_split pf side rawClose curSlot hSp h
  obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi mid v (stack.room_after (hSp.mono (by decide))) debit
  rw [((freeLegIfEmpty_preserves_lockedMm pf hi v s' free).2.2.2.1).trans hM1]
  rcases hc with ⟨wd, -⟩ | ⟨-, run⟩
  · exact absurd (hAct.symm.trans wd) (by decide)
  · exact adlActive_winddown_iff_adl_guard pf.vm side rawClose (hSp.mono (by decide)) hAct run
end Percolator.Verify.AbstractCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExactRules."
