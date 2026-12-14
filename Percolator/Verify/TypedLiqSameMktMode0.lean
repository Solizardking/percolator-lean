/-
  Issue #161 (Same-Market Compiled `mode0Phase` Market Effect & Margin Bounds):
  Extracts `Mode0MktDelta` directly from compiled `mode0Phase` and derives exact `newMarginNat`
  monotonicity / slack bounds for opposite-side and same-side mode-0 liquidations.
-/
import Percolator.Verify.TypedLiqSameMktWd
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqSameMktMath Percolator.Verify.TypedLiqSameMktWd

namespace Percolator.Verify.TypedLiqSameMktMode0

private theorem wd_delta_pack {M M' : Market} {side : UInt8} {rawClose : UInt64}
    (hC : MarginCoreEq M M') (hStat : M'.status = STATUS_WINDDOWN)
    (hSide : if (side == SIDE_LONG) then
        M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧
        M'.rawBasisLong = M.rawBasisLong - rawClose
      else
        M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧
        M'.rawBasisShort = M.rawBasisShort - rawClose)
    (hRL : rawClose.toNat ≤ (if (side == SIDE_LONG) then M.rawBasisLong else M.rawBasisShort).toNat)
    (hEq1 : (if (side == SIDE_LONG) then M.oiLong else M.oiShort) =
      (if (side == SIDE_LONG) then M.rawBasisLong else M.rawBasisShort) →
      (if (side == SIDE_LONG) then M'.oiLong else M'.oiShort) =
      (if (side == SIDE_LONG) then M.rawBasisLong else M.rawBasisShort) - rawClose)
    (hZ1 : (if (side == SIDE_LONG) then M.oiLong else M.oiShort) = 0 →
      (if (side == SIDE_LONG) then M'.oiLong else M'.oiShort) = 0) :
    Mode0MktDelta side rawClose M M' := by
  refine ⟨hC, Or.inl ⟨hStat, ?_, ?_, ?_, ?_, ?_⟩⟩
  · by_cases hsl : side = SIDE_LONG
    · simp only [hsl, beq_self_eq_true, ↓reduceIte] at hSide ⊢
      exact ⟨hSide.1, hSide.2.1⟩
    · simp only [beq_iff_eq, hsl, ↓reduceIte] at hSide ⊢
      exact ⟨hSide.1, hSide.2.1⟩
  · unfold sideRaw
    by_cases hsl : side = SIDE_LONG
    · simp only [hsl, beq_self_eq_true, ↓reduceIte] at hSide ⊢
      exact hSide.2.2
    · simp only [beq_iff_eq, hsl, ↓reduceIte] at hSide ⊢
      exact hSide.2.2
  · unfold sideRaw
    by_cases hsl : side = SIDE_LONG
    · simpa only [hsl, beq_self_eq_true, ↓reduceIte] using hRL
    · simpa only [beq_iff_eq, hsl, ↓reduceIte] using hRL
  · unfold sideOi sideRaw
    by_cases hsl : side = SIDE_LONG
    · intro h
      simp only [hsl, beq_self_eq_true, ↓reduceIte] at hSide hEq1 h ⊢
      exact (hEq1 h).trans hSide.2.2.symm
    · intro h
      simp only [beq_iff_eq, hsl, ↓reduceIte] at hSide hEq1 h ⊢
      exact (hEq1 h).trans hSide.2.2.symm
  · unfold sideOi
    by_cases hsl : side = SIDE_LONG
    · simpa only [hsl, beq_self_eq_true, ↓reduceIte] using hZ1
    · simpa only [beq_iff_eq, hsl, ↓reduceIte] using hZ1

private theorem adlActive_delta {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8)
    (rawClose : UInt64) {s1 s' : SvmState} (hSp : StackRoom s1 48)
    (hNotWd : (Market.read s1 m).status ≠ STATUS_WINDDOWN)
    (h : adlActive m side rawClose s1 = .ok () s') :
    Mode0MktDelta side rawClose (Market.read s1 m) (Market.read s' m) ∧ StackStep s1 s' 40 := by
  unfold adlActive at h
  svm_symexec +split h using [cb_adl, cb_poi]
  rotate_right
  · simp only [beq_iff_eq] at hs1₆ hs1₇
    generalize hoL : s1.readU64 (m + Market.oiLongOff) = oiL at *
    generalize hoS : s1.readU64 (m + Market.oiShortOff) = oiS at *
    generalize hrL0 : s1.readU64 (m + Market.rawBasisLongOff) = rawL0 at *
    generalize hrS0 : s1.readU64 (m + Market.rawBasisShortOff) = rawS0 at *
    generalize hmn : (if oiL < oiS then oiL else oiS) = mn at *
    generalize heff : (if a < mn then a else mn) = eff at *
    have hCore : MarginCoreEq (Market.read s1 m) (Market.read s' m) :=
      ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close,
        by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    obtain ⟨hst, hL, hS, hRL, hRS⟩ : (Market.read s' m).status = (Market.read s1 m).status ∧
        (Market.read s' m).oiLong = oiL - eff ∧ (Market.read s' m).oiShort = oiS - eff ∧
        (Market.read s' m).rawBasisLong = rawL0 - (if side = SIDE_LONG then rawClose else 0) ∧
        (Market.read s' m).rawBasisShort = rawS0 - (if side = SIDE_SHORT then rawClose else 0) := by
      svm_pres_close
    have hOiLEq : (Market.read s1 m).oiLong = oiL := hoL
    have hOiSEq : (Market.read s1 m).oiShort = oiS := hoS
    have hRLEq : (Market.read s1 m).rawBasisLong = rawL0 := hrL0
    have hRSEq : (Market.read s1 m).rawBasisShort = rawS0 := hrS0
    have e1 : mn.toNat = min oiL.toNat oiS.toNat := hmn ▸ minU_toNat oiL oiS
    have e2 : eff.toNat = min a.toNat mn.toNat := heff ▸ minU_toNat a mn
    have hSubL : side = SIDE_LONG → rawClose.toNat ≤ rawL0.toNat := fun hs => by
      simpa [hs] using hsub
    have hSubS : side = SIDE_SHORT → rawClose.toNat ≤ rawS0.toNat := fun hs => by
      simpa [hs] using hsub_1
    have hEffMin : eff.toNat ≤ min (Market.read s1 m).oiLong.toNat (Market.read s1 m).oiShort.toNat := by
      rw [hOiLEq, hOiSEq]
      omega
    refine ⟨⟨hCore, Or.inr ⟨hNotWd, hst, eff, hEffMin, hOiLEq.symm ▸ hL, hOiSEq.symm ▸ hS,
      hRLEq.symm ▸ hRL, hRSEq.symm ▸ hRS, hRLEq.symm ▸ hSubL, hRSEq.symm ▸ hSubS,
      hL.symm ▸ hRL.symm ▸ hreq.1, hS.symm ▸ hRS.symm ▸ hreq.2, fun hSideLS hRemPos hOiLe => ?_⟩⟩, hstack⟩
    have hEffLt : eff.toNat < mn.toNat := Nat.lt_of_le_of_ne (by omega) fun hEq => by
      have hSamePos : (if side = SIDE_LONG then
          rawL0 - (if side = SIDE_LONG then rawClose else 0)
        else rawS0 - (if side = SIDE_SHORT then rawClose else 0)) > 0 := by
        apply u64_pos_iff.mpr
        unfold sideRaw at hRemPos
        by_cases hs : side = SIDE_LONG
        · simpa only [hs, ↓reduceIte, hRL] using hRemPos
        · simpa only [hs, ↓reduceIte, hRS] using hRemPos
      exact hc (Or.inl ⟨UInt64.toNat_inj.mp hEq, hSamePos⟩)
    have hEffEqA : eff.toNat = a.toNat := by omega
    rcases hSideLS with hs | hsS
    · have hRawSub : rawClose.toNat < rawL0.toNat := by
        unfold sideRaw at hRemPos
        simp only [hs, ↓reduceIte, hRL] at hRemPos
        have := hSubL hs
        rw [MathAuto.toNat_sub_eq this] at hRemPos
        omega
      have hOiLe' : oiL.toNat ≤ rawL0.toNat := by
        unfold sideOi sideRaw at hOiLe
        simpa only [hs, ↓reduceIte, hOiLEq, hRLEq] using hOiLe
      have hAct := act_ratio_step (eff := eff.toNat) hRawSub hOiLe' (by omega) (by
        rw [hEffEqA]
        have hP := (proportionalOiForRawU64_spec (hSp.mono (by decide)) hproportionalOiForRawU64).1
        simpa only [hs, ↓reduceIte, ← UInt64.toNat_inj, UInt64.toNat_zero] using hP)
      unfold sideOi sideRaw
      simp only [hs, ↓reduceIte, hL, hRL, hOiLEq, hRLEq]
      rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (Nat.le_of_lt hRawSub)]
      refine ⟨hAct.1, fun hEq => UInt64.toNat_inj.mp ?_⟩
      rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (Nat.le_of_lt hRawSub)]
      exact hAct.2 (congrArg UInt64.toNat hEq)
    · have hNe : SIDE_SHORT ≠ SIDE_LONG := by decide
      have hRawSub : rawClose.toNat < rawS0.toNat := by
        unfold sideRaw at hRemPos
        simp only [hsS, hNe, ↓reduceIte, hRS] at hRemPos
        have := hSubS hsS
        rw [MathAuto.toNat_sub_eq this] at hRemPos
        omega
      have hOiLe' : oiS.toNat ≤ rawS0.toNat := by
        unfold sideOi sideRaw at hOiLe
        simpa only [hsS, hNe, ↓reduceIte, hOiSEq, hRSEq] using hOiLe
      have hAct := act_ratio_step (eff := eff.toNat) hRawSub hOiLe' (by omega) (by
        rw [hEffEqA]
        have hP := (proportionalOiForRawU64_spec (hSp.mono (by decide)) hproportionalOiForRawU64).1
        simpa only [hsS, hNe, ↓reduceIte, ← UInt64.toNat_inj, UInt64.toNat_zero] using hP)
      unfold sideOi sideRaw
      simp only [hsS, hNe, ↓reduceIte, hS, hRS, hOiSEq, hRSEq]
      rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (Nat.le_of_lt hRawSub)]
      refine ⟨hAct.1, fun hEq => UInt64.toNat_inj.mp ?_⟩
      rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (Nat.le_of_lt hRawSub)]
      exact hAct.2 (congrArg UInt64.toNat hEq)
  all_goals
    have hW : Market.read s1₄ m = {Market.read s1 m with status := STATUS_WINDDOWN} := by svm_pres_close
    have hRunC : closeSingleLegSide m (InvMkt.sOi (side == SIDE_LONG)) (InvMkt.sRaw (side == SIDE_LONG))
        (InvMkt.sAdl (side == SIDE_LONG)) rawClose true s1₄ = .ok () s' := by
      simpa [InvMkt.sOi, InvMkt.sRaw, InvMkt.sAdl, hc_1] using h
    obtain ⟨hC, hSt, hSide, hRL, hEq1, hZ1, hk⟩ :=
      closeSingleLegSide_wd_delta (side == SIDE_LONG) hv
        (StackStep.room_after (need := 16) (hSp.mono (by omega)) hstack) hRunC
    rw [hW] at hC hSt hSide hRL hEq1 hZ1
    have hC' : MarginCoreEq (Market.read s1 m) (Market.read s' m) :=
      ⟨hC.marketId, hC.markPrice, hC.mmBps, hC.minMm, hC.kLong, hC.kShort⟩
    exact ⟨wd_delta_pack hC' hSt hSide hRL hEq1 hZ1, hstack.trans hk⟩

/-- Compiled `mode0Phase` satisfies `Mode0MktDelta` on the market account. -/
theorem mode0Phase_mkt_delta {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64)
    {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    Mode0MktDelta side rawClose (Market.read s m) (Market.read s' m) := by
  have hDF : ∀ {u : SvmState}, StackRoom u 40 →
      (do debitLegRaw m p slotIdx rawClose curSlot
          freeLegIfEmpty p slotIdx : SolanaM Unit) u = .ok () s' →
      Mode0MktDelta side rawClose (Market.read s m) (Market.read u m) →
      Mode0MktDelta side rawClose (Market.read s m) (Market.read s' m) := by
    intro u hRu hTail hD
    obtain ⟨_, s1, hk1, h2⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, _, ⟨a, hM1⟩, _⟩ := debitLegRaw_preserves_inv pf hi u s1 hRu hk1
    have hMEq : Market.read s' m = {Market.read u m with activeLegs := a} :=
      ((freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2).2.2.2.1).trans hM1
    rw [hMEq]
    exact hD.with_activeLegs
  unfold mode0Phase at h
  replace h := HandlerStepAuto.step_get (Market.get_status_ok_iff _) h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨winddown, h⟩ | ⟨hNotWd, h⟩
  · obtain ⟨_, mid, close, tail⟩ := KernelSpecs.do_if_val_jp_ok h
    have hRunC : closeSingleLegSide m (InvMkt.sOi (side == SIDE_LONG)) (InvMkt.sRaw (side == SIDE_LONG))
        (InvMkt.sAdl (side == SIDE_LONG)) rawClose true s = .ok () mid := by
      by_cases hsl : side = SIDE_LONG
      · simpa only [hsl, beq_self_eq_true, ↓reduceIte, InvMkt.sOi, InvMkt.sRaw, InvMkt.sAdl] using close
      · simpa only [beq_iff_eq, hsl, ↓reduceIte, InvMkt.sOi, InvMkt.sRaw, InvMkt.sAdl] using close
    obtain ⟨hC, hSt, hSide, hRL, hEq1, hZ1, hk⟩ :=
      closeSingleLegSide_wd_delta (side == SIDE_LONG) pf.vm (hSp.mono (by decide)) hRunC
    exact hDF (hk.room_after (hSp.mono (by decide))) tail
      (wd_delta_pack hC (hSt.trans (beq_iff_eq.mp winddown)) hSide hRL hEq1 hZ1)
  · obtain ⟨_, mid, run, h⟩ := (bind_ok_iff ..).mp h
    have hNW : (Market.read s m).status ≠ STATUS_WINDDOWN := fun e => hNotWd (beq_iff_eq.mpr e)
    obtain ⟨hD, hk⟩ := adlActive_delta pf.vm side rawClose (hSp.mono (by decide)) hNW run
    exact hDF (hk.room_after (hSp.mono (by decide))) h hD

end Percolator.Verify.TypedLiqSameMktMode0

#print axioms Percolator.Verify.TypedLiqSameMktMode0.mode0Phase_mkt_delta
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktMode0."
