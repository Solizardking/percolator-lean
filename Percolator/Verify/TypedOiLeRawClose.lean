import Percolator.Verify.TypedOiLeRawBase
import LeanSVM.Verify.Hygiene

/-!
# `closeSingleLegSide` Preserves `OiLeRawMkt` (Issue #135)

Proves that `Core.Kernels.closeSingleLegSide` preserves `OiLeRawMkt` (`oiLong <= rawBasisLong`
and `oiShort <= rawBasisShort`) on both long and short sides, in both active (`oi == 0`)
and wind-down (`oi' = oi - floor(rawB * oi / r)`) modes.
-/

namespace Percolator.Verify.TypedOiLeRawClose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedTradeWire1 TypedOiLeRawBase
open SymExec

private theorem same_mkt {m : Ptr} (vm : SpanValid m Market.size) {u v : SvmState}
    (fr : SymExec.SymFrame (fun _ => False) u v) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    Market.read v m = Market.read u m :=
  Market.read_eq_of_memStackOr vm (fr.to_memStackOr hi) fun _ _ => id

private theorem cap_read {rawB oi raw a : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : legCloseCap rawB oi raw s = .ok a t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧
      a.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) ∧
      ∀ m, SpanValid m Market.size → Market.read t m = Market.read s m := by
  have room : StackRoom s 8 := ⟨lo, hi⟩
  have hSp := legCloseCap_spec room run
  have hFr : SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
    svm_symexec +split run using [legCloseCap]
    all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
  exact ⟨hFr.1, hFr.2, hSp.1, fun _ vm => Market.read_eq_of_memStackOr vm (hFr.1.to_memStackOr hi) fun _ _ => id⟩

private theorem active_dust_oi_le_raw {rawB oi r cap : UInt64}
    (hle : oi.toNat ≤ r.toNat) (hfit : rawB.toNat ≤ r.toNat)
    (hcap : cap.toNat = if r = 0 then 0 else if oi ≥ r then rawB.toNat else rawB.toNat * oi.toNat / r.toNat)
    (hor : oi = 0 ∨ cap = 0) :
    oi.toNat ≤ (r - rawB).toNat := by
  rw [u64_sub_toNat hfit]
  rcases hor with h0 | hC
  · rw [h0, UInt64.toNat_zero]
    exact Nat.zero_le _
  · rw [hC, UInt64.toNat_zero] at hcap
    by_cases hzOi : oi.toNat = 0
    · omega
    · have hOiPos : 0 < oi.toNat := Nat.pos_of_ne_zero hzOi
      have hRawPos : 0 < r.toNat := Nat.lt_of_lt_of_le hOiPos hle
      have hRawNe : r ≠ 0 := fun e => by simp [e] at hRawPos
      simp only [hRawNe, ↓reduceIte] at hcap
      by_cases hGe : oi ≥ r
      · simp only [hGe, ↓reduceIte] at hcap
        rw [← hcap]
        omega
      · simp only [hGe, ↓reduceIte] at hcap
        have hMulLt : rawB.toNat * oi.toNat < r.toNat := by
          by_cases hLt : rawB.toNat * oi.toNat < r.toNat
          · exact hLt
          · have := Nat.div_pos (Nat.le_of_not_lt hLt) hRawPos
            omega
        by_cases hRb : rawB.toNat = 0
        · omega
        · have hRbPos : 0 < rawB.toNat := Nat.pos_of_ne_zero hRb
          obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hRbPos)
          obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hOiPos)
          have hProd : rawB.toNat + oi.toNat ≤ rawB.toNat * oi.toNat + 1 := by
            rw [ha', hb']
            simp only [Nat.succ_mul, Nat.mul_succ]
            omega
          omega

private theorem adl_read {oi raw a : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : deriveAdlU64 oi raw s = .ok a t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧ a ≤ ADL_ONE ∧
      ∀ m, SpanValid m Market.size → Market.read t m = Market.read s m :=
  let ⟨f, step, bound⟩ := deriveAdl_frame lo hi run
  ⟨f, step, bound, fun _ vm => Market.read_eq_of_memStackOr vm (f.to_memStackOr hi) fun _ _ => id⟩

/-- Kernel preservation of `OiLeRawMkt` across `closeSingleLegSide` (both active and wind-down). -/
theorem closeSingleLegSide_preserves_oiLeRaw {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t)
    (pre : OiLeRawMkt (Market.read s m)) : OiLeRawMkt (Market.read t m) := by
  have lo := room.1
  have hi := room.2
  have vm := pf.vm
  cases long
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    svm_symexec +split h using [closeSingleLegSide, cap_read, adl_read]
    all_goals
      try have mulRead := same_mkt vm (SymExec.SymFrame.of_mulDiv64 (by omega) hmulDiv) hi
      simp only [*, Market.set_adlShort_read m _ vm rfl, Market.set_rawBasisShort_read m _ vm rfl,
        Market.set_oiShort_read m _ vm rfl, Market.set_adlLong_read m _ vm rfl,
        Market.set_rawBasisLong_read m _ vm rfl, Market.set_oiLong_read m _ vm rfl]
      unfold OiLeRawMkt at pre ⊢
      dsimp only [Market.read] at pre ⊢
  · exact ⟨pre.1, active_dust_oi_le_raw pre.2 (by omega) (by assumption) (by assumption)⟩
  · refine ⟨pre.1, ?_⟩
    have hfit : raw.toNat ≤ (s.readU64 (m + Market.rawBasisShortOff)).toNat := by omega
    have hz : s.readU64 (m + Market.oiShortOff) = 0 ∨ s.readU64 (m + Market.rawBasisShortOff) = 0 := by
      assumption
    rw [u64_sub_toNat hfit, UInt64.sub_zero]
    rcases hz with h1 | h1
    · rw [h1, UInt64.toNat_zero]
      omega
    · rw [h1, UInt64.toNat_zero] at pre hfit ⊢
      omega
  · exact ⟨pre.1, by simp only [UInt64.sub_self, UInt64.toNat_zero, Nat.zero_le]⟩
  · refine ⟨pre.1, ?_⟩
    have hfit : raw.toNat ≤ (s.readU64 (m + Market.rawBasisShortOff)).toNat := by omega
    have hredLe : a.toNat ≤ (s.readU64 (m + Market.oiShortOff)).toNat := by omega
    obtain ⟨hrPos, haEq, _⟩ := mulDiv64_step (room.mono (by decide)) hmulDiv
    rw [u64_sub_toNat hfit, u64_sub_toNat hredLe, haEq]
    by_cases h1 : (s.readU64 (m + Market.oiShortOff)).toNat = 0
    · omega
    · by_cases h2 : raw.toNat = (s.readU64 (m + Market.rawBasisShortOff)).toNat
      · rw [h2, Nat.mul_div_right _ hrPos]
        omega
      · have hw := wd_oi_sub_le_raw_sub pre.2 hfit
        have hnz : ¬ ((s.readU64 (m + Market.oiShortOff)).toNat = 0 ∨
            (s.readU64 (m + Market.rawBasisShortOff)).toNat = 0) := by omega
        simp only [hnz, h2, ↓reduceIte] at hw
        exact hw
  · exact ⟨active_dust_oi_le_raw pre.1 (by omega) (by assumption) (by assumption), pre.2⟩
  · refine ⟨?_, pre.2⟩
    have hfit : raw.toNat ≤ (s.readU64 (m + Market.rawBasisLongOff)).toNat := by omega
    have hz : s.readU64 (m + Market.oiLongOff) = 0 ∨ s.readU64 (m + Market.rawBasisLongOff) = 0 := by
      assumption
    rw [u64_sub_toNat hfit, UInt64.sub_zero]
    rcases hz with h1 | h1
    · rw [h1, UInt64.toNat_zero]
      omega
    · rw [h1, UInt64.toNat_zero] at pre hfit ⊢
      omega
  · exact ⟨by simp only [UInt64.sub_self, UInt64.toNat_zero, Nat.zero_le], pre.2⟩
  · refine ⟨?_, pre.2⟩
    have hfit : raw.toNat ≤ (s.readU64 (m + Market.rawBasisLongOff)).toNat := by omega
    have hredLe : a.toNat ≤ (s.readU64 (m + Market.oiLongOff)).toNat := by omega
    obtain ⟨hrPos, haEq, _⟩ := mulDiv64_step (room.mono (by decide)) hmulDiv
    rw [u64_sub_toNat hfit, u64_sub_toNat hredLe, haEq]
    by_cases h1 : (s.readU64 (m + Market.oiLongOff)).toNat = 0
    · omega
    · by_cases h2 : raw.toNat = (s.readU64 (m + Market.rawBasisLongOff)).toNat
      · rw [h2, Nat.mul_div_right _ hrPos]
        omega
      · have hw := wd_oi_sub_le_raw_sub pre.1 hfit
        have hnz : ¬ ((s.readU64 (m + Market.oiLongOff)).toNat = 0 ∨
            (s.readU64 (m + Market.rawBasisLongOff)).toNat = 0) := by omega
        simp only [hnz, h2, ↓reduceIte] at hw
        exact hw

#print axioms closeSingleLegSide_preserves_oiLeRaw

end Percolator.Verify.TypedOiLeRawClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawClose."
