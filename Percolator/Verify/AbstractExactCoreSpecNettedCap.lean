import Percolator.Verify.AbstractExactCoreSpecNettedCall
import LeanSVM.Verify.Hygiene

/-!
# Exact value of the close cap `legCloseCapU64` read by the netting kernel

`tradeNettedCore` decides its netting from four `legCloseCapU64` results. `legCloseCapU64_exact` pins such
a result, from the successful run alone, as the pure `closeCapNat` of the slot `findLegLoop` returns, the
leg record at that slot and the market's side totals.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecNettedCap

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractExactCoreSpecNettedCall

/-- Open interest of market `M` on `side` (long iff `side = SIDE_LONG`). -/
def sideOi (M : Market) (side : UInt8) : UInt64 := if (side == SIDE_LONG) = true then M.oiLong else M.oiShort

/-- Raw basis of market `M` on `side` (long iff `side = SIDE_LONG`). -/
def sideRaw (M : Market) (side : UInt8) : UInt64 :=
  if (side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort

/-- Exact close cap of leg `L` found at `slot` against side totals `(oi, raw)`: zero if the slot is a
    miss, the leg is on another side or empty, or the side is empty, else
    `min oi (floor (rawBasis * oi / raw))`. -/
def closeCapNat (slot : UInt64) (L : Leg) (oi raw : UInt64) (side : UInt8) : Nat :=
  if slot ≥ MAX_LEGS then 0 else if (L.side != side) = true then 0 else if (L.rawBasis == 0) = true then 0
  else if (oi == 0 || raw == 0) = true then 0 else min (L.rawBasis.toNat * oi.toNat / raw.toNat) oi.toNat

theorem minW_toNat (a b : UInt64) : (minW a b).toNat = min a.toNat b.toNat := by
  unfold minW
  split
  · exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹a < b›))).symm
  · exact (Nat.min_eq_right (Nat.le_of_not_lt fun x => ‹¬ a < b› (UInt64.lt_iff_toNat_lt.mpr x))).symm

theorem cap_same {a oi : UInt64} (h : (oi == 0) = false) :
    (minW a oi).toNat = min (a.toNat * oi.toNat / oi.toNat) oi.toNat := by
  have hp : 0 < oi.toNat := Nat.pos_of_ne_zero fun e => by
    have z : oi = 0 := UInt64.toNat_inj.mp e
    rw [z] at h
    exact absurd h (by decide)
  rw [Nat.mul_div_cancel _ hp]
  exact minW_toNat a oi

variable {m p : Ptr} {mid r : UInt64} {side : UInt8} {s t : SvmState}

/-- A `legCloseCapU64` run from `s` together with its exact value: the result `r` is `closeCapNat` of the
    slot `findLegLoop` returns, the leg record at that slot and the market's side totals, all read at `s`. -/
structure CapRun (m p : Ptr) (mid : UInt64) (side : UInt8) (s : SvmState) (r : UInt64) (t : SvmState) :
    Prop where
  run : legCloseCapU64 m p mid side s = .ok r t
  val : ∃ slot, findLegLoop p mid 0 s = .ok slot s ∧
    r.toNat = closeCapNat slot (Leg.read s (legPtrAt p slot)) (sideOi (Market.read s m) side)
      (sideRaw (Market.read s m) side) side

/-- Exact refinement of `legCloseCapU64`: the result is `closeCapNat` of the pre-state records. -/
theorem legCloseCapU64_exact (room : StackRoom s 8) (run : legCloseCapU64 m p mid side s = .ok r t) :
    CapRun m p mid side s r t := by
  refine ⟨run, ?_⟩
  have eOi : s.readU64 (m + if (side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      sideOi (Market.read s m) side := by
    unfold sideOi
    split
    · rfl
    · rfl
  have eRaw : s.readU64 (m + if (side == SIDE_LONG) = true then Market.rawBasisLongOff
      else Market.rawBasisShortOff) = sideRaw (Market.read s m) side := by
    unfold sideRaw
    split
    · rfl
    · rfl
  unfold legCloseCapU64 at run
  obtain ⟨slot, s1, hf, h⟩ := (bind_ok_iff ..).mp run
  obtain ⟨e, -⟩ := findLegLoop_spec _ _ _ _ _ _ hf
  subst e
  refine ⟨slot, hf, ?_⟩
  unfold closeCapNat
  rw [← eOi, ← eRaw]
  rcases ite_run h with ⟨h1, h⟩ | ⟨h1, h⟩
  · cases h
    simp only [h1, ↓reduceIte]
    rfl
  simp only [h1, ↓reduceIte]
  dsimp only at h
  replace h := HandlerStepAuto.step_get (Leg.get_side_ok_iff _) h
  rcases ite_run h with ⟨h2, h⟩ | ⟨h2, h⟩
  · cases h
    simp only [h2, ↓reduceIte]
    rfl
  simp only [h2]
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rcases ite_run h with ⟨h3, h⟩ | ⟨h3, h⟩
  · cases h
    simp only [h3, ↓reduceIte]
    rfl
  simp only [h3]
  obtain ⟨oi, hoi, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨raw, hraw, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp hoi).1
  obtain rfl := ((loadU64_ok_iff ..).mp hraw).1
  rcases ite_run h with ⟨h4, h⟩ | ⟨h4, h⟩
  · cases h
    simp only [h4, ↓reduceIte]
    rfl
  simp only [h4]
  rcases ite_run h with ⟨h5, h⟩ | ⟨h5, h⟩
  · cases h
    rw [← beq_iff_eq.mp h5]
    exact cap_same (Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ h4)).1
  · obtain ⟨q, s2, hq, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, vq, -⟩ := mulDiv64_step room hq
    cases h
    exact (minW_toNat _ _).trans (congrArg (min · _) vq)

end Percolator.Verify.AbstractExactCoreSpecNettedCap

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecNettedCap."
