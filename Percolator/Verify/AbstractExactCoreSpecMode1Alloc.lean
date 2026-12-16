import Percolator.Verify.AbstractExactCoreSpecLiqClear
import Percolator.Verify.TypedLiqId
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of `findOrAllocLegSlot` (Issue #171)

`allocL` is the pure leg model of `findOrAllocLegSlot`: a slot that already holds the market is returned
untouched, and a fresh slot gets its eleven initialised fields (`bankruptMark` and `postOracle` keep their
stale bytes, the kernel does not write them). `findOrAllocLegSlot_exact` pins the returned slot to it and
re-exports the frame (`AllocatedSlot`: header, `Dex`, `Market`, other slots, stack pointer).
-/
namespace Percolator.Verify.AbstractExactCoreSpecMode1Alloc
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractKernelInvPfl

/-- Exact leg in the slot `findOrAllocLegSlot` returns: untouched when live, initialised when fresh. -/
def allocL (L : Leg) (mid : UInt64) (key : Pubkey) : Leg :=
  if L.active = 0 then
    { L with active := 1, side := SIDE_FLAT, marketId := mid, market := key, rawBasis := 0, entryK := K_ZERO,
             posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
  else L

/-- `findOrAllocLegSlot` refines `allocL` exactly on the returned slot, which then names the market. -/
theorem findOrAllocLegSlot_exact {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (disj : spansDisjoint key 32 p PflOff.size) (valid : key.toNat + 32 ≤ 2 ^ 64)
    (run : findOrAllocLegSlot p key mid s = .ok i t) :
    AllocatedSlot d m p i s t ∧
    Leg.read t (legPtrAt p i) = allocL (Leg.read s (legPtrAt p i)) mid (readPubkey s key) ∧
    (Leg.read t (legPtrAt p i)).marketId = mid ∧ (Leg.read t (legPtrAt p i)).market = readPubkey s key := by
  refine ⟨allocation_effect pf run, ?_⟩
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hs, result⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  split at rest
  · rename_i hit
    svm_peel_body rest
    subst i t
    have active := result.active hit
    have mid' : (Leg.read s (legPtrAt p found)).marketId = mid := by
      rcases result with ⟨_, _, hM, _⟩ | ⟨hEq, _⟩
      · exact hM.2
      · exact absurd (hEq ▸ hit) (by decide)
    exact ⟨(ite_eq_right active).symm, mid', hkey⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hs, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    have dj := legMarket_disj pf hi disj
    have mem3 : memEqOutside s₃.mem s.mem (inSpan (legPtrAt p empty) Leg.size) := by
      svm_frame_close
    have rk : readPubkey s₃ key = readPubkey s key := readPubkey_eq_of_memEqRange valid fun x hx =>
      mem3 x fun hw => not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hx
        (legLayout.elemSpan_sub_totalSpan pf.vp hi ((legLayout_ptr p empty).symm ▸ hw))
    have r1 := (Leg.read_after_set_active _ _ _ _ vl ((storeU8_ok_iff ..).mpr hs₁)).1
    have r2 := (Leg.read_after_set_side _ _ _ _ vl ((storeU8_ok_iff ..).mpr hs₂)).1
    have r3 := (Leg.read_after_set_marketId _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₃)).1
    have r4 := (Leg.read_after_copy_market _ _ _ _ vl dj valid hcopy).1
    have r5 := (Leg.read_after_set_rawBasis _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₅)).1
    have r6 := (Leg.read_after_set_entryK _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₆)).1
    have r7 := (Leg.read_after_set_posPnl _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₇)).1
    have r8 := (Leg.read_after_set_cachedMm _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₈)).1
    have r9 := (Leg.read_after_set_cachedIm _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₉)).1
    have r10 := (Leg.read_after_set_lastRefreshSlot _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₁₀)).1
    have r11 := (Leg.read_after_set_lockedMm _ _ _ _ vl ((storeU64_ok_iff ..).mpr hs₁₁)).1
    rw [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, rk, allocL, ite_eq_left (unused hi)]
    exact ⟨rfl, rfl, rfl⟩

end Percolator.Verify.AbstractExactCoreSpecMode1Alloc

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecMode1Alloc."
