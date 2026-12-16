import Percolator.Verify.AbstractExactCoreSpecLiqLeg
import LeanSVM.Verify.Hygiene
/-!
# No-wrap side facts of the `mode = 1` raw-basis credit and debit (Issue #171)

`creditLegRaw_exact` and `debitLegRaw_exact` pin the post records of the two leg kernels. This leaf
re-walks them once more for the checked-arithmetic facts those theorems drop: the `activeLegs + 1`
no-wrap of a credit that opens a flat slot, and the `SyncLock` facts of the trailing margin sync (the
Nat values of the recomputed margins, the `LockFacts` conservation of `capital + totalLockedMm` and of
the leg lock under `lockRebal`, and the no-wrap `totalMm` / `totalIm` updates).
-/
namespace Percolator.Verify.AbstractExactCoreSpecMode1Leg
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecLiqLeg
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractKernelInvPfl

variable {d m p : Ptr} {i : UInt64} {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- Nat-level facts of the margin sync that follows a leg update to `L'` under market `M'`: the
    recomputed margins do not wrap, `lockRebal` conserves, and the header totals update without wrap. -/
def SyncLock (M' : Market) (H : PortfolioHeader) (L' : Leg) : Prop :=
  (marginOf L' M' M'.mmBps).toNat = newMarginNat L' M' M'.mmBps ∧
  (marginOf L' M' M'.imBps).toNat = newMarginNat L' M' M'.imBps ∧
  LockFacts L'.lockedMm (marginOf L' M' M'.mmBps) H.capital H.totalLockedMm ∧
  (L'.cachedMm.toNat ≤ H.totalMm.toNat → (syncH M' H L').totalMm.toNat + L'.cachedMm.toNat =
    H.totalMm.toNat + (marginOf L' M' M'.mmBps).toNat) ∧
  (L'.cachedIm.toNat ≤ H.totalIm.toNat → (syncH M' H L').totalIm.toNat + L'.cachedIm.toNat =
    H.totalIm.toNat + (marginOf L' M' M'.imBps).toNat)

/-- A successful `syncLegMargins` yields the `SyncLock` facts of its input records. -/
theorem syncLegMargins_lock (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p i curSlot s = .ok () s') : SyncLock M H L := by
  obtain ⟨newMm, newIm, hMm, hIm, -, lf, tm, ti, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp h
  obtain rfl := u64_eq_ofNat hMm
  obtain rfl := u64_eq_ofNat hIm
  exact ⟨hMm, hIm, lf, tm, ti⟩

/-- Checked-arithmetic facts of `creditLegRaw`: `activeLegs` no-wrap and the sync `LockFacts`. -/
theorem creditLegRaw_facts (pf : PFrame d m p) (hi : i.toNat < 8) (side : UInt8) (rawAdd curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd curSlot s = .ok () s') :
    (L.side = SIDE_FLAT → M.activeLegs.toNat + 1 < 2 ^ 64) ∧
    SyncLock (creditM M L) H (creditL M L side rawAdd) := by
  have f := pf.leg hi
  unfold creditLegRaw at h
  ctx_peel_step h
  by_cases hz : L.side = SIDE_FLAT
  · simp only [creditM, creditL, hz, beq_self_eq_true, ↓reduceIte] at h ⊢
    setL Leg.read_after_set_side
    have hsp := storeU8_sp hk
    replace h := SvmPeel.bind_loadU64_ok h
    rw [read_kSide c.rm] at h
    setL Leg.read_after_set_entryK
    have hsp := (storeU64_sp hk).trans hsp
    adX Market.read_after_add_activeLegs vm wM rm
    have legs := ro
    have hsp := (kAddU64AtErr_sp hk).trans hsp
    adX Leg.read_after_add_rawBasis vl wL rl
    have hsp := (kAddU64AtErr_sp hk).trans hsp
    exact ⟨fun _ => legs, syncLegMargins_lock pf hi curSlot c (hSp.of_sp_eq hsp) h⟩
  · simp only [creditM, creditL, hz, beq_iff_eq, ↓reduceIte] at h ⊢
    adX Leg.read_after_add_rawBasis vl wL rl
    have hsp := kAddU64AtErr_sp hk
    exact ⟨False.elim, syncLegMargins_lock pf hi curSlot c (hSp.of_sp_eq hsp) h⟩

/-- `LockFacts` of the margin sync inside `debitLegRaw`. -/
theorem debitLegRaw_lock (pf : PFrame d m p) (hi : i.toNat < 8) (rawSub curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () s') :
    SyncLock (debitM M L rawSub) H (debitL L rawSub) := by
  have f := pf.leg hi
  unfold debitLegRaw at h
  ctx_peel_step h
  setL Leg.read_after_set_rawBasis
  have hsp := storeU64_sp hk
  by_cases hz : L.rawBasis - rawSub = 0
  · simp only [debitM, debitL, hz, beq_self_eq_true, ↓reduceIte] at h ⊢
    setL Leg.read_after_set_side
    have hsp := (storeU8_sp hk).trans hsp
    sbM Market.read_after_sub_activeLegs
    have hsp := (kSubU64At_sp hk).trans hsp
    rw [hz] at c
    exact syncLegMargins_lock pf hi curSlot c (hSp.of_sp_eq hsp) h
  · simp only [debitM, debitL, hz, beq_iff_eq, ↓reduceIte] at h ⊢
    exact syncLegMargins_lock pf hi curSlot c (hSp.of_sp_eq hsp) h

end Percolator.Verify.AbstractExactCoreSpecMode1Leg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecMode1Leg."
