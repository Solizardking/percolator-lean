import Percolator.Verify.TypedResolveDebtLegKernels0
import Percolator.Verify.TypedResolveDebtLegOps
import Percolator.Verify.AbstractOiLeRawKernels
import Percolator.Verify.TypedKernelInvPfl
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtLegKernels` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtLegKernels
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open AbstractOiLeRawBase AbstractOiLeRawKernels
open Percolator.Verify.TypedResolveDebtLegKernels0
export Percolator.Verify.TypedResolveDebtLegKernels0 (mktDebtOk_of_same_sums freeLegIfEmpty_debt
  findOrAllocLegSlot_debt)
/-- Exact leg and market field effects of `creditLegRaw`. -/
theorem creditLegRaw_debt {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (targetSide : UInt8) (rawAdd curSlot : UInt64) {s t : SvmState} (room : StackRoom s 40)
    (h : creditLegRaw m p i targetSide rawAdd curSlot s = .ok () t) :
    (∃ a, Market.read t m = { Market.read s m with activeLegs := a }) ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).side =
      (if (Leg.read s (legPtrAt p i)).side = SIDE_FLAT then targetSide else (Leg.read s (legPtrAt p i)).side) ∧
    (Leg.read t (legPtrAt p i)).entryK =
      (if (Leg.read s (legPtrAt p i)).side = SIDE_FLAT then
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) targetSide
      else (Leg.read s (legPtrAt p i)).entryK) ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat = (Leg.read s (legPtrAt p i)).rawBasis.toNat + rawAdd.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold creditLegRaw at h
  ctx_peel h
  by_cases hFl : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = true
  · simp only [hFl, ↓reduceIte] at h
    have hF : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT := eq_of_beq hFl
    ctx_peel_step h
    have hRmPre : Market.read _ m = Market.read s m := c.rm
    cases hTS : (targetSide == SIDE_LONG)
    all_goals
      simp only [hTS, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      obtain ⟨_, _, _, _, fin, -⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_side, Leg.set_entryK, Market.add_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → TypedKernelInvPfl.addU64AtErr_sp])) h
      have c := c.trans fin
      refine ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl, ite_eq_left hF], ?_, ?_,
        fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
      · rw [c.rl, ite_eq_left hF]
        simp only [Percolator.Core.Kernels.Specs.kSideOf, hTS, Bool.false_eq_true, ↓reduceIte]
        try exact congrArg Market.kLong hRmPre
        try exact congrArg Market.kShort hRmPre
      · rw [c.rl]
        exact u64_add_toNat (by assumption)
  · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at h
    have hF : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT := fun e => hFl (beq_iff_eq.mpr e)
    ctx_peel h
    obtain ⟨_, _, _, _, fin, -⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis] at *
        grind only [→ TypedKernelInvPfl.addU64AtErr_sp])) h
    have c := c.trans fin
    refine ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl, ite_eq_right hF],
      by rw [c.rl, ite_eq_right hF], ?_, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
    rw [c.rl]
    exact u64_add_toNat (by assumption)

/-- Exact leg and market field effects of `debitLegRaw`. -/
theorem debitLegRaw_debt {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub curSlot : UInt64) {s t : SvmState} (room : StackRoom s 40)
    (hLe : rawSub.toNat ≤ (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    (∃ a, Market.read t m = { Market.read s m with activeLegs := a }) ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat = (Leg.read s (legPtrAt p i)).rawBasis.toNat - rawSub.toNat ∧
    (Leg.read t (legPtrAt p i)).side =
      (if (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 then SIDE_FLAT
       else (Leg.read s (legPtrAt p i)).side) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold debitLegRaw at h
  ctx_peel h
  by_cases hZ : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub == 0) = true
  · simp only [hZ, ↓reduceIte] at h
    have hZ' : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 := eq_of_beq hZ
    ctx_peel h
    obtain ⟨_, _, _, _, fin, -⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → TypedKernelInvPfl.subU64At_sp])) h
    have c := c.trans fin
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl],
      by rw [c.rl, u64_sub_toNat hLe], by rw [c.rl, ite_eq_left hZ'],
      fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
    have hZ' : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := fun e => hZ (beq_iff_eq.mpr e)
    obtain ⟨_, _, _, _, fin, -⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis] at *
        grind only [→ storeU64_sp])) h
    have c := c.trans fin
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl],
      by rw [c.rl, u64_sub_toNat hLe], by rw [c.rl, ite_eq_right hZ'],
      fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩

#print axioms freeLegIfEmpty_debt
#print axioms findOrAllocLegSlot_debt
#print axioms creditLegRaw_debt
#print axioms debitLegRaw_debt

end Percolator.Verify.TypedResolveDebtLegKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtLegKernels."
