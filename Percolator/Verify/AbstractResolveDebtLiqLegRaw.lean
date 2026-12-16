import Percolator.Verify.AbstractExactCoreSpecLegRaw
import Percolator.Verify.AbstractResolveDebtBase
import LeanSVM.Verify.Hygiene
/-!
# Field effects of `creditLegRaw` / `debitLegRaw` for the debt tower, from the keystone (Issue #171)

`creditLegRaw_debt` and `debitLegRaw_debt` have the same statements as the legacy
`AbstractResolveDebtLegRaw` theorems, but they do not step the kernels: they project the exact
post-state models `creditQ` / `debitQ` of `AbstractExactCoreSpecLegRaw`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqLegRaw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecLegRaw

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
  obtain ⟨c, noWrap, oth⟩ := creditLegRaw_exact pf hi targetSide rawAdd curSlot rfl rfl rfl rfl room h
  by_cases hFl : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = true
  · have hF : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT := eq_of_beq hFl
    simp only [creditQ, creditPre, hFl, ↓reduceIte, syncQ] at c
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl, ite_eq_left hF],
      by rw [c.rl, ite_eq_left hF], by rw [c.rl]
                                       exact u64_add_toNat noWrap, oth⟩
  · have hF : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT := fun e => hFl (beq_iff_eq.mpr e)
    simp only [creditQ, creditPre, hFl, Bool.false_eq_true, ↓reduceIte, syncQ] at c
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl, ite_eq_right hF],
      by rw [c.rl, ite_eq_right hF], by rw [c.rl]
                                        exact u64_add_toNat noWrap, oth⟩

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
  obtain ⟨c, oth⟩ := debitLegRaw_exact pf hi rawSub curSlot rfl rfl rfl rfl room h
  by_cases hZ : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub == 0) = true
  · have hZ' : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 := eq_of_beq hZ
    simp only [debitQ, debitPre, hZ, ↓reduceIte, syncQ] at c
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl],
      by rw [c.rl, u64_sub_toNat hLe], by rw [c.rl, ite_eq_left hZ'], oth⟩
  · have hZ' : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := fun e => hZ (beq_iff_eq.mpr e)
    simp only [debitQ, debitPre, hZ, Bool.false_eq_true, ↓reduceIte, syncQ] at c
    exact ⟨⟨_, c.rm⟩, by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl],
      by rw [c.rl, u64_sub_toNat hLe], by rw [c.rl, ite_eq_right hZ'], oth⟩

end Percolator.Verify.AbstractResolveDebtLiqLegRaw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqLegRaw."
