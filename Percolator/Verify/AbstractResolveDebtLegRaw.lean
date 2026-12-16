import Percolator.Verify.AbstractExactCoreSpecLegRaw
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.AbstractResolveDebtLegSlot
import LeanSVM.Verify.Hygiene
/-!
# Leg and market field effects of `creditLegRaw` / `debitLegRaw` (Issues #158, #171)

Projections of the exact Core specs `creditLegRaw_exact` / `debitLegRaw_exact`. No kernel stepping.
-/
namespace Percolator.Verify.AbstractResolveDebtLegRaw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecLegRaw
export Percolator.Verify.AbstractResolveDebtSlot (mktDebtOk_of_same_sums freeLegIfEmpty_debt)
export Percolator.Verify.AbstractResolveDebtLegSlot (findOrAllocLegSlot_debt)

/-- Credit touches only `activeLegs` on the market. -/
theorem creditQ_mkt (q : Quad) (side : UInt8) (rawAdd cs : UInt64) :
    ∃ a, (creditQ q side rawAdd cs).mkt = { q.mkt with activeLegs := a } := by
  unfold creditQ creditPre
  split
  · exact ⟨_, rfl⟩
  · exact ⟨q.mkt.activeLegs, rfl⟩

/-- The credited leg: identity kept, a flat slot takes the target side and the market's side index. -/
theorem creditQ_leg (q : Quad) (side : UInt8) (rawAdd cs : UInt64) :
    (creditQ q side rawAdd cs).leg.active = q.leg.active ∧ (creditQ q side rawAdd cs).leg.market = q.leg.market ∧
    (creditQ q side rawAdd cs).leg.marketId = q.leg.marketId ∧
    (creditQ q side rawAdd cs).leg.side = (if q.leg.side = SIDE_FLAT then side else q.leg.side) ∧
    (creditQ q side rawAdd cs).leg.entryK =
      (if q.leg.side = SIDE_FLAT then Specs.kSideOf q.mkt side else q.leg.entryK) ∧
    (creditQ q side rawAdd cs).leg.rawBasis = q.leg.rawBasis + rawAdd := by
  unfold creditQ creditPre
  split
  · rename_i hF
    have hF' : q.leg.side = SIDE_FLAT := eq_of_beq hF
    exact ⟨rfl, rfl, rfl, (ite_eq_left hF').symm ▸ rfl, (ite_eq_left hF').symm ▸ rfl, rfl⟩
  · rename_i hF
    have hF' : ¬ q.leg.side = SIDE_FLAT := fun e => hF (beq_iff_eq.mpr e)
    exact ⟨rfl, rfl, rfl, (ite_eq_right hF').symm ▸ rfl, (ite_eq_right hF').symm ▸ rfl, rfl⟩

/-- Debit touches only `activeLegs` on the market. -/
theorem debitQ_mkt (q : Quad) (rawSub cs : UInt64) :
    ∃ a, (debitQ q rawSub cs).mkt = { q.mkt with activeLegs := a } := by
  unfold debitQ debitPre
  split
  · exact ⟨_, rfl⟩
  · exact ⟨q.mkt.activeLegs, rfl⟩

/-- The debited leg: identity and `entryK` kept, an emptied slot goes flat. -/
theorem debitQ_leg (q : Quad) (rawSub cs : UInt64) :
    (debitQ q rawSub cs).leg.active = q.leg.active ∧ (debitQ q rawSub cs).leg.market = q.leg.market ∧
    (debitQ q rawSub cs).leg.marketId = q.leg.marketId ∧ (debitQ q rawSub cs).leg.entryK = q.leg.entryK ∧
    (debitQ q rawSub cs).leg.rawBasis = q.leg.rawBasis - rawSub ∧
    (debitQ q rawSub cs).leg.side = (if q.leg.rawBasis - rawSub = 0 then SIDE_FLAT else q.leg.side) := by
  unfold debitQ debitPre
  split
  · rename_i hZ
    have hZ' : q.leg.rawBasis - rawSub = 0 := eq_of_beq hZ
    exact ⟨rfl, rfl, rfl, rfl, rfl, (ite_eq_left hZ').symm ▸ rfl⟩
  · rename_i hZ
    have hZ' : ¬ q.leg.rawBasis - rawSub = 0 := fun e => hZ (beq_iff_eq.mpr e)
    exact ⟨rfl, rfl, rfl, rfl, rfl, (ite_eq_right hZ').symm ▸ rfl⟩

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
  obtain ⟨c, hnw, hOth⟩ := creditLegRaw_exact pf hi targetSide rawAdd curSlot rfl rfl rfl rfl room h
  have lg := creditQ_leg ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s (legPtrAt p i)⟩
    targetSide rawAdd curSlot
  obtain ⟨a, ha⟩ := creditQ_mkt ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p,
    Leg.read s (legPtrAt p i)⟩ targetSide rawAdd curSlot
  rw [c.rm, c.rl]
  exact ⟨⟨a, ha⟩, lg.1, lg.2.1, lg.2.2.1, lg.2.2.2.1, lg.2.2.2.2.1,
    (congrArg UInt64.toNat lg.2.2.2.2.2).trans (toNat_add_eq hnw), hOth⟩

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
  obtain ⟨c, hOth⟩ := debitLegRaw_exact pf hi rawSub curSlot rfl rfl rfl rfl room h
  have lg := debitQ_leg ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s (legPtrAt p i)⟩
    rawSub curSlot
  obtain ⟨a, ha⟩ := debitQ_mkt ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p,
    Leg.read s (legPtrAt p i)⟩ rawSub curSlot
  rw [c.rm, c.rl]
  exact ⟨⟨a, ha⟩, lg.1, lg.2.1, lg.2.2.1, lg.2.2.2.1,
    (congrArg UInt64.toNat lg.2.2.2.2.1).trans (toNat_sub_eq hLe), lg.2.2.2.2.2, hOth⟩

end Percolator.Verify.AbstractResolveDebtLegRaw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLegRaw."
