import Percolator.Verify.AbstractResolveDebtBase
import Percolator.Verify.TypedDustRouting
import LeanSVM.Verify.Hygiene
/-! Field effects of the resolved-dust sweep stages (Issues #158, #171). Pure record algebra. -/
namespace Percolator.Verify.AbstractResolveDebtDust
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase

/-- Field effects of the dust-routing stage behind `stageResidual_fields`. -/
theorem stageResidual_fields (a c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageResidual a c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageResidual a c D M).2.status = M.status ∧
    (TypedDustRouting.stageResidual a c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageResidual
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Field effects of the dust-routing stage behind `stageOrphanIns_fields`. -/
theorem stageOrphanIns_fields (a c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanIns a c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageOrphanIns a c D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanIns a c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageOrphanIns
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Field effects of the dust-routing stage behind `stageOrphanBuf_fields`. -/
theorem stageOrphanBuf_fields (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanBuf a b c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageOrphanBuf
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Field effects of the dust-routing stage behind `dustSweep_fields`. -/
theorem dustSweep_fields (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.totalPosPnl = m.totalPosPnl ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.status = m.status ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedDen = m.resolvedDen := by
  unfold TypedDustRouting.dustSweepSpec
  have h1 := stageResidual_fields a c dex m
  have h2 := stageOrphanIns_fields a c (TypedDustRouting.stageResidual a c dex m).1
    (TypedDustRouting.stageResidual a c dex m).2
  have h3 := stageOrphanBuf_fields a b c
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).1
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).2
  exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.1.trans (h2.2.1.trans h1.2.1),
    h3.2.2.trans (h2.2.2.trans h1.2.2)⟩

end Percolator.Verify.AbstractResolveDebtDust

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtDust."
