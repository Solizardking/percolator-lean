import Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene
/-!
# Field effects of `closeSingleLegSide` for the debt tower, from the keystone (Issue #171)

`closeSingleLegSide_debt` has the same statement as the legacy
`AbstractResolveDebtDmp0.closeSingleLegSide_debt`. The field equations are read off the keystone
record `closedSide` (`closeSide_exact`, `closedSide_frame`) without stepping. The `OiLeRawMkt` part
still comes from `AbstractOiLeRawKernels.closeSingleLegSide_preserves_oiLeRaw`, which steps the kernel
(the keystone record leaves the new open interest existential, so it cannot supply that bound).
-/
namespace Percolator.Verify.AbstractResolveDebtLiqClose
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open AbstractOiLeRawBase AbstractOiLeRawKernels AbstractExactCoreSpecClearDeadLegPost

/-- Exact field-level behavior of `closeSingleLegSide` for debt accounting. -/
theorem closeSingleLegSide_debt {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t)
    (preOi : OiLeRawMkt (Market.read s m)) :
    OiLeRawMkt (Market.read t m) ∧
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).insFronted = (Market.read s m).insFronted ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s m).resolvedDen ∧
    (Market.read t m).rawBasisLong.toNat =
      (if long then (Market.read s m).rawBasisLong.toNat - raw.toNat else (Market.read s m).rawBasisLong.toNat) ∧
    (Market.read t m).rawBasisShort.toNat =
      (if long then (Market.read s m).rawBasisShort.toNat else (Market.read s m).rawBasisShort.toNat - raw.toNat) ∧
    (wd = false → (Market.read t m).oiLong = (Market.read s m).oiLong ∧
      (Market.read t m).oiShort = (Market.read s m).oiShort) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have hOi := closeSingleLegSide_preserves_oiLeRaw pf long raw wd room h preOi
  obtain ⟨oi, adl, -, read, hSub, hWd, -, -, -, legs⟩ := closeSide_exact pf long raw wd room h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := closedSide_frame long (Market.read s m) raw oi adl hSub
  rw [← read] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  exact ⟨hOi, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, hWd, legs⟩

end Percolator.Verify.AbstractResolveDebtLiqClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqClose."
