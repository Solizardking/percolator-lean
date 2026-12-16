import Percolator.Verify.AbstractResolveDebtRawDelta
import Percolator.Verify.AbstractResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-!
# Step-free helpers for the mode-1 liquidation debt leaf (Op 12) (Issue #171)

Four small algebra facts used by `AbstractResolveDebtLiqMode1.mode1_debt` (they are private in the
legacy `AbstractResolveDebtLiqMode1`).
-/
namespace Percolator.Verify.AbstractResolveDebtLiqMode1Aux
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId
open AbstractKernelInvPfl
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta

/-- A leg settled at the side `K` (as naturals) has `entryK = kSideOf`. -/
theorem kSide_eq_of_toNat {M : Market} {L : Leg} {sd : UInt8}
    (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT)
    (h : L.entryK.toNat = TypedChainComposition.kSideOf M sd) :
    L.entryK = Percolator.Core.Kernels.Specs.kSideOf M sd := by
  apply UInt64.toNat_inj.mp
  rw [h]
  rcases hSd with rfl | rfl
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf]
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf,
      show (SIDE_SHORT == SIDE_LONG) = false by decide]

/-- Equal leg reads give equal per-market leg lists. -/
theorem svm_eq_of_legs {mk : Pubkey} {p : Ptr} {s1 s2 : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j)) :
    svmPflLegs mk s2 p = svmPflLegs mk s1 p := by
  unfold svmPflLegs
  exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
    h (UInt64.ofNat j) (by
      have hj8 : j < 8 := List.mem_range.mp hj
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj8))

/-- Swap the first two blocks of a three-block append. -/
theorem perm_swap_app {α : Type} (a b c : List α) : (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c

/-- `MktDebtOk` ignores `activeLegs`. -/
theorem mktDebtOk_with_activeLegs {M : Market} {a : UInt64} {legs : List Leg} {u : Nat}
    (ok : MktDebtOk M legs u) : MktDebtOk { M with activeLegs := a } legs u := ok

end Percolator.Verify.AbstractResolveDebtLiqMode1Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqMode1Aux."
