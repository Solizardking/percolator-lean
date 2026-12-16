import Percolator.Verify.AbstractOp23SettledSpMeta

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for reducing-close Core kernels
(`settleAndRefreshLeg`, `bilateralReduceCore`, `applyExecSpread`, `requirePortfolioIm`), all by `psm_auto`.
The private per-kernel lemmas are picked up by name and keep each proof small.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledSpMeta2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels
open Percolator.Verify.AbstractOp23SettledSpMeta

theorem spMeta_legRequireMarket_pub (lp mk err : UInt64) :
    PresSpMeta (Leg.require_market lp mk err) := by psm_auto

private theorem spMeta_syncLegMargins (m p sl cs : UInt64) :
    PresSpMeta (syncLegMargins m p sl cs) := by psm_auto

private theorem spMeta_realizeFrontedPnl (d m f pp rp tp ai : UInt64) :
    PresSpMeta (realizeFrontedPnl d m f pp rp tp ai) := by psm_auto

private theorem spMeta_realizeWinnerPnl (d m f pp : UInt64) :
    PresSpMeta (realizeWinnerPnl d m f pp) := by psm_auto

private theorem spMeta_settleFirewallLoss (d m p lp pp l : UInt64) (ab : Bool) :
    PresSpMeta (settleFirewallLoss d m p lp pp l ab) := by psm_auto

theorem spMeta_settleAndRefreshLeg_pub (d m p sl cs : UInt64) (ab : Bool) :
    PresSpMeta (settleAndRefreshLeg d m p sl cs ab) := by psm_auto

theorem spMeta_sideCapAndRedU64_pub (a b c d : UInt64) :
    PresSpMeta (sideCapAndRedU64 a b c d) := by psm_auto

theorem spMeta_bilateralReduceCore_pub (m pL pS sL sS q rL rS cs : UInt64) (ab : Bool) :
    PresSpMeta (bilateralReduceCore m pL pS sL sS q rL rS cs ab) := by psm_auto

theorem spMeta_applyExecSpread_pub (m pL pS q px : UInt64) (cl : Bool) :
    PresSpMeta (applyExecSpread m pL pS q px cl) := by psm_auto

private theorem spMeta_checkAllLegsFreshLoop (p fc cs idx : UInt64) (rl : Bool) :
    PresSpMeta (checkAllLegsFreshLoop p fc cs idx rl) := by
  fun_induction checkAllLegsFreshLoop p fc cs idx rl
  all_goals psm_auto

theorem spMeta_requirePortfolioIm (p fc cs : UInt64) : PresSpMeta (requirePortfolioIm p fc cs) := by
  psm_auto

end Percolator.Verify.AbstractOp23SettledSpMeta2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledSpMeta2."
