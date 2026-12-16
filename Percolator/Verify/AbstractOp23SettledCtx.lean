import Percolator.Verify.AbstractOp23SettledDeltas

/-!
`Ctx` write step for the `posPnl` store of `settleAndRefreshLeg` (re-export of the generic `Leg` setter lemma).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledCtx

open LeanSVM
open Percolator.Core.Kernels.Specs

theorem ctx_set_leg_pnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Leg.set_posPnl lp v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M H { L with posPnl := v } :=
  AbstractWindDownTrace.ctx_set_Leg_posPnl f c v

end Percolator.Verify.AbstractOp23SettledCtx

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledCtx."
