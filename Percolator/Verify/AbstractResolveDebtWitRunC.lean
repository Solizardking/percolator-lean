import Percolator.Verify.AbstractResolveDebtWitRun

/-! # Kernel-Checked Setup Transactions of the Bad-Debt Witness, fifth and sixth (Issues #158, #171)

Split from `AbstractResolveDebtWitRun` only so that the kernel runs build in parallel. -/

namespace Percolator.Verify.AbstractResolveDebtWitRunC

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator
open Percolator.Verify.AbstractResolveDebtWitFix Percolator.Verify.AbstractResolveDebtWitRun
open Percolator.Verify.TypedDepositStep

/-- `InitPortfolio` of the loser commits `c4` to `c5`. -/
theorem wRun5 : stepCheck wL4 wL5 (initPflMetas wPflL wOwnerL) [wOwnerL] initPflIx
    [dexP 2 2000 0 2000, [.zeros 976], []] = true := by
  decide +kernel

/-- `DepositCollateral 800` to the winner commits `c5` to `c6`. -/
theorem wRun6 : stepCheck wL5 wL6 (depM wPflW wOwnerW wTokW) [wOwnerW] (depositIx 800)
    [dexP 2 2000 0 2000, pflP wOwnerW 0, [], tokP wOwnerW 5000, mintP, tokP wVlt 2000, []] = true := by
  decide +kernel

end Percolator.Verify.AbstractResolveDebtWitRunC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitRunC."
