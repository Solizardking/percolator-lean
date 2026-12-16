import Percolator.Verify.AbstractResolveDebtWitRun

/-! # Kernel-Checked Setup Transactions of the Bad-Debt Witness, third and fourth (Issues #158, #171)

Split from `AbstractResolveDebtWitRun` only so that the kernel runs build in parallel. -/

namespace Percolator.Verify.AbstractResolveDebtWitRunB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator
open Percolator.Verify.AbstractResolveDebtWitFix Percolator.Verify.AbstractResolveDebtWitRun
open Percolator.Verify.TypedDepositStep

/-- `DepositInsurance 2000` commits `c2` to `c3`. -/
theorem wRun3 : stepCheck wL2 wL3 (depM wMkt wInsAuth wTokIns) [wInsAuth] (depInsIx 2000)
    [dexP 2 0 0 0, mktP 0, [], tokP wInsAuth 5000, mintP, tokP wVlt 0, []] = true := by
  decide +kernel

/-- `InitPortfolio` of the winner commits `c3` to `c4`. -/
theorem wRun4 : stepCheck wL3 wL4 (initPflMetas wPflW wOwnerW) [wOwnerW] initPflIx
    [dexP 2 2000 0 2000, [.zeros 976], []] = true := by
  decide +kernel

end Percolator.Verify.AbstractResolveDebtWitRunB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitRunB."
