import Percolator.Verify.AbstractVaultQueueNiFixture
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene

/-! # Kernel-Replayed Op 3 (`WithdrawVault`) Queue Witness (Issue #171)

Replaces the hand-stepped symbolic replay of the concrete Op 3 fixture `vWdS0` by direct kernel
evaluation of compiled `PercolatorVault.dispatch` through `AbstractCpiWitnessKit.stepOkVal`. The
committed chain facts `vChainWd_facts` keep their statement verbatim. `vWdDispatch_ok` keeps the
successful run and both supply readbacks and no longer states the `MemStackOr` write footprint. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultQueueKernelWitness
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractVaultQueueNiFixture
open Percolator.Verify.AbstractCpiWitnessKit

/-- Serialized vault slot of the Op 3 fixture. -/
def wdVault : AccountView := accPtr ACC_MEM_LO (txAccSpecs vChain0 vWdMetas [vWdOwn]) 0

/-- Closed post-state of the compiled Op 3 run on `vWdS0`. -/
def wdPost : SvmState := stepPost (PercolatorVault.dispatch ACC_MEM_LO vWdS0)

/-- Compiled Op 3 succeeds on `vWdS0` and burns one share and one pending share in the vault slot. -/
theorem vWdDispatch_ok :
    ∃ postWd, PercolatorVault.dispatch ACC_MEM_LO vWdS0 = .ok () postWd ∧
      postWd.readU64 (AccountView.dataPtr wdVault + PvOff.totalShares) = 1501 ∧
      postWd.readU64 (AccountView.dataPtr wdVault + PvOff.totalPendingShares) = 501 :=
  ⟨wdPost, of_stepOkVal (r := ()) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- Committed Op 3 chain: supply `1502 → 1501`, pending supply `502 → 501`, and a real state change. -/
theorem vChainWd_facts :
    vaultTotalShares vChainWd vVaultKey = 1501 ∧
    vaultTotalPendingShares vChainWd vVaultKey = 501 ∧
    vChainWd ≠ vChain0 :=
  ⟨by decide +kernel, by decide +kernel, fun hEq =>
    absurd (congrArg (fun c => vaultTotalShares c vVaultKey) hEq) (by decide +kernel)⟩

end Percolator.Verify.AbstractVaultQueueKernelWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueKernelWitness."
