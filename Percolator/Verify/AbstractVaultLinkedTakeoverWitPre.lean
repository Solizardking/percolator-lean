import Percolator.Verify.AbstractVaultLinkedTakeoverWitFrame
import Percolator.Verify.AbstractVaultLinkedTakeoverWitFix
import LeanSVM.Verify.Hygiene

/-!
Caller prefix of the linked `PercolatorVault` Op 4 witness, up to the liquidation syscall (Issue #176).

`pre_ok` and `st1_ok` are kernel runs of the handler prefix and of the liquidation CPI builder on the fixture
entry state `sT`, ending in the syscall state `sP1`. `sN1` is a kernel-cheap view of `sP1`: account memory is
read from the entry state (the prefix and the builder write only stack memory) and the three parts of the
CPI scratch buffer the syscall reads are snapshots. `sN1_eq` proves the view is `sP1`.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFix Percolator.Verify.AbstractVaultLinkedTakeoverWitCut
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFrame

/-- Arguments returned by the prefix: the account views, the account list at `12884901776`, a full takeover
    (`reqQty = 0`), no trailing accounts, market 7, gap 0, fee balance 0, victim raw size 1000000, bump 3. -/
def tArgs : TArgs := ([acc 0, acc 2, acc 3, acc 4, acc 5, acc 6, acc 7, acc 8, acc 9, acc 10, acc 11,
  12884901776, 0, 0, 0, 7, 0, 0, 1000000], 3)
def sA : SvmState := stepPost (takeoverPre ACC_MEM_LO sT)
theorem pre_ok : takeoverPre ACC_MEM_LO sT = .ok tArgs sA := of_stepOkVal (r := tArgs) (by decide +kernel)

def lBuf : Ptr := 12884899848
def lInfos : Ptr := 12884900288
def lSeeds : Ptr := 12884901760
/-- Caller state at the liquidation `sysInvokeSignedC`. -/
def sP1 : SvmState := stepPost (liqStage (acc 11) 12884901776 0 (AccountView.keyPtr (acc 0)) 3 0 0 sA)
theorem st1_ok : liqStage (acc 11) 12884901776 0 (AccountView.keyPtr (acc 0)) 3 0 0 sA =
    .ok (lBuf, lInfos, lSeeds) sP1 := of_stepOkVal (r := (lBuf, lInfos, lSeeds)) (by decide +kernel)
theorem p1_alloc : sP1.txDataAllocated = 0 := by decide +kernel
theorem p1_sp : sP1.stackSp = lBuf := by decide +kernel
theorem p1_handler :
    sP1.cpiHandler = calleeLinkedProgramCpiHandler pkCore (coreDispatchClock c0) defaultCpiHandler := by
  cpi_kernel_rfl

private theorem sT_sp : 256 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat := by decide +kernel
private theorem sA_sp : 1929 ≤ sA.stackSp.toNat ∧ sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by decide +kernel

theorem p1_above (x : Ptr) (hx : ¬ x.toNat < STACK_MEM_HI.toNat) : sP1.mem x = sT.mem x :=
  (above_of (liq_frame sA_sp.1 sA_sp.2 st1_ok) x hx).trans (above_of (pre_frame sT_sp.1 sT_sp.2 pre_ok) x hx)

/-- Snapshots of the instruction header and metas, the account infos, and the data and signer seeds. -/
def snaps1 : List MemRegion :=
  [snapRegion sP1.mem lBuf 184] ++ ([snapRegion sP1.mem (lBuf + 440) 504] ++ [snapRegion sP1.mem (lBuf + 1840) 88])
theorem snaps1_ok : regionsOk sP1.mem snaps1 = true :=
  regionsOk_append (regionsOk_snap sP1.mem lBuf 184)
    (regionsOk_append (regionsOk_snap sP1.mem (lBuf + 440) 504) (regionsOk_snap sP1.mem (lBuf + 1840) 88))
def sN1 : SvmState := over (hyb sP1 sT.mem) snaps1
theorem sN1_eq : sN1 = sP1 := by
  unfold sN1
  rw [hyb_eq p1_above]
  exact over_eq snaps1_ok

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitPre."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitPre
