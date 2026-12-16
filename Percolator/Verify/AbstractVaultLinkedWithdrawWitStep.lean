import Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi
import LeanSVM.Verify.Hygiene

/-!
Kernel checks of the linked CPI step of the `PercolatorVault` Op 3 witness (Issue #176).

Slot regions of the caller state `sPreW` and of the callee post-state `cuW` are checked in pieces that fit
one kernel declaration each, then the marshal and writeback checks run on the overlaid states. `cpiW_bundle`
is the resulting `CpiStepBundle` under the clock-carrying callee `coreDispatchClock cw`, and `postMemW` the
exact caller memory after the CPI.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawWitStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractVaultDepositPre (percKey)
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultLinkedWithdrawFixture
open Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi

private theorem split3 {m : Ptr → UInt8} {rs : List MemRegion} (h1 : regionsOk m (rs.take 1) = true)
    (h2 : regionsOk m ((rs.drop 1).take 1) = true) (h3 : regionsOk m ((rs.drop 1).drop 1) = true) :
    regionsOk m rs = true := by
  have h := regionsOk_append h1 (regionsOk_append h2 h3)
  rwa [List.take_append_drop, List.take_append_drop] at h

private theorem cuA : regionsOk cuW.mem ((slotRegions cSpecs cPostDpairs).take 1) = true := by decide +kernel
private theorem cuB : regionsOk cuW.mem (((slotRegions cSpecs cPostDpairs).drop 1).take 1) = true := by
  decide +kernel
private theorem cuC : regionsOk cuW.mem (((slotRegions cSpecs cPostDpairs).drop 1).drop 1) = true := by
  decide +kernel
theorem coreW_regions : regionsOk cuW.mem (slotRegions cSpecs cPostDpairs) = true := split3 cuA cuB cuC

private theorem preA : regionsOk sPreW.mem ((slotRegions specs postPreDpairs).take 5) = true := by decide +kernel
private theorem preB : regionsOk sPreW.mem ((slotRegions specs postPreDpairs).drop 5) = true := by decide +kernel
def preRegionsW : List MemRegion := [snapRegion sPreW.mem wBuf 1208] ++ slotRegions specs postPreDpairs
theorem sPreW_regions : regionsOk sPreW.mem preRegionsW = true := by
  refine regionsOk_append (regionsOk_snap sPreW.mem wBuf 1208) ?_
  have h := regionsOk_append preA preB
  rwa [List.take_append_drop] at h

def sPreN : SvmState := over sPreW preRegionsW
def cuN : SvmState := over cuW (slotRegions cSpecs cPostDpairs)
private theorem sPreW_marshal :
    cpiMarshalChecks percKey sPreN wBuf wInfos 7 wSeeds 1 cSpecs cDpairs cIx = true := by
  decide +kernel
private theorem sPreW_writeback :
    cpiWritebackChecks sPreN cuN (cpiInv sPreN wBuf wInfos 7 wSeeds 1) cSpecs = true := by
  decide +kernel

theorem cpiW_bundle :
    CpiStepBundle percKey (coreDispatchClock cw) defaultCpiHandler sPreW cuW wBuf wInfos 7 wSeeds 1 cSpecs cDpairs
      cIx where
  handler := sPreW_handler
  marshal := by
    have hM := sPreW_marshal
    unfold sPreN at hM
    rwa [over_eq sPreW_regions] at hM
  run := by
    rw [sPreW_alloc]
    exact coreW_ok
  diff := by
    rw [sPreW_alloc]
    exact coreW_diff
  writeback := by
    have hW := sPreW_writeback
    unfold sPreN cuN at hW
    rwa [over_eq sPreW_regions, over_eq coreW_regions] at hW

def postMemW : Ptr → UInt8 := cpiPostMem sPreN cuN (cpiInv sPreN wBuf wInfos 7 wSeeds 1) cSpecs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawWitStep."
end Percolator.Verify.AbstractVaultLinkedWithdrawWitStep
