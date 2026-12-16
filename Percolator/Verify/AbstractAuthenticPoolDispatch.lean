import Percolator.Verify.AbstractAuthenticPoolRun
import LeanSVM.Verify.Hygiene
/-! # Funded-Boundary Deposit: Linked Dispatch (`wit_dispatch_ok`, Issue #133)

Glues the caller prefix and the Core callee run of `AbstractAuthenticPoolRun` into one `LinkedCpiTx` and reads
the five post-CPI balances and data lengths off the exact post-memory `cpiPostMem`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractAuthenticPoolDispatch
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.AgaveAuto AccountView
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCpiTx
open Percolator.Verify.AbstractAuthenticPoolSetup Percolator.Verify.AbstractAuthenticPoolRun

private def witN : SvmState := over witPre witRegions
private def witUN : SvmState := over witU (slotRegions witCoreSpecs (witCoreDpairs 4100 600 600 900))
private theorem wit_marshal : cpiMarshalChecks concreteTypedWorld.progId witN witBuf witInfos 7 0 0 witCoreSpecs
    (witCoreDpairs 4000 500 500 1000) witCoreIx = true := by decide +kernel
private theorem wit_writeback :
    cpiWritebackChecks witN witUN (cpiInv witN witBuf witInfos 7 0 0) witCoreSpecs = true := by decide +kernel
private theorem wit_bundle : CpiStepBundle concreteTypedWorld.progId Core.dispatch defaultCpiHandler witPre witU
    witBuf witInfos 7 0 0 witCoreSpecs (witCoreDpairs 4000 500 500 1000) witCoreIx where
  handler := wit_pre_handler
  marshal := of_over (P := fun s => cpiMarshalChecks concreteTypedWorld.progId s witBuf witInfos 7 0 0 witCoreSpecs
    (witCoreDpairs 4000 500 500 1000) witCoreIx = true) wit_regions wit_marshal
  run := wit_pre_alloc ▸ witCore_ok
  diff := wit_pre_alloc ▸ witCore_diff
  writeback := of_over (P := fun s => cpiWritebackChecks s witU (cpiInv s witBuf witInfos 7 0 0) witCoreSpecs = true)
    wit_regions (of_over (P := fun u => cpiWritebackChecks witN u (cpiInv witN witBuf witInfos 7 0 0) witCoreSpecs =
      true) witCore_regions wit_writeback)

/-- The five balances of the deposit and their accounts' data lengths, read from a caller memory image. -/
def WitReads (mem : Ptr → UInt8) : Prop :=
  memReadU64 mem (dataPtr (witA 3) + Dex.vaultBalanceOff) = 4100 ∧ memReadU64 mem (dataPtr (witA 7) + 64) = 4100 ∧
  memReadU64 mem (dataPtr (witA 5) + 64) = 900 ∧ memReadU64 mem (dataPtr (witA 4) + Market.insuranceOff) = 600 ∧
  memReadU64 mem (dataPtr (witA 0) + InsPoolOff.totalShares) = 600 ∧
  memReadU64 mem (witA 3 + ABI.accDataLenOffset) = 136 ∧ memReadU64 mem (witA 7 + ABI.accDataLenOffset) = 165 ∧
  memReadU64 mem (witA 5 + ABI.accDataLenOffset) = 165 ∧ memReadU64 mem (witA 4 + ABI.accDataLenOffset) = 464 ∧
  memReadU64 mem (witA 0 + ABI.accDataLenOffset) = 168
instance (mem : Ptr → UInt8) : Decidable (WitReads mem) := by
  unfold WitReads
  infer_instance
private theorem wit_reads :
    WitReads (cpiPostMem witN witUN (cpiInv witN witBuf witInfos 7 0 0) witCoreSpecs) := by decide +kernel

theorem wit_dispatch_ok :
    ∃ post : SvmState,
      InsuranceModule.dispatch ACC_MEM_LO witInitState = .ok () post ∧
      post.readU64 (dataPtr (witA 3) + Dex.vaultBalanceOff) = 4100 ∧
      post.readU64 (dataPtr (witA 7) + 64) = 4100 ∧
      post.readU64 (dataPtr (witA 5) + 64) = 900 ∧
      post.readU64 (dataPtr (witA 4) + Market.insuranceOff) = 600 ∧
      post.readU64 (dataPtr (witA 0) + InsPoolOff.totalShares) = 600 ∧
      post.readU64 (witA 3 + ABI.accDataLenOffset) = 136 ∧
      post.readU64 (witA 7 + ABI.accDataLenOffset) = 165 ∧
      post.readU64 (witA 5 + ABI.accDataLenOffset) = 165 ∧
      post.readU64 (witA 4 + ABI.accDataLenOffset) = 464 ∧
      post.readU64 (witA 0 + ABI.accDataLenOffset) = 168 := by
  have hRd : witInitState.readU8 (afterAccsPtr ACC_MEM_LO witSpecs + 8 + 0) = 1 ∧
      witInitState.readU64 (witA 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      witInitState.readU8 (dataPtr (witA 0) + InsPoolOff.poolKind) = 0 := by
    rw [wit_fast_eq]
    decide +kernel
  have hOp : InsuranceModule.dispatch ACC_MEM_LO witInitState = handleDepositK 0 ACC_MEM_LO witInitState :=
    linked_dispatch_eq_depositK (coreId := concreteTypedWorld.progId) (c := witChain0) (modId := witModId)
      (hCpi := witCpi) witBounds witSpecs_eq (by decide) (by decide) hRd
  rw [wit_fast_eq] at hOp ⊢
  obtain ⟨post, hRun, hMem⟩ := (deposit_linkedCpiTx hOp wit_pre_ok wit_bundle).run
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
    of_over (P := fun s => WitReads (cpiPostMem s witU (cpiInv s witBuf witInfos 7 0 0) witCoreSpecs)) wit_regions
      (of_over (P := fun u => WitReads (cpiPostMem witN u (cpiInv witN witBuf witInfos 7 0 0) witCoreSpecs))
        witCore_regions wit_reads)
  have hR := readU64_of_mem hMem
  exact ⟨post, hRun, (hR _).trans r0, (hR _).trans r1, (hR _).trans r2, (hR _).trans r3, (hR _).trans r4,
    (hR _).trans r5, (hR _).trans r6, (hR _).trans r7, (hR _).trans r8, (hR _).trans r9⟩

end Percolator.Verify.AbstractAuthenticPoolDispatch
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticPoolDispatch."
