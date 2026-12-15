import Percolator.Verify.AbstractInsResolvedExitDepPre
import Percolator.Verify.AbstractInsResolvedExitDepCore
import Percolator.Verify.AbstractInsResolvedExitSteps
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2: Linked LP B `Deposit(1000)` Dispatch & Commit (`stage2_lpB_deposit`, Issue #163)

Glues the caller prefix and the Core callee run with `AbstractCpiWitnessKit`: one `CpiStepBundle` for the
linked `sysInvokeSignedC`, one `commitCheck` for the committed chain. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDep
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto Percolator Percolator.Core AccountView
open Percolator.InsuranceModule TypedChainComposition TypedInsDelayedExitFixture TypedInsDelayedExitBridge
open AbstractInsResolvedExitFixture AbstractInsResolvedExitSteps AbstractInsResolvedExitDepPre
open AbstractInsResolvedExitDepCore AbstractCpiWitnessKit
private theorem dispatch_eq_depositK0 {s : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hP : Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s)
    (hL1 : ix.len ≥ 1) (hOp1 : s.readU8 (ix.ptr + 0) = 1) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (dataPtr acc0 + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleDeposit peekPoolKind
  have hNe0 : ((1 : UInt8) == 0) = false := rfl
  have hEq1 : ((1 : UInt8) == 1) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp1, hNe0, hEq1, Bool.false_eq_true, AccountView.dataLen,
    rawLoadU64, decide_eq_true hGe1, decide_eq_true hSz0, Bool.and_self, hK0]
private theorem s2_val : ValidSerializedInput s2Fast ACC_MEM_LO s2Specs 17 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have hk10 : k < 10 := (show s2Specs.length = 10 from rfl) ▸ hk
  match k, hk10 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    refine ⟨by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel⟩
private theorem s2_disp_fast : InsuranceModule.dispatch ACC_MEM_LO s2Fast = handleDepositK 0 ACC_MEM_LO s2Fast := by
  have hF : s2Fast.readU8 (afterAccsPtr ACC_MEM_LO s2Specs + 8 + 0) = 1 ∧
      s2Fast.readU64 (s2A 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      s2Fast.readU8 (dataPtr (s2A 0) + InsPoolOff.poolKind) = 0 := by decide +kernel
  exact dispatch_eq_depositK0 s2_val.parseIxOnly_valid (by decide) hF.1 (by decide) hF.2.1 hF.2.2
private theorem s2_disp_from_pre {s sPre sAfter : SvmState}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s)
    (hK : handleDepositK 0 ACC_MEM_LO s = (s2PreProg >>= fun x =>
      sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ =>
        log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) s)
    (hPre : s2PreProg s = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre)
    (hSys : sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sAfter) :
    InsuranceModule.dispatch ACC_MEM_LO s = sysLog64 EVT_INS_DEPOSIT 1000 1000 4000 3000 sAfter := by
  rw [hOp, hK]
  simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte,
    SolanaM.pure, log64]
private def s2N : SvmState := over s2Pre s2Regions
private def s2UN : SvmState := over s2U (slotRegions s2cSpecs s2cPostDpairs)
private theorem s2_marshal :
    cpiMarshalChecks fCoreProg s2N s2Buf s2Infos 7 0 0 s2cSpecs s2cDpairs rIxCoreDep = true := by decide +kernel
private theorem s2_writeback : cpiWritebackChecks s2N s2UN (cpiInv s2N s2Buf s2Infos 7 0 0) s2cSpecs = true := by
  decide +kernel
private theorem s2_commit : commitCheck rChain1 rMetasDep rSgDep
    (cpiPostMem s2N s2UN (cpiInv s2N s2Buf s2Infos 7 0 0) s2cSpecs) rChain2
    [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true := by decide +kernel
private theorem s2_bundle : CpiStepBundle fCoreProg Core.dispatch defaultCpiHandler s2Pre s2U s2Buf s2Infos 7 0 0
    s2cSpecs s2cDpairs rIxCoreDep where
  handler := s2_pre_handler
  marshal := of_over (P := fun s => cpiMarshalChecks fCoreProg s s2Buf s2Infos 7 0 0 s2cSpecs s2cDpairs
    rIxCoreDep = true) s2_regions s2_marshal
  run := s2_pre_alloc ▸ s2Core_ok
  diff := s2_pre_alloc ▸ s2Core_diff
  writeback := of_over (P := fun s => cpiWritebackChecks s s2U (cpiInv s s2Buf s2Infos 7 0 0) s2cSpecs = true)
    s2_regions (of_over (P := fun u => cpiWritebackChecks s2N u (cpiInv s2N s2Buf s2Infos 7 0 0) s2cSpecs = true)
      s2Core_regions s2_writeback)
theorem stage2_lpB_deposit : ∃ s2, InsuranceModule.dispatch ACC_MEM_LO
    (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
    commitTx rChain1 rMetasDep rSgDep s2 = rChain2 := by
  rw [s2_fast_eq]
  refine linked_cpi_commit s2_bundle (fun sCpi hSys => ?_)
    (of_over (P := fun s => commitCheck rChain1 rMetasDep rSgDep (cpiPostMem s s2U (cpiInv s s2Buf s2Infos 7 0 0)
      s2cSpecs) rChain2 [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true) s2_regions
      (of_over (P := fun u => commitCheck rChain1 rMetasDep rSgDep (cpiPostMem s2N u (cpiInv s2N s2Buf s2Infos 7 0 0)
        s2cSpecs) rChain2 [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true) s2Core_regions s2_commit))
    (fun key hw => rChainOf_ro hw (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel))
      (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inr (by decide +kernel)) (Or.inl rfl)
      (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inl rfl))
  have hD := s2_disp_from_pre s2_disp_fast s2_handleDepositK_eq s2_pre_ok hSys
  unfold sysLog64 at hD
  exact ⟨_, hD, rfl⟩
end Percolator.Verify.AbstractInsResolvedExitDep
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDep."
