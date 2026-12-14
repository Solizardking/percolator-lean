import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedChainComposition

/-!
Certified-ELF composition leaf for `Percolator.Core` (Issue #105).
Composes `TypedCertifiedElfBridge` with `Core.entrypoint` / `Core.dispatch` refinement,
dead-opcode / empty-ix rejection, `Chain` commit lifting, and full `TypedWorld` invariant
preservation (`TypedChainComposition.WaveHandlers`) on `machineSvmState z`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedCore
open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
def expectedElfSize : Nat := 113504
def expectedSha256Hex : String :=
  "f42021c413162f962fd0ceacae23ec896f4015c9d5ca2a0d28739383f7d7e0b0"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Percolator.Core.entrypoint input s = (0, post) ↔
      Percolator.Core.dispatch input s = .ok () post :=
  runEntry_ok_iff

/-- Headline certified-ELF dispatch-success refinement for `Percolator.Core.entrypoint`. -/
theorem certified_core_refines_dispatch_ok {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hOk : Percolator.Core.dispatch x.ptr s = .ok () post) :
    Percolator.Core.entrypoint x.ptr s = (0, post) ∧ CertifiedMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr hOk, certified_elf_refines_dispatch_ok art obs hOk⟩

/-- Headline certified-ELF dispatch-error refinement for `Percolator.Core.entrypoint`. -/
theorem certified_core_refines_dispatch_err {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hErr : Percolator.Core.dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CertifiedMachineOutcome art x norm post ∧ norm ≠ 0 :=
  certified_elf_refines_dispatch_err art obs hErr

/-- Dead and unassigned opcodes halt with `PErr.invalidInstruction` (`≠ 0`) on the certified ELF. -/
theorem certified_core_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  certified_elf_refines_err_nonzero art obs (dispatch_invalid_opcodes_err hParse hLen hDead)
    (by decide)

/-- Empty instruction buffers halt with `Err.invalidInstructionData` (`≠ 0`) on the certified ELF. -/
theorem certified_core_empty_ix_rejects {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    CertifiedMachineOutcome art x Err.invalidInstructionData s ∧
      Err.invalidInstructionData ≠ 0 :=
  certified_elf_refines_err_nonzero art obs (dispatch_empty_ix_err hParse hEmpty) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `Percolator.Core.dispatch` transaction. -/
theorem certified_core_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CertifiedChainCommitOutcome art c progId Percolator.Core.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

/-- Headline certified-ELF Core protocol preservation theorem across all 21 live Core opcodes. -/
theorem certified_core_chain_step_preserves_globalInv {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {w : TypedWorld} (H : WaveHandlers w) {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {initSp : UInt64} {x : Input} {sPost : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp))
    (hSp : StackSpAccAgreement Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi)
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp))
    (hOk : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hFit : CommitSlotsInAccMem c metas signers sPost)
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ (a : LoadedArtifact) (z : Output) (k : StepKind),
      CertifiedElfExec art x a z ∧
      let cZ := commitTx c metas signers (machineSvmState z)
      cZ = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      cZ = executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp ∧
      TypedChainStep w k c cZ ∧
      w.Inv cZ ∧ TypedChainGlobalInv cZ w.dexKey ∧ w.Frozen c cZ ∧
      w.liabilities cZ = w.vaultBal cZ ∧ w.vaultBal cZ ≤ w.splBal cZ ∧
      w.splBal c + w.vaultBal cZ ≤ w.splBal cZ + w.vaultBal c ∧
      (k.isOutflow = false → w.splBal c ≤ w.splBal cZ) := by
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hOk
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    certified_elf_refines_dispatch_ok art obs (hPtr ▸ hDispSp)
  have hCommitCanon := (hMemZ.trans hAccSp).commitTx_eq hFit
  have hCommitSp := hAccSp.commitTx_eq hFit
  have hExecCanon : commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi := by
    rw [hCommitCanon]
    simp only [executeChainTxnWithCpi, hOk]
  have hExecSp : commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp := by
    rw [hCommitCanon, ← hCommitSp]
    simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hDispSp]
  obtain ⟨k, hStepExec⟩ := typed_of_exec w hB hPol h22 hSign hScope
  have hStep : TypedChainStep w k c (commitTx c metas signers (machineSvmState z)) := by
    rwa [← hExecCanon] at hStepExec
  obtain ⟨hInvZ, hFrozen, hSurplus, hNoOut⟩ := hStep.facts H hInv
  obtain ⟨hLiab, hBack⟩ := TypedWorld.inv_ledger hInvZ
  exact ⟨a, z, k, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩,
    hExecCanon, hExecSp, hStep, hInvZ, hInvZ.toInv, hFrozen, hLiab, hBack, hSurplus, hNoOut⟩
end Percolator.Verify.TypedCertifiedCore
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
