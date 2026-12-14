import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedChainComposition

/-!
Certified-ELF composition leaf for `Percolator.Core` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `Percolator.Core.entrypoint` / `Percolator.Core.dispatch`
refinement, dead-opcode and empty-instruction rejection (`TypedChainComposition`), persistent
`Chain` (`commitTx` / `executeChainTxnWithCpiSp`) lifting, and full Core global invariant,
authority/rule freeze, vault solvency, and no-unauthorized-outflow preservation
(`TypedChainComposition.WaveHandlers`) on `commitTx c metas signers (machineSvmState z)`.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedCore

open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Guard

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = 80f7c43`. -/
def expectedElfSize : Nat := 113504

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = 80f7c43`. -/
def expectedSha256Hex : String :=
  "f42021c413162f962fd0ceacae23ec896f4015c9d5ca2a0d28739383f7d7e0b0"

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Percolator.Core.entrypoint input s = (0, post) ↔
      Percolator.Core.dispatch input s = .ok () post := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  cases h : Percolator.Core.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

/-- Headline certified-ELF dispatch-success refinement for `Percolator.Core.entrypoint`:
any succeeding `Core.dispatch` lifts directly to the exact strict-certified sBPF ELF binary
bound to `expectedElfSize` (`113504`) and `expectedSha256Hex`. -/
theorem certified_core_refines_dispatch_ok {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hOk : Percolator.Core.dispatch x.ptr s = .ok () post) :
    Percolator.Core.entrypoint x.ptr s = (0, post) ∧ CertifiedMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr hOk, certified_elf_refines_dispatch_ok art obs hOk⟩

/-- Headline certified-ELF dispatch-error refinement for `Percolator.Core.entrypoint`:
any failing `Core.dispatch` halts deterministically with the normalized nonzero error code
on the exact strict-certified sBPF ELF binary. -/
theorem certified_core_refines_dispatch_err {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hErr : Percolator.Core.dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CertifiedMachineOutcome art x norm post ∧ norm ≠ 0 :=
  certified_elf_refines_dispatch_err art obs hErr

/-- Dead and unassigned opcodes (`1, 3, 15, 18, 20`, and `op ≥ 26`) deterministically halt with
`PErr.invalidInstruction` (`≠ 0`) on the certified Core sBPF ELF binary while leaving all account
memory unchanged. -/
theorem certified_core_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : Percolator.Core.dispatch x.ptr s = .err PErr.invalidInstruction s :=
    dispatch_invalid_opcodes_err hParse hLen hDead
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Empty instruction buffers (`ix.len < 1`) deterministically halt with
`Err.invalidInstructionData` (`≠ 0`) on the certified Core sBPF ELF binary while leaving all
account memory unchanged. -/
theorem certified_core_empty_ix_rejects {env opts}
    (art : StrictElfArtifact env ``Percolator.Core.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    CertifiedMachineOutcome art x Err.invalidInstructionData s ∧
      Err.invalidInstructionData ≠ 0 := by
  have hErr : Percolator.Core.dispatch x.ptr s = .err Err.invalidInstructionData s :=
    dispatch_empty_ix_err hParse hEmpty
  have hNorm :
      (if Err.invalidInstructionData == 0 then Err.customBase else Err.invalidInstructionData) =
      Err.invalidInstructionData := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `Percolator.Core.dispatch` transaction at
non-vacuous `initSp`: `commitTx c metas signers (machineSvmState z)` agrees identically with
`executeChainTxnWithCpiSp`. -/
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
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId Percolator.Core.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

/-- Headline certified-ELF Core protocol preservation theorem: any succeeding `Percolator.Core`
transaction in a `TypedWorld` lifts to the exact strict-certified sBPF ELF binary (bound to
`expectedElfSize` and `expectedSha256Hex`), and its committed post-state
`cZ := commitTx c metas signers (machineSvmState z)` agrees with both `executeChainTxnWithCpi`
and `executeChainTxnWithCpiSp` while preserving `w.Inv cZ`, `TypedChainGlobalInv cZ w.dexKey`,
`w.Frozen c cZ`, vault solvency (`C + I + R + F + B = V ≤ S`), monotone surplus, and
no-unauthorized-outflow across all 21 live Core opcodes (`WaveHandlers w`). -/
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
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) ∧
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
  have hCommitCanon : commitTx c metas signers (machineSvmState z) =
      commitTx c metas signers sPost :=
    (hMemZ.trans hAccSp).commitTx_eq hFit
  have hCommitSp : commitTx c metas signers sPostSp = commitTx c metas signers sPost :=
    hAccSp.commitTx_eq hFit
  have hExecCanon : commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi := by
    rw [hCommitCanon]
    simp only [executeChainTxnWithCpi, hOk]
  have hExecSp : commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp := by
    rw [hCommitCanon, ← hCommitSp]
    simp only [executeChainTxnWithCpiSp, hDispSp]
  obtain ⟨k, hStepExec⟩ := typed_of_exec w hB hPol h22 hSign hScope
  have hStep : TypedChainStep w k c (commitTx c metas signers (machineSvmState z)) := by
    rwa [← hExecCanon] at hStepExec
  have hFacts := hStep.facts H hInv
  obtain ⟨hInvZ, hFrozen, hSurplus, hNoOut⟩ := hFacts
  obtain ⟨hLiab, hBack⟩ := TypedWorld.inv_ledger hInvZ
  exact ⟨a, z, k, hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet,
    hExecCanon, hExecSp, hStep, hInvZ, hInvZ.toInv, hFrozen, hLiab, hBack, hSurplus, hNoOut⟩

end Percolator.Verify.TypedCertifiedCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
