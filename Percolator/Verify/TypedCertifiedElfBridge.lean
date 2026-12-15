import LeanSVM.Verify.CertifiedProgramAuto
import LeanSVM.Verify.CheckedProgramAuto
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor

/-!
Certified-ELF refinement composition bridge for Percolator binaries (Issues #105, #169).
Delegates environment-independent `CheckedArtifact` / `FullReplayCertificate` /
`FullCursorReplayCertificate` discharge (`CheckedProgramAuto`, `StrictElfDischarge`,
`StrictElfDischargeCursor`), plus shared dispatch/opcode and account-memory readback helpers.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedElfBridge
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedProgramAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.LowerReachEndToEnd
abbrev DirectLowerConditions := CheckedProgramAuto.DirectLowerConditions
abbrev DirectRuntimeObligations := @CheckedProgramAuto.DirectRuntimeObligations
abbrev CheckedCursorRuntimeObligations := @CheckedProgramAuto.CheckedCursorRuntimeObligations
abbrev CheckedOutcomeCore := @CheckedProgramAuto.CheckedOutcomeCore
abbrev CheckedExactMachineOutcome := @CheckedProgramAuto.CheckedExactMachineOutcome
abbrev CheckedCursorMachineOutcome := @CheckedProgramAuto.CheckedCursorMachineOutcome
abbrev FullReplayCertificate := StrictElfDischarge.FullReplayCertificate
abbrev FullCursorReplayCertificate := StrictElfDischargeCursor.FullCursorReplayCertificate
abbrev CursorRuntimeInput := StrictElfDischargeCursor.CursorRuntimeInput
abbrev CursorSourceObligations := StrictElfDischargeCursor.CursorSourceObligations
abbrev RuntimeInputContract := ExecutionContract.RuntimeInputContract
abbrev SourceCorrespondenceOn := ExecutionContract.SourceCorrespondenceOn
abbrev sbpfInitStackSp := ExecutionContract.sbpfInitStackSp
abbrev backendPrivate := RuntimeFrameSafety.backendPrivate
abbrev RodataMirror := ProgramRefinement.RodataMirror
abbrev checked_refines_runEntry := @CheckedProgramAuto.checked_refines_runEntry
abbrev checked_refines_dispatch_ok := @CheckedProgramAuto.checked_refines_dispatch_ok
abbrev checked_refines_dispatch_err := @CheckedProgramAuto.checked_refines_dispatch_err
abbrev checked_cursor_refines_runEntry := @CheckedProgramAuto.checked_cursor_refines_runEntry
abbrev checked_cursor_refines_dispatch_ok := @CheckedProgramAuto.checked_cursor_refines_dispatch_ok
abbrev checked_cursor_refines_dispatch_err := @CheckedProgramAuto.checked_cursor_refines_dispatch_err
abbrev checked_outcome_loader_exec := @CheckedProgramAuto.checked_outcome_loader_exec
abbrev lift_chain_txn_to_checked_elf := @CheckedProgramAuto.lift_chain_txn_to_checked_elf
abbrev lift_chain_txn_cursor_to_checked_elf :=
  @CheckedProgramAuto.lift_chain_txn_cursor_to_checked_elf
abbrev lift_chain_txn_canon_cursor_to_checked_elf :=
  @CheckedProgramAuto.lift_chain_txn_canon_cursor_to_checked_elf
abbrev checkedCursorRuntimeObligations_of_replay :=
  @LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay
abbrev AccMemEq := CertifiedProgramAuto.AccMemEq
abbrev machineSvmState := CertifiedProgramAuto.machineSvmState
abbrev CommitSlotsInAccMem := CertifiedProgramAuto.CommitSlotsInAccMem
abbrev serializeTxWithCpiSp := CertifiedProgramAuto.serializeTxWithCpiSp
abbrev serializeTxSp := CertifiedProgramAuto.serializeTxSp
abbrev executeChainTxnWithCpiSp := CertifiedProgramAuto.executeChainTxnWithCpiSp
abbrev StackSpAccAgreement := CertifiedProgramAuto.StackSpAccAgreement

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op
theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]
theorem runEntry_ok_iff {dispatch : Ptr → SolanaM Unit} {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (dispatch input) s = (0, post) ↔ dispatch input s = .ok () post := by
  unfold SolanaM.runEntry
  cases h : dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]
theorem opcode_prefix_ok {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, acc, ix, pid) s ∧
      SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s ∧
      loadU8 ix.ptr 0 s = .ok op s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  refine ⟨n, acc, ix, pid, hParse,
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)), ?_⟩
  change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
  rw [u64_add_0, hByte]
theorem op_ne_of_lt_le {op k : UInt8} {n : Nat} (hGe : n ≤ op.toNat) (hLt : k.toNat < n) :
    op ≠ k := fun h => by
  subst h
  omega
theorem u64_add_mul_toNat_noWrap {base i stride : UInt64}
    (hNW : base.toNat + i.toNat * stride.toNat < 2 ^ 64) :
    (base + i * stride).toNat = base.toNat + i.toNat * stride.toNat := by
  have hm : (i * stride).toNat = i.toNat * stride.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hm]
  exact Nat.mod_eq_of_lt (by omega)
theorem accMemEq_readU8_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat < 2 ^ 64) :
    s₁.readU8 (b + o) = s₂.readU8 (b + o) := by
  have hB := u64_add_toNat_noWrap hNW
  exact h.readU8 (by omega)
theorem accMemEq_readU32_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 4 ≤ 2 ^ 64) :
    s₁.readU32 (b + o) = s₂.readU32 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU32 (by omega) (by omega)
theorem accMemEq_readU64_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 8 ≤ 2 ^ 64) :
    s₁.readU64 (b + o) = s₂.readU64 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU64 (by omega) (by omega)
theorem accMemEq_readPubkey_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s₁ (b + o) = readPubkey s₂ (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readPubkey (by omega) (by omega)

/-- Witness-level checked machine outcome binding `(a, z)` for `machineSvmState z` readback. -/
abbrev CheckedElfWitness {sz hex} (art : CheckedArtifact sz hex) (x : Input) (rc : UInt64)
    (post : SvmState) (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧
  z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
  AccMemEq (machineSvmState z) post ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Fault-free deterministic halting execution of a `CheckedArtifact` bound to `(sz, hex)`. -/
abbrev CheckedElfExec {sz hex} (art : CheckedArtifact sz hex) (x : Input)
    (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Persistent `Chain` commit outcome for `CheckedArtifact` (0 `Lean.Environment`). -/
abbrev CheckedChainCommitOutcome {sz hex} (art : CheckedArtifact sz hex) (c : Chain)
    (progId : Pubkey) (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (initSp : UInt64)
    (x : Input) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output),
    a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
    ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
    commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi initSp ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Direct-ABI checked error specialization for a nonzero return code. -/
theorem checked_refines_err_nonzero {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : DirectRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) (hNz : code ≠ 0) :
    CheckedExactMachineOutcome art x code post ∧ code ≠ 0 := by
  have hRes := checked_refines_dispatch_err art obs hErr
  simpa [beq_false_of_ne hNz] using hRes

/-- Cursor-scratch checked error specialization for a nonzero return code. -/
theorem checked_cursor_refines_err_nonzero {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) (hNz : code ≠ 0) :
    CheckedCursorMachineOutcome art x code post ∧ code ≠ 0 := by
  have hRes := checked_cursor_refines_dispatch_err art obs hErr
  simpa [beq_false_of_ne hNz] using hRes

/-- Bridge from `FullReplayCertificate` (`fullReplay_to_checkedArtifact`) to
    `CheckedExactMachineOutcome c.toCheckedArtifact`. -/
theorem checkedArtifact_halts_of_spec (c : FullReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = backendPrivate)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hCpiPriv : HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedExactMachineOutcome c.toCheckedArtifact x rc post := by
  obtain ⟨art, a, hArtEq, hBytes, hSz, hSha, hBind, _, _, hRef⟩ :=
    fullReplay_to_checkedArtifact c progId dispatch hSource
  obtain ⟨_, z, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ :=
    hRef x s post rc hContract hSp hPriv hRodata hCpiPriv hLower hRun
  exact ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩

/-- Bridge from `FullCursorReplayCertificate` (`fullCursorReplay_to_checkedArtifact`) to
    `CheckedCursorMachineOutcome c.toCheckedArtifact`. -/
theorem checkedCursor_halts_of_spec (c : FullCursorReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hIn : CursorRuntimeInput c x s)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x))
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedCursorMachineOutcome c.toCheckedArtifact x rc post := by
  obtain ⟨art, a, hArtEq, hBytes, hSz, hSha, hBind, _, _, hRef⟩ :=
    fullCursorReplay_to_checkedArtifact c progId dispatch hSource
  obtain ⟨_, _, _, z, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ := hRef x s post rc hIn hSrc hRun
  exact ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩

/-- Direct-ABI `Chain`-step lift directly from `FullReplayCertificate`. -/
theorem fullReplay_chain_step (c : FullReplayCertificate) (ch : Chain) (progId : Pubkey)
    (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {x : Input} {post : SvmState}
    (hContract : RuntimeInputContract x
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp))
    (hSp : x.initStackSp = sbpfInitStackSp) (hPriv : x.privateRegion = backendPrivate)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hCpiPriv : HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem ch metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec c.toCheckedArtifact x a z ∧ z.finalHost = post.toMeta ∧
      commitTx ch metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp ch progId dispatch metas signers ix cpi sbpfInitStackSp := by
  have hRun : SolanaM.runEntry (dispatch x.ptr)
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = (0, post) := by
    rw [hContract.ptrEq]
    exact runEntry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ :=
    checkedArtifact_halts_of_spec c progId dispatch hSource hContract hSp hPriv hRodata hCpiPriv
      hLower hRun
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hHost, ?_⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]

/-- Cursor-scratch `Chain`-step lift directly from `FullCursorReplayCertificate`. -/
theorem fullCursorReplay_chain_step (c : FullCursorReplayCertificate) (ch : Chain)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput c x
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem ch metas signers post) :
    CheckedChainCommitOutcome c.toCheckedArtifact ch progId dispatch metas signers ix cpi
      sbpfInitStackSp x := by
  have hRun : SolanaM.runEntry (dispatch x.ptr)
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = (0, post) := by
    rw [hIn.contract.ptrEq]
    exact runEntry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, _, hMem, hNoTrap, hDet⟩ :=
    checkedCursor_halts_of_spec c progId dispatch hSource hIn hSrc hRun
  refine ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, ?_, hNoTrap, hDet⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]

end Percolator.Verify.TypedCertifiedElfBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedElfBridge."
