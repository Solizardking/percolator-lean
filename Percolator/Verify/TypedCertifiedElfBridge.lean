import LeanSVM.Verify.CertifiedProgramAuto

/-!
Certified-ELF refinement composition bridge for Percolator binaries (Issue #105).
Delegates strict-certified sBPF ELF refinement, account-memory readback, and `Chain` lifting
directly to `LeanSVM.Verify.CertifiedProgramAuto`, plus shared dispatch/opcode helpers.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedElfBridge
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
abbrev StrictElfArtifact := CertifiedProgramAuto.StrictElfArtifact
abbrev CursorScratchRuntimeObligations := @CertifiedProgramAuto.CursorScratchRuntimeObligations
abbrev AccMemEq := CertifiedProgramAuto.AccMemEq
abbrev machineSvmState := CertifiedProgramAuto.machineSvmState
abbrev CertifiedOutcomeCore := @CertifiedProgramAuto.CertifiedOutcomeCore
abbrev CertifiedMachineOutcome := @CertifiedProgramAuto.CertifiedMachineOutcome
abbrev CertifiedExactMachineOutcome := @CertifiedProgramAuto.CertifiedExactMachineOutcome
abbrev CommitSlotsInAccMem := CertifiedProgramAuto.CommitSlotsInAccMem
abbrev serializeTxWithCpiSp := CertifiedProgramAuto.serializeTxWithCpiSp
abbrev serializeTxSp := CertifiedProgramAuto.serializeTxSp
abbrev executeChainTxnWithCpiSp := CertifiedProgramAuto.executeChainTxnWithCpiSp
abbrev StackSpAccAgreement := CertifiedProgramAuto.StackSpAccAgreement
abbrev certified_elf_refines_runEntry := @CertifiedProgramAuto.certified_elf_refines_runEntry
abbrev certified_elf_refines_dispatch_ok := @CertifiedProgramAuto.certified_elf_refines_dispatch_ok
abbrev certified_elf_refines_dispatch_err := @CertifiedProgramAuto.certified_elf_refines_dispatch_err
abbrev certified_outcome_loader_exec := @CertifiedProgramAuto.certified_outcome_loader_exec
abbrev lift_chain_txn_to_certified_elf := @CertifiedProgramAuto.lift_chain_txn_to_certified_elf
abbrev lift_chain_txn_canon_to_certified_elf :=
  @CertifiedProgramAuto.lift_chain_txn_canon_to_certified_elf
abbrev inputRep_and_runtimeAdmissibility_nonvacuous :=
  CertifiedProgramAuto.inputRep_and_runtimeAdmissibility_nonvacuous

/-- Witness-level certified machine outcome binding `(a, z)` for `machineSvmState z` readback. -/
abbrev CertifiedElfWitness {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex) (x : Input) (rc : UInt64)
    (post : SvmState) (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧
  z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
  AccMemEq (machineSvmState z) post ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Fault-free deterministic halting execution of a strict-certified ELF bound to `(sz, hex)`. -/
abbrev CertifiedElfExec {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex) (x : Input)
    (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Persistent `Chain` commit outcome for `lift_chain_txn_to_certified_elf`. -/
abbrev CertifiedChainCommitOutcome {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex) (c : Chain) (progId : Pubkey)
    (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) (initSp : UInt64) (x : Input) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output),
    a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
    ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
    commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi initSp ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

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
theorem certified_elf_refines_err_nonzero {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) (hNz : code ≠ 0) :
    CertifiedMachineOutcome art x code post ∧ code ≠ 0 := by
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  simpa [beq_false_of_ne hNz] using hRes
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
end Percolator.Verify.TypedCertifiedElfBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedElfBridge."
