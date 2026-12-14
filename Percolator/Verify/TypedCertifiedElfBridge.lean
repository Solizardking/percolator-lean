import LeanSVM.Compiler.CertifiedAdmissibility
import LeanSVM.Verify.CommitLift

/-!
Certified-ELF refinement composition bridge for Percolator binaries (Issue #105).

Connects strict-certified sBPF ELF artifacts (`compileEntrypointCertifiedStrict`,
`CertifiedAdmissibility.strict_runtime_outcome_cursor`, `CertificateSHA256.sha256`) to any
Percolator `dispatch : Ptr → SolanaM Unit` / `entrypoint` and its persistent `Chain`
(`commitTx` / `executeChainTxnWithCpi`) post-state without circularity or custom axioms.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedElfBridge

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256

/-- A strict-certified compiled sBPF ELF artifact bound to its pure FIPS 180-4 SHA-256 digest. -/
structure StrictElfArtifact (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) where
  result : CertifiedCompileResult
  evidence : LowerEvidence
  elfSha256 : ByteArray
  compiled : compileEntrypointCertifiedStrict env entry opts = .ok result
  hasEvidence : result.lowerEvidence? = some evidence
  sha256_eq : sha256 result.elfBytes = elfSha256

theorem StrictElfArtifact.elfSha256_size {env entry opts}
    (art : StrictElfArtifact env entry opts) : art.elfSha256.size = 32 := by
  rw [← art.sha256_eq]
  exact sha256_size art.result.elfBytes
theorem StrictElfArtifact.sha256Hex_eq {env entry opts}
    (art : StrictElfArtifact env entry opts) : sha256Hex art.result.elfBytes = toHex art.elfSha256 := by
  unfold sha256Hex
  rw [art.sha256_eq]
theorem StrictElfArtifact.certifiedImage {env entry opts}
    (art : StrictElfArtifact env entry opts) :
    CertifiedImage art.result.elfBytes art.result.insns art.result.optProg.rodata :=
  checkCertifiedImage_sound art.result
    (CertifiedEndToEnd.strict_checks env entry opts art.result art.compiled).2
theorem StrictElfArtifact.loadedArtifact {env entry opts}
    (art : StrictElfArtifact env entry opts) :
    ∃ a : LoadedArtifact, a.elfBytes = art.result.elfBytes ∧ a.sha256Hex = toHex art.elfSha256 ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata := by
  obtain ⟨a, hBytes, hBind⟩ := artifact_of_certifiedImage art.certifiedImage
  exact ⟨a, hBytes, hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq), hBind⟩

/-- Explicit per-input runtime obligations for cursor-scratch strict refinement of `dispatch`. -/
structure CursorScratchRuntimeObligations {env entry opts}
    (art : StrictElfArtifact env entry opts) (dispatch : Ptr → SolanaM Unit)
    (lowerPriv : Input → Ptr → Prop) (x : Input) (s : SvmState) : Prop where
  cursorScratch : art.evidence.cursorScratch = true
  sourceCorr : SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata
  scratch : LowerABIEndToEnd.ReachableScratchAt lowerPriv
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  access : ∀ st, MonoStepStar art.evidence.monoProg art.evidence.rodata
    (MonoState.init art.evidence.monoProg (abiObservationInput x)) st →
    LowerCursorDisplaced.BoundaryLoadsOutsidePrivate
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
      { abiObservationInput x with privateRegion := lowerPriv (abiObservationInput x) } st
  frontier : LowerABIEndToEnd.Cursor.ReachableFrontierAt
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  clock : LowerABIEndToEnd.ReachableDisplacedClockAt lowerPriv
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  privSub : ∀ addr, lowerPriv (abiObservationInput x) addr → (abiObservationInput x).privateRegion addr
  runtimeAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x
  inputRep : InputRep x s

/-- Account-memory equality at all addresses at or above `ACC_MEM_LO`. -/
def AccMemEq (s₁ s₂ : SvmState) : Prop :=
  ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → s₁.mem addr = s₂.mem addr

/-- Lift a halting sBPF machine output into an `SvmState` snapshot for account-memory readback. -/
def machineSvmState (z : Output) : SvmState := SvmState.ofMemMeta z.finalMem z.finalHost

/-- Headline machine-level outcome for a strict-certified ELF bound to its SHA-256 digest. -/
def CertifiedMachineOutcome {env entry opts} (art : StrictElfArtifact env entry opts)
    (x : Input) (rc : UInt64) (post : SvmState) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output),
    a.elfBytes = art.result.elfBytes ∧ a.sha256Hex = toHex art.elfSha256 ∧
    ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧
    z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
    AccMemEq (machineSvmState z) post ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Core bridge: any `SolanaM.runEntry (dispatch x.ptr) s = (rc, post)` lifts to the exact
strict-certified sBPF ELF binary and its SHA-256 digest. -/
theorem certified_elf_refines_runEntry {env entry opts}
    (art : StrictElfArtifact env entry opts) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {rc : UInt64}
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x s)
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CertifiedMachineOutcome art x rc post := by
  obtain ⟨a, z, hBytes, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    strict_runtime_outcome_cursor env entry opts art.result art.compiled art.hasEvidence
      obs.cursorScratch obs.sourceCorr obs.scratch obs.access obs.frontier obs.clock
      obs.privSub obs.runtimeAdm obs.inputRep hRun
  exact ⟨a, z, hBytes, hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq),
    hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩

/-- Dispatch-success specialization (`rc = 0`). -/
theorem certified_elf_refines_dispatch_ok {env entry opts}
    (art : StrictElfArtifact env entry opts) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x s)
    (hOk : dispatch x.ptr s = .ok () post) :
    CertifiedMachineOutcome art x 0 post := by
  apply certified_elf_refines_runEntry art obs
  unfold SolanaM.runEntry
  rw [hOk]

/-- Dispatch-error specialization: normalized nonzero return code on the certified ELF. -/
theorem certified_elf_refines_dispatch_err {env entry opts}
    (art : StrictElfArtifact env entry opts) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CertifiedMachineOutcome art x norm post ∧ norm ≠ 0 := by
  have hRun : SolanaM.runEntry (dispatch x.ptr) s =
      (if code == 0 then Err.customBase else code, post) := by
    unfold SolanaM.runEntry
    rw [hErr]
  refine ⟨certified_elf_refines_runEntry art obs hRun, ?_⟩
  by_cases hz : code = 0
  · simp [hz, Err.customBase]
  · simp [hz]

/-- Loader-agreement bridge: transports a certified machine outcome to an external ELF executor. -/
theorem certified_outcome_loader_exec {env entry opts}
    {exec : ByteArray → Input → Output → Prop} (htcb : LoaderAgreement exec)
    {art : StrictElfArtifact env entry opts} {x : Input} {rc : UInt64} {post : SvmState}
    (hLabels : labelsUnique art.result.insns)
    (hBase : x.rodataBase = elfRodataBase art.result.optProg.rodata)
    (hOut : CertifiedMachineOutcome art x rc post) :
    ∃ z : Output, exec art.result.elfBytes x z ∧
      sha256Hex art.result.elfBytes = toHex art.elfSha256 ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      AccMemEq (machineSvmState z) post := by
  obtain ⟨a, z, hBytes, _, hBind, hHalts, hRc, hHost, hMem, _, _⟩ := hOut
  obtain ⟨hExec, _, _⟩ := loadedElf_execution htcb hBytes hBind hLabels hBase hHalts
  exact ⟨z, hExec, art.sha256Hex_eq, hRc, hHost, hMem⟩

/-! ### Account-Memory Readback & `commitTx` Congruence -/

private theorem add_ge_accMemLo {p : Ptr} {k : Nat}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + k < 2 ^ 64) :
    ACC_MEM_LO.toNat ≤ (p + UInt64.ofNat k).toNat := by
  rw [u64_add_ofNat_toNat_noWrap hNW]
  omega
theorem AccMemEq.readU8 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) : s₁.readU8 p = s₂.readU8 p := h p hLo
theorem AccMemEq.readU32 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
    s₁.readU32 p = s₂.readU32 p := by
  unfold SvmState.readU32
  rw [h p hLo, h (p + 1) (add_ge_accMemLo (k := 1) hLo (by omega)),
      h (p + 2) (add_ge_accMemLo (k := 2) hLo (by omega)),
      h (p + 3) (add_ge_accMemLo (k := 3) hLo (by omega))]
theorem AccMemEq.readU64 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    s₁.readU64 p = s₂.readU64 p := by
  unfold SvmState.readU64
  have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  rw [h.readU32 hLo (by omega), h.readU32 (by omega) (by omega)]
theorem AccMemEq.readPubkey {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    LeanSVM.Verify.readPubkey s₁ p = LeanSVM.Verify.readPubkey s₂ p := by
  unfold LeanSVM.Verify.readPubkey
  have h8 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h16 : (p + 16).toNat = p.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
  rw [h.readU64 hLo (by omega), h.readU64 (by omega) (by omega),
      h.readU64 (by omega) (by omega), h.readU64 (by omega) (by omega)]
theorem AccMemEq.readByteArray {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr} {len : Nat}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + len ≤ 2 ^ 64) :
    LeanSVM.Verify.readByteArray s₁ p len = LeanSVM.Verify.readByteArray s₂ p len := by
  unfold LeanSVM.Verify.readByteArray
  congr 1
  apply Array.ext
  · simp
  · intro i hi₁ _
    simp only [Array.getElem_ofFn]
    have hi : i < len := by simpa using hi₁
    exact h (p + UInt64.ofNat i) (add_ge_accMemLo hLo (by omega))
theorem AccMemEq.readChainAcctFromSlot {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂)
    (key : Pubkey) {p : Ptr} (exec : Bool) (hLo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hNW : p.toNat + 88 + (s₂.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    LeanSVM.Verify.readChainAcctFromSlot s₁ key p exec =
      LeanSVM.Verify.readChainAcctFromSlot s₂ key p exec := by
  unfold LeanSVM.Verify.readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  have hOwn : (p + ABI.accOwnerOffset).toNat = p.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hLam : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hLen : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hDat : (p + ABI.accDataOffset).toNat = p.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hLenEq := h.readU64 (p := p + ABI.accDataLenOffset) (by omega) (by omega)
  rw [h.readPubkey (by omega) (by omega), h.readU64 (by omega) (by omega), hLenEq,
      h.readByteArray (by omega) (by omega)]

/-- Slot-bounds obligation ensuring every writable non-duplicate account slot fits without
64-bit wrap in account memory (`≥ ACC_MEM_LO`). -/
def CommitSlotsInAccMem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (s : SvmState) : Prop :=
  let specs := txAccSpecs c metas signers
  ∀ idx m spec, metas[idx]? = some m → specs[idx]? = some spec →
    metaIsWritable metas m.key = true → spec.isDup = false →
    let p := accPtr ACC_MEM_LO specs idx
    ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64

private theorem commitAcctsGo_eq_of_accMemEq {allMetas : List TxAccMeta}
    {allSpecs : List SerializedAccSpec} {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      (∀ k m spec, ms[k]? = some m → ss[k]? = some spec →
        metaIsWritable allMetas m.key = true → spec.isDup = false →
        let p := accPtr ACC_MEM_LO allSpecs (idx + k)
        ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 + (s₂.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) →
      commitAcctsGo allMetas allSpecs s₁ idx ms ss acc =
        commitAcctsGo allMetas allSpecs s₂ idx ms ss acc := by
  intro idx ms
  induction ms generalizing idx with
  | nil =>
    intro ss acc _
    rfl
  | cons m ms' ih =>
    intro ss acc hFit
    cases ss with
    | nil => rfl
    | cons spec ss' =>
      unfold commitAcctsGo
      have hRest : ∀ k m' sp', ms'[k]? = some m' → ss'[k]? = some sp' →
          metaIsWritable allMetas m'.key = true → sp'.isDup = false →
          let p := accPtr ACC_MEM_LO allSpecs (idx + 1 + k)
          ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 + (s₂.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        intro k m' sp' hm hsp hw hd
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hFit (k + 1) m' sp' hm hsp hw hd
      by_cases hCond : (metaIsWritable allMetas m.key && !spec.isDup) = true
      · simp only [hCond, ↓reduceIte]
        have hParts := Bool.and_eq_true_iff.mp hCond
        have hSlot := hFit 0 m spec rfl rfl hParts.1 (Bool.eq_false_iff.mpr (by simpa using hParts.2))
        simp only [Nat.add_zero] at hSlot
        rw [h.readChainAcctFromSlot m.key (spec.isExecutable != 0) hSlot.1 hSlot.2]
        exact ih (idx + 1) ss' _ hRest
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) ss' _ hRest

/-- Any two `SvmState`s agreeing on account memory (`≥ ACC_MEM_LO`) commit the exact same `Chain`. -/
theorem AccMemEq.commitTx_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (hFit : CommitSlotsInAccMem c metas signers s₂) :
    commitTx c metas signers s₁ = commitTx c metas signers s₂ := by
  unfold commitTx
  dsimp only
  have hAccts := commitAcctsGo_eq_of_accMemEq h 0 metas (txAccSpecs c metas signers) c.accts
    (fun k m sp hm hsp hw hd => by simpa [Nat.zero_add] using hFit k m sp hm hsp hw hd)
  cases c
  simp only [hAccts]

/-- Generic `Chain`-transaction lift: any `executeChainTxnWithCpi` post-state committed from
a succeeding `dispatch` equals `commitTx` on the certified sBPF ELF machine output `z`. -/
theorem lift_chain_txn_to_certified_elf {env entry opts}
    (art : StrictElfArtifact env entry opts) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x
      (serializeTxWithCpi c metas signers ix progId cpi))
    (hOk : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.sha256Hex = toHex art.elfSha256 ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpi c progId dispatch metas signers ix cpi ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  have hOk' : dispatch x.ptr (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post := by
    rwa [hPtr]
  obtain ⟨a, z, hBytes, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    certified_elf_refines_dispatch_ok art obs hOk'
  refine ⟨a, z, hBytes, hSha, hBind, hHalts, hRc, ?_, hFault, hDet⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpi, hOk]

end Percolator.Verify.TypedCertifiedElfBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedElfBridge."
