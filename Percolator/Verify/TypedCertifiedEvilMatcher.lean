import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.EvilMatcher

/-!
Certified-ELF composition leaf for `Percolator.EvilMatcher` (Issue #105).

`EvilMatcher.entrypoint` is certified under direct `validateLowerProgramABI = true` (zero cursor
displacement). This leaf composes `TypedCertifiedElfBridge` (`StrictElfArtifact`,
`CertifiedMachineOutcome`, `AccMemEq.commitTx_eq`) with `strict_runtime_outcome` to lift
`EvilMatcher.handleEvil` execution, unknown-attackMode rejection (`attackMode ≥ 8`), and
persistent `Chain` (`commitTx`) commits to the exact strict-certified sBPF ELF binary.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedEvilMatcher

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.EvilMatcher Percolator.Verify.TypedCertifiedElfBridge

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 1776

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "eb1d09e5c2952fee6efdcf7cb5dfe5c937464148d4311fa5566f36c38469d3c1"

/-- Direct-ABI runtime obligations for programs certified under `validateLowerProgramABI = true`
(exact `z.finalHost = post.toMeta` without cursor-scratch displacement). -/
def AbiRuntimeObligations {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex)
    (dispatch : Ptr → SolanaM Unit) (model : Ptr → SvmState → UInt64 × SvmState)
    (x : Input) (s : SvmState) : Prop :=
  (∀ ptr st, SolanaM.runEntry (dispatch ptr) st = model ptr st) ∧
  (∀ inp, let res := model inp.ptr (SvmState.ofMemMeta inp.initMem inp.hostState)
    ∃ y, MonoHalts art.evidence.monoProg art.evidence.rodata inp y ∧
      ObsEq inp ⟨res.1, res.2.mem, res.2.toMeta⟩ y) ∧
  CertifiedEndToEnd.LowerEvidence.RefinementConditions art.evidence art.result.rawProg
    (abiObservationInput x) ∧
  RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x ∧
  InputRep x s

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EvilMatcher.entrypoint input s = (0, post) ↔ EvilMatcher.handleEvil input s = .ok () post := by
  unfold EvilMatcher.entrypoint SolanaM.runEntry
  cases h : EvilMatcher.handleEvil input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

/-- Core direct-ABI refinement bridge for `EvilMatcher.entrypoint` (`handleEvil`), preserving
exact `z.finalHost = post.toMeta` and binding `expectedElfSize` / `expectedSha256Hex`. -/
theorem certified_evilMatcher_refines_runEntry {env opts}
    (art : StrictElfArtifact env ``EvilMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {model : Ptr → SvmState → UInt64 × SvmState} {x : Input} {s post : SvmState} {rc : UInt64}
    (obs : AbiRuntimeObligations art EvilMatcher.handleEvil model x s)
    (hRun : EvilMatcher.entrypoint x.ptr s = (rc, post)) :
    CertifiedExactMachineOutcome art x rc post := by
  obtain ⟨hLean, hMono, hLower, hAdm, hRep⟩ := obs
  obtain ⟨a, z, hBytes, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    strict_runtime_outcome env ``EvilMatcher.entrypoint opts art.result art.compiled art.hasEvidence
      model hLean hMono hLower hAdm hRep hRun
  exact ⟨a, z, hBytes, hBytes ▸ art.size_eq,
    hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq),
    hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩

/-- Unknown attack modes (`attackMode ≥ 8`) deterministically halt with `PErr.invalidInstruction`
(`≠ 0`) on the certified `EvilMatcher` sBPF ELF binary while preserving exact host state and
leaving account memory unchanged. -/
theorem certified_evilMatcher_unknown_attackMode_rejects {env opts}
    (art : StrictElfArtifact env ``EvilMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {model : Ptr → SvmState → UInt64 × SvmState} {x : Input} {s : SvmState}
    {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (obs : AbiRuntimeObligations art EvilMatcher.handleEvil model x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, ctx, ix, pid) s)
    (hN : 1 ≤ n.toNat) (hLen : 80 ≤ ix.len.toNat)
    (hGe : 8 ≤ (s.readU8 (dataPtr ctx + 48)).toNat) :
    CertifiedExactMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 8 → (s.readU8 (dataPtr ctx + 48) == k) = false :=
    fun k hk => beq_false_of_ne (fun heq => by
      rw [heq] at hGe
      omega)
  have hReq : SolanaM.require (n >= 1 && ix.len >= 80) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr hN),
       decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)⟩)
  have hErr : EvilMatcher.handleEvil x.ptr s = .err PErr.invalidInstruction s := by
    unfold EvilMatcher.handleEvil
    rw [bind_ok hParse]
    dsimp only
    rw [bind_ok hReq]
    change (if (s.readU8 (dataPtr ctx + 48) == 0) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 1) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 2) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 3) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 4) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 5) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 6) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 7) = true then _
      else SolanaM.fail PErr.invalidInstruction) s = .err PErr.invalidInstruction s
    simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hRun : EvilMatcher.entrypoint x.ptr s = (PErr.invalidInstruction, s) := by
    unfold EvilMatcher.entrypoint SolanaM.runEntry
    rw [hErr]
    rfl
  exact ⟨certified_evilMatcher_refines_runEntry art obs hRun, by decide⟩

/-- Persistent `Chain` commit lift for any succeeding `EvilMatcher.handleEvil` transaction. -/
theorem certified_evilMatcher_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``EvilMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {model : Ptr → SvmState → UInt64 × SvmState} {c : Chain} {progId : Pubkey}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {initSp : UInt64} {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : AbiRuntimeObligations art EvilMatcher.handleEvil model x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : EvilMatcher.handleEvil ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧
      z.retCode = 0 ∧ z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EvilMatcher.handleEvil metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  have hRun : EvilMatcher.entrypoint x.ptr
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = (0, post) := by
    rw [hPtr]
    exact entry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    certified_evilMatcher_refines_runEntry art obs hRun
  refine ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, ?_, hFault, hDet⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

end Percolator.Verify.TypedCertifiedEvilMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEvilMatcher."
