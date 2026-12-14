import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.EvilMatcher

/-!
Certified-ELF composition leaf for `Percolator.EvilMatcher` (Issue #105).
Composes `TypedCertifiedElfBridge` with `strict_runtime_outcome` (direct `validateLowerProgramABI`)
for `EvilMatcher.handleEvil`, unknown-attackMode rejection (`attackMode ≥ 8`), and `Chain` commits.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEvilMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.EvilMatcher Percolator.Verify.TypedCertifiedElfBridge
def expectedElfSize : Nat := 1776
def expectedSha256Hex : String :=
  "eb1d09e5c2952fee6efdcf7cb5dfe5c937464148d4311fa5566f36c38469d3c1"

/-- Direct-ABI runtime obligations for programs certified under `validateLowerProgramABI = true`. -/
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
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EvilMatcher.entrypoint input s = (0, post) ↔ EvilMatcher.handleEvil input s = .ok () post :=
  runEntry_ok_iff

/-- Core direct-ABI refinement bridge for `EvilMatcher.entrypoint` (`handleEvil`). -/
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

/-- Unknown attack modes (`attackMode ≥ 8`) halt with `PErr.invalidInstruction` (`≠ 0`). -/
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
    fun k hk => beq_false_of_ne (op_ne_of_lt_le hGe hk)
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
      CertifiedElfExec art x a z ∧ z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EvilMatcher.handleEvil metas signers ix cpi initSp := by
  have hRun : EvilMatcher.entrypoint x.ptr
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = (0, post) := by
    rw [hPtr]
    exact entry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    certified_evilMatcher_refines_runEntry art obs hRun
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hFault, hDet⟩, hHost, ?_⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]
end Percolator.Verify.TypedCertifiedEvilMatcher
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEvilMatcher."
