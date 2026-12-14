import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedMatcherSpecs

/-!
Certified-ELF composition leaf for `Percolator.Matcher` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `Matcher.entrypoint` / `Matcher.dispatch` protocol
security theorems (`matcher_config_requires_authority`, `matcher_match_return_header_and_bounds`),
unknown-opcode rejection (`op ≥ 3`), and persistent `Chain` (`commitTx`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedMatcher

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.Matcher
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedMatcherSpecs

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 12256

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "54e478a0a3c63238912ce51a9230a515c4d947a391a7354afe4b3e6d4afe994f"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Matcher.entrypoint input s = (0, post) ↔ Matcher.dispatch input s = .ok () post := by
  unfold Matcher.entrypoint SolanaM.runEntry
  cases h : Matcher.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    Matcher.dispatch input s =
      (if op == 0 then handleInitPropAmm input
       else if op == 1 then handleUpdatePropAmm input
       else if op == 2 then handlePropAmmQuote input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold Matcher.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF config authorization theorem for `Matcher.entrypoint` (Op 1):
lifts the full `matcher_config_requires_authority` specification (owner signer auth, parameter
updates, and `memEqOutside` frame isolation) to the exact strict-certified sBPF ELF binary. -/
theorem certified_matcher_config_requires_authority {env opts}
    (art : StrictElfArtifact env ``Matcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    {ctx authority : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Matcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s)
    (hParse : Input.parseStrict2 x.ptr PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hEntry : Matcher.entrypoint x.ptr s = (0, post))
    (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    CertifiedMachineOutcome art x 0 post ∧
      s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (keyPtr authority) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
      readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
      s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
      28 ≤ ix.len.toNat ∧ (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧
      0 < (s.readU64 (ix.ptr + 20)).toNat ∧
      post.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
      readPubkey post (ownerPtr ctx) = readPubkey s progId ∧
      post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
      post.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
      post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
      memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx + 176) 25) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleUpdatePropAmm x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    matcher_config_requires_authority x.ptr s post ctx authority ix progId hParse hRun hCtx⟩

/-- Headline certified-ELF quote security theorem for `Matcher.entrypoint` (Op 2):
lifts the full `matcher_match_return_header_and_bounds` specification (return header, per-leg
fill/price bounds, full config immutability, and account-memory frame isolation) to the ELF. -/
theorem certified_matcher_quote_bounds {env opts}
    (art : StrictElfArtifact env ``Matcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CursorScratchRuntimeObligations art Matcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput 2 x.ptr s)
    (hParse : Input.parseIxOnly x.ptr s = .ok (n, ctx, ix, progId) s)
    (hEntry : Matcher.entrypoint x.ptr s = (0, post))
    (hCtx : ctx.toNat + 360 < 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat) (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr ctx) PropOff.size ix.ptr ix.len)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    CertifiedMachineOutcome art x 0 post ∧
      s.mem ctx = ABI.nonDupMarker ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
      s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      s.readU8 (dataPtr ctx + PropOff.paused) = 0 ∧ 1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
      1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
      1 ≤ (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
      (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
      post.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      post.readU32 (dataPtr ctx + PropOff.status) = 0 ∧
      post.readU64 (dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
      (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → QuoteLeg s post (dataPtr ctx) ix.ptr j) ∧
      readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
      post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (dataPtr ctx + PropOff.halfSpreadBps) ∧
      post.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (dataPtr ctx + PropOff.impactBps) ∧
      post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (dataPtr ctx + PropOff.maxFillQty) ∧
      post.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (dataPtr ctx + PropOff.paused) ∧
      post.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (dataPtr ctx + PropOff.allowedCount) ∧
      (∀ i : UInt64, i.toNat < 8 →
        post.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
          s.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inSpanNat (dataPtr ctx) 144 y → post.mem y = s.mem y) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handlePropAmmQuote x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    matcher_match_return_header_and_bounds x.ptr s post n ctx ix progId
      hParse hRun hCtx hAcc hIxA hIxW hDisj hLo hHi⟩

/-- Unknown opcodes (`op ≥ 3`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_matcher_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``Matcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art Matcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 3 ≤ op.toNat) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 3 → op ≠ k := fun k hk heq => by
    subst heq
    omega
  have hErr : Matcher.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `Matcher.dispatch` transaction. -/
theorem certified_matcher_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``Matcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art Matcher.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : Matcher.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId Matcher.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedMatcher."
