import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/-!
Certified-ELF composition leaf for `Percolator.LimitMatcher` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `LimitMatcher.entrypoint` / `LimitMatcher.dispatch`
OCO cancel security (`limitMatcher_oco_cancel_clears_slot`), unknown-opcode rejection (`op ≥ 6`),
and persistent `Chain` (`commitTx`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedLimitMatcher

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.LimitMatcher
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 20168

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "43c5788f1d111a35d805523121f6d19ee5a834932f91640a85447cb4e2ed5b76"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    LimitMatcher.entrypoint input s = (0, post) ↔
      LimitMatcher.dispatch input s = .ok () post := by
  unfold LimitMatcher.entrypoint SolanaM.runEntry
  cases h : LimitMatcher.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    LimitMatcher.dispatch input s =
      (if op == 0 then handleInitBook input
       else if op == 1 then handlePlaceOrder input
       else if op == 2 then handleFillOrders input
       else if op == 3 then handleCancelOrder input
       else if op == 4 then handleCancelAll input
       else if op == 5 then handleCrankTrailing input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold LimitMatcher.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF cancel security theorem for `LimitMatcher.entrypoint` (Op 3):
lifts `limitMatcher_oco_cancel_clears_slot` (owner signer auth and full 80-byte slot zeroing) to
the exact strict-certified sBPF ELF binary bound to its SHA-256 digest. -/
theorem certified_limitMatcher_cancel_clears_slot {env opts}
    (art : StrictElfArtifact env ``LimitMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art LimitMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput 3 x.ptr s)
    (hEntry : LimitMatcher.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ (ctx owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slot : UInt64),
        Input.parseStrict2 x.ptr PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + BookOff.owner) ∧
        slot = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ slot < MAX_ORDERS ∧
        ((orderPtrAt (dataPtr ctx) slot).toNat + 80 < 2 ^ 64 →
          let op := orderPtrAt (dataPtr ctx) slot
          (∀ y : UInt64, op.toNat ≤ y.toNat → y.toNat < op.toNat + 80 → post.mem y = 0) ∧
          post.readU8 (op + OrdOff.active) = 0 ∧ post.readU64 (op + OrdOff.remainingQty) = 0) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCancelOrder x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    limitMatcher_oco_cancel_clears_slot x.ptr s post hRun⟩

/-- Unknown opcodes (`op ≥ 6`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_limitMatcher_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``LimitMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art LimitMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 6 → op ≠ k := fun k hk heq => by
    subst heq
    omega
  have hErr : LimitMatcher.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `LimitMatcher.dispatch` transaction. -/
theorem certified_limitMatcher_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``LimitMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art LimitMatcher.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : LimitMatcher.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId LimitMatcher.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedLimitMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedLimitMatcher."
