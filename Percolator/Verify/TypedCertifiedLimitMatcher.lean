import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/-!
Certified-ELF composition leaf for `Percolator.LimitMatcher` (Issue #105).
Composes `TypedCertifiedElfBridge` with `LimitMatcher.entrypoint` / `LimitMatcher.dispatch`
OCO cancel security, unknown-opcode rejection (`op ≥ 6`), and `Chain` commit lifting.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedLimitMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.LimitMatcher
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 20168
def expectedSha256Hex : String :=
  "43c5788f1d111a35d805523121f6d19ee5a834932f91640a85447cb4e2ed5b76"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    LimitMatcher.entrypoint input s = (0, post) ↔
      LimitMatcher.dispatch input s = .ok () post :=
  runEntry_ok_iff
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
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold LimitMatcher.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF cancel security theorem for `LimitMatcher.entrypoint` (Op 3). -/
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

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the certified ELF. -/
theorem certified_limitMatcher_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``LimitMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art LimitMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : LimitMatcher.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      SolanaM.fail]
  exact certified_elf_refines_err_nonzero art obs hErr (by decide)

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
    CertifiedChainCommitOutcome art c progId LimitMatcher.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit
end Percolator.Verify.TypedCertifiedLimitMatcher
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedLimitMatcher."
