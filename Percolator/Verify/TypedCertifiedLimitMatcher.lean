import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/-!
Certified-ELF composition leaf for `Percolator.LimitMatcher` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `LimitMatcher.entrypoint` /
`LimitMatcher.dispatch` OCO cancel security, unknown-opcode rejection (`op ≥ 6`), and `Chain`
commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedLimitMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.LimitMatcher
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 20168
def expectedSha256Hex : String := "43c5788f1d111a35d805523121f6d19ee5a834932f91640a85447cb4e2ed5b76"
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
  simp only [LimitMatcher.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF cancel security theorem for `LimitMatcher.entrypoint` (Op 3). -/
theorem certified_limitMatcher_cancel_clears_slot
    (obs : CheckedCursorRuntimeObligations art LimitMatcher.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hEntry : LimitMatcher.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (limitMatcher_oco_cancel_clears_slot x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    limitMatcher_oco_cancel_clears_slot x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_limitMatcher_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art LimitMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (by opcode_tail_err dispatch_eq_of_opcode hOp with hGe) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `LimitMatcher.dispatch` transaction. -/
theorem certified_limitMatcher_chain_txn_commit : CursorChainCommit art LimitMatcher.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `LimitMatcher.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_limitMatcher_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert LimitMatcher.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedLimitMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedLimitMatcher."
