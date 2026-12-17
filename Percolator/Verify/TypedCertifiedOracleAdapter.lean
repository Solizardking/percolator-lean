import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedOracleAdapterSpecs

/-!
Certified-ELF composition leaf for `Percolator.OracleAdapter` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `OracleAdapter.entrypoint` /
`OracleAdapter.dispatch` security theorems, unknown-opcode rejection, and `Chain` commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedOracleAdapter
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.OracleAdapter
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedOracleAdapterSpecs
def expectedElfSize : Nat := 25152
def expectedSha256Hex : String := "2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    OracleAdapter.entrypoint input s = (0, post) ↔ OracleAdapter.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    OracleAdapter.dispatch input s =
      (if op == 0 then handleInitAdapter input
       else if op == 1 then handleCrank input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [OracleAdapter.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF crank security theorem for `OracleAdapter.entrypoint` (Op 1). -/
theorem certified_oracleAdapter_crank_sound
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (oracleAdapter_crank_respects_pin_and_auth x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    oracleAdapter_crank_respects_pin_and_auth x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Headline certified-ELF init security theorem for `OracleAdapter.entrypoint` (Op 0). -/
theorem certified_oracleAdapter_init_sound
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s) (hOp : OpcodeInput 0 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (oracleAdapter_init_pins_feed_and_market x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    oracleAdapter_init_pins_feed_and_market x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Unknown opcodes (`op ∉ {0, 1}`) halt with `PErr.invalidInstruction` (`≠ 0`) on the ELF. -/
theorem certified_oracleAdapter_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hNe0 : op ≠ 0) (hNe1 : op ≠ 1) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    (by simp [dispatch_eq_of_opcode hOp, hNe0, hNe1, SolanaM.fail]) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `OracleAdapter.dispatch` transaction. -/
theorem certified_oracleAdapter_chain_txn_commit : CursorChainCommit art OracleAdapter.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `OracleAdapter.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_oracleAdapter_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert OracleAdapter.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedOracleAdapter
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAdapter."
