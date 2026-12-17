import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractInsuranceSpecs

/-!
Certified-ELF composition leaf for `Percolator.InsuranceModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `InsuranceModule.entrypoint` /
`InsuranceModule.dispatch` opcode routing, withdraw / request-withdraw handler specs (`AbstractInsuranceSpecs`),
unknown-opcode rejection, and `Chain` commit lifting. Imports only Layer 0 specs.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractInsuranceSpecs (compiled_withdraw_timer_gate compiled_withdraw_consumes_pending
  compiled_withdraw_exact_payout
  compiled_withdraw_live_binds_marketId
  insuranceModule_requestWithdraw_mismatched_marketId_zero_cap)
def expectedElfSize : Nat := 28056
def expectedSha256Hex : String := "6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    InsuranceModule.entrypoint input s = (0, post) ↔
      InsuranceModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    InsuranceModule.dispatch input s =
      (if op == 0 then handleInitPool input
       else if op == 1 then handleDeposit input
       else if op == 2 then handleWithdraw input
       else if op == 3 then handleCloseReceipt input
       else if op == 4 then handleRequestWithdraw input
       else if op == 5 then handleCancelWithdraw input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [InsuranceModule.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (compiled_withdraw_timer_gate hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_consumes_pending hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_exact_payout hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_live_binds_marketId hLo hHi hK hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ⟨compiled_withdraw_timer_gate hLo hHi hK hRun,
      compiled_withdraw_consumes_pending hLo hHi hK hRun,
      compiled_withdraw_exact_payout hLo hHi hK hRun,
      compiled_withdraw_live_binds_marketId hLo hHi hK hRun⟩

/-- Certified-ELF `RequestWithdraw` (Op 4): a mismatched `marketId` forces `exitCapPayout = 0`. -/
theorem certified_insuranceModule_requestWithdraw_sound
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 48 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleRequestWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun)

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_insuranceModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (by opcode_tail_err dispatch_eq_of_opcode hOp with hGe) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `InsuranceModule.dispatch` transaction. -/
theorem certified_insuranceModule_chain_txn_commit : CursorChainCommit art InsuranceModule.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `InsuranceModule.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_insuranceModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert InsuranceModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
