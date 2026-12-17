import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractCompanionSuite

/-!
Certified-ELF composition leaf for `Percolator.PercolatorVault` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `PercolatorVault.entrypoint` /
`PercolatorVault.dispatch` opcode routing, deposit / withdraw NAV-bound handler specs (`AbstractCompanionSuite`),
unknown-opcode rejection, and `Chain` commit lifting. Imports only Layer 0 specs.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedPercolatorVault
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractCompanionSuite (percolatorVault_deposit_withdraw_nav_bounds)
def expectedElfSize : Nat := 69120
def expectedSha256Hex : String := "abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    PercolatorVault.entrypoint input s = (0, post) ↔
      PercolatorVault.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    PercolatorVault.dispatch input s =
      (if op == 0 then handleInitVault input
       else if op == 1 then handleSetVaultMatcher input
       else if op == 2 then handleDepositVault input
       else if op == 3 then handleWithdrawVault input
       else if op == 4 then handleVaultTakeoverLiquidate input
       else if op == 5 then handleRequestWithdrawVault input
       else if op == 6 then handleCancelWithdrawVault input
       else if op == 7 then handleRequestVaultAmmExit input
       else if op == 8 then handleCancelVaultAmmExit input
       else if op == 9 then handleSettleMaturedWithdrawVault input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [PercolatorVault.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `DepositVault` (Op 2): a succeeding deposit passed `DepositChecks` (fresh-receipt signer
    and fresh, positive-PnL-free NAV). -/
theorem certified_percolatorVault_deposit_sound
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleDepositVault x.ptr s = .ok () post) :
    PercolatorVault.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((percolatorVault_deposit_withdraw_nav_bounds (t := post)).1 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((percolatorVault_deposit_withdraw_nav_bounds (t := post)).1 hRun)

/-- Certified-ELF `WithdrawVault` (Op 3): a succeeding withdrawal passed `WithdrawChecks` (share and NAV
    bounds, queue-capped payout and the `20%` exit gate). -/
theorem certified_percolatorVault_withdraw_sound
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hRun : handleWithdrawVault x.ptr s = .ok () post) :
    PercolatorVault.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((percolatorVault_deposit_withdraw_nav_bounds (s := s)).2 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((percolatorVault_deposit_withdraw_nav_bounds (s := s)).2 hRun)

/-- Unknown opcodes (`op ≥ 10`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_percolatorVault_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 10 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (by opcode_tail_err dispatch_eq_of_opcode hOp with hGe) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `PercolatorVault.dispatch` transaction. -/
theorem certified_percolatorVault_chain_txn_commit : CursorChainCommit art PercolatorVault.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `PercolatorVault.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_percolatorVault_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert PercolatorVault.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedPercolatorVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPercolatorVault."
