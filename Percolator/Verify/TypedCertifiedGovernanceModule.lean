import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractGovernanceSpecs

/-!
Certified-ELF composition leaf for `Percolator.GovernanceModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `GovernanceModule.entrypoint` /
`GovernanceModule.dispatch` opcode routing, lock / unlock / cast-vote handler specs (`AbstractGovernanceSpecs`),
unknown-opcode rejection, and `Chain` commit lifting. Imports only Layer 0 specs.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.GovernanceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractGovernanceSpecs (gov_lock_credits_exact_amount
  gov_unlock_owner_only_and_disjoint_from_voting
  gov_castVote_no_double_vote_and_locks_past_end)
def expectedElfSize : Nat := 24912
def expectedSha256Hex : String := "3fafe1206ad823152c1b6c02e26ac04c38ac6281ef17f78a57b72397faa3fe9b"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    GovernanceModule.entrypoint input s = (0, post) ↔
      GovernanceModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    GovernanceModule.dispatch input s =
      (if op == 0 then handleInitGovRealm input
       else if op == 1 then handleLockVoteCoins input
       else if op == 2 then handleUnlockVoteCoins input
       else if op == 3 then handleCreateProposal input
       else if op == 4 then handleCastVote input
       else if op == 5 then handleFinalizeProposal input
       else if op == 6 then handleAllocVoteRecord input
       else if op == 7 then handleCloseVoteEscrow input
       else if op == 8 then handleCloseVoteRecord input
       else if op == 9 then handleCloseProposal input
       else if op == 10 then handleVetoProposal input
       else SolanaM.fail GErr.badOp) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [GovernanceModule.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `LockVoteCoins` (Op 1): a succeeding lock is voter-signed, pays the pinned vault and
    credits the escrow by the exact amount (`gov_lock_credits_exact_amount`). -/
theorem certified_governanceModule_lock_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleLockVoteCoins x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_lock_credits_exact_amount x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_lock_credits_exact_amount x.ptr s post hLo hHi hRun)

/-- Certified-ELF `UnlockVoteCoins` (Op 2): a succeeding unlock is owner-signed, past `unlockSlot`, and
    debits the escrow by the exact amount (`gov_unlock_owner_only_and_disjoint_from_voting`). -/
theorem certified_governanceModule_unlock_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleUnlockVoteCoins x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_unlock_owner_only_and_disjoint_from_voting x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_unlock_owner_only_and_disjoint_from_voting x.ptr s post hLo hHi hRun)

/-- Certified-ELF `CastVote` (Op 4): a succeeding vote is CPI-free, uses the unused canonical vote record
    and locks the escrow past the voting window (`gov_castVote_no_double_vote_and_locks_past_end`). -/
theorem certified_governanceModule_castVote_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleCastVote x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun)

/-- Unknown opcodes (`op ≥ 11`) halt with `GErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_governanceModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 11 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x GErr.badOp s ∧ GErr.badOp ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (by opcode_tail_err dispatch_eq_of_opcode hOp with hGe) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `GovernanceModule.dispatch` transaction. -/
theorem certified_governanceModule_chain_txn_commit : CursorChainCommit art GovernanceModule.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `GovernanceModule.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_governanceModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert GovernanceModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
