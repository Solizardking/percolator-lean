import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractIncentivesSpecs

/-!
Certified-ELF composition leaf for `Percolator.IncentivesModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `IncentivesModule.entrypoint` /
`IncentivesModule.dispatch` opcode routing, the claim-epoch handler spec (`AbstractIncentivesSpecs`),
unknown-opcode rejection, and `Chain` commit lifting. Imports only Layer 0 specs.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIncentivesModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractIncentivesSpecs (incentives_claimEpoch_strictly_bounded)
def expectedElfSize : Nat := 38760
def expectedSha256Hex : String := "36c38222afeb5c38f306da7b2a212e22a8621beafdab2c2583535d5f9a721cbe"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    IncentivesModule.entrypoint input s = (0, post) ↔
      IncentivesModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    IncentivesModule.dispatch input s =
      (if op == 0 then handleInitWithGenesisTargets input
       else if op == 1 then handleInitEpochPool input
       else if op == 2 then handleSubmitReceipt input
       else if op == 3 then handleClaimEpoch input
       else if op == 4 then handleApplyGovProposal input
       else if op == 5 then handleAllocRecord input
       else if op == 6 then handleCloseReceiptCheckpoint input
       else if op == 7 then handleCloseAppliedProposal input
       else if op == 8 then handleVetoPendingActivation input
       else SolanaM.fail IErr.badOp) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [IncentivesModule.dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `ClaimEpoch` (Op 3): a succeeding claim is owner-signed, unclaimed, past the claim-open
    slot, pays `score * cap / totalScore` and stays inside the epoch mint cap
    (`incentives_claimEpoch_strictly_bounded`). -/
theorem certified_incentivesModule_claimEpoch_sound
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleClaimEpoch x.ptr s = .ok () post) :
    IncentivesModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (incentives_claimEpoch_strictly_bounded x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (incentives_claimEpoch_strictly_bounded x.ptr s post hLo hHi hRun)

/-- Unknown opcodes (`op ≥ 9`) halt with `IErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_incentivesModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 9 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x IErr.badOp s ∧ IErr.badOp ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (by opcode_tail_err dispatch_eq_of_opcode hOp with hGe) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `IncentivesModule.dispatch` transaction. -/
theorem certified_incentivesModule_chain_txn_commit : CursorChainCommit art IncentivesModule.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Full replay-certificate `Chain` commit lift for `IncentivesModule.dispatch` (`CursorReplayChainCommit`). -/
theorem certified_incentivesModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert IncentivesModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedIncentivesModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
