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
def expectedSha256Hex : String :=
  "36c38222afeb5c38f306da7b2a212e22a8621beafdab2c2583535d5f9a721cbe"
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
  unfold IncentivesModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Certified-ELF `ClaimEpoch` (Op 3): a succeeding claim is owner-signed, unclaimed, past the claim-open
    slot, pays `score * cap / totalScore` and stays inside the epoch mint cap
    (`incentives_claimEpoch_strictly_bounded`). -/
theorem certified_incentivesModule_claimEpoch_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 3 x.ptr s)
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleClaimEpoch x.ptr s = .ok () post) :
    IncentivesModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (incentives_claimEpoch_strictly_bounded x.ptr s post hLo hHi hRun) := by
  have hDisp : IncentivesModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    incentives_claimEpoch_strictly_bounded x.ptr s post hLo hHi hRun⟩

/-- Unknown opcodes (`op ≥ 9`) halt with `IErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_incentivesModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 9 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x IErr.badOp s ∧ IErr.badOp ≠ 0 := by
  have hErr : IncentivesModule.dispatch x.ptr s = .err IErr.badOp s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      op_ne_of_lt_le hGe (k := 6) (by decide), op_ne_of_lt_le hGe (k := 7) (by decide),
      op_ne_of_lt_le hGe (k := 8) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `IncentivesModule.dispatch` transaction. -/
theorem certified_incentivesModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId IncentivesModule.dispatch metas signers ix cpi
      initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `IncentivesModule.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_incentivesModule_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      IncentivesModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId IncentivesModule.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId IncentivesModule.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedIncentivesModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
