import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedRewardModuleSpecs

/-!
Certified-ELF composition leaf for `Percolator.RewardModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `RewardModule.entrypoint` /
`RewardModule.dispatch` opcode routing, init / submit-bid / claim-quote handler specs (`TypedRewardModuleSpecs`),
unknown-opcode rejection, and `Chain` commit lifting. Imports only Layer 0 specs.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedRewardModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransport
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.RewardModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedRewardModuleSpecs (rewardModule_init_pins_authorities
  rewardModule_deposit_claim_conserved)
def expectedElfSize : Nat := 38280
def expectedSha256Hex : String :=
  "90d26feb8c8fe1aa06a8996db790700d1595ae8a6e2c246ae9ca5804d4bfc097"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    RewardModule.entrypoint input s = (0, post) ↔ RewardModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    RewardModule.dispatch input s =
      (if op == 0 then handleInitReward input
       else if op == 1 then handleStartEpoch input
       else if op == 2 then handleSubmitBid input
       else if op == 3 then handleSettleEpoch input
       else if op == 4 then handleClaimQuote input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold RewardModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Certified-ELF `InitReward` (Op 0): a succeeding init is signed by a fresh program-owned config and pins
    the DEX, market, Percolator program and reward-authority PDA (`rewardModule_init_pins_authorities`). -/
theorem certified_rewardModule_init_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s)
    (hLo : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleInitReward x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (rewardModule_init_pins_authorities x.ptr s post hLo hHi hRun) := by
  have hDisp : RewardModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    rewardModule_init_pins_authorities x.ptr s post hLo hHi hRun⟩

/-- Certified-ELF `SubmitBid` (Op 2): a succeeding bid is bidder-signed against the live, unsettled active
    epoch (`rewardModule_deposit_claim_conserved`). -/
theorem certified_rewardModule_submitBid_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleSubmitBid x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((rewardModule_deposit_claim_conserved x.ptr s post post post).1 hRun) := by
  have hDisp : RewardModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    (rewardModule_deposit_claim_conserved x.ptr s post post post).1 hRun⟩

/-- Certified-ELF `ClaimQuote` (Op 4): a succeeding claim is signed by the receipt's bidder against a
    settled epoch and the pinned quote vault (`rewardModule_deposit_claim_conserved`). -/
theorem certified_rewardModule_claimQuote_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 4 x.ptr s)
    (hRun : handleClaimQuote x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((rewardModule_deposit_claim_conserved x.ptr s post post post).2.1 hRun) := by
  have hDisp : RewardModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    (rewardModule_deposit_claim_conserved x.ptr s post post post).2.1 hRun⟩

/-- Unknown opcodes (`op ≥ 5`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_rewardModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 5 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : RewardModule.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `RewardModule.dispatch` transaction. -/
theorem certified_rewardModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : RewardModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId RewardModule.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `RewardModule.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_rewardModule_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      RewardModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : RewardModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId RewardModule.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId RewardModule.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedRewardModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedRewardModule."
