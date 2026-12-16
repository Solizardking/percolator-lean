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
def expectedSha256Hex : String :=
  "6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164"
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
  unfold InsuranceModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (compiled_withdraw_timer_gate hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_consumes_pending hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_exact_payout hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_live_binds_marketId hLo hHi hK hRun) := by
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    compiled_withdraw_timer_gate hLo hHi hK hRun,
    compiled_withdraw_consumes_pending hLo hHi hK hRun,
    compiled_withdraw_exact_payout hLo hHi hK hRun,
    compiled_withdraw_live_binds_marketId hLo hHi hK hRun⟩

/-- Certified-ELF `RequestWithdraw` (Op 4): a mismatched `marketId` forces `exitCapPayout = 0`. -/
theorem certified_insuranceModule_requestWithdraw_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 48 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleRequestWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun) := by
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hRun
  exact ⟨entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp,
    insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun⟩

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_insuranceModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : InsuranceModule.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `InsuranceModule.dispatch` transaction. -/
theorem certified_insuranceModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId InsuranceModule.dispatch metas signers ix cpi
      initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `InsuranceModule.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_insuranceModule_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      InsuranceModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId InsuranceModule.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId InsuranceModule.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedInsuranceModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
