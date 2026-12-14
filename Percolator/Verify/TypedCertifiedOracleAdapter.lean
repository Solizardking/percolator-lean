import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedOracleAdapterSpecs

/-!
Certified-ELF composition leaf for `Percolator.OracleAdapter` (Issue #105).
Composes `TypedCertifiedElfBridge` with `OracleAdapter.entrypoint` / `OracleAdapter.dispatch`
security theorems, unknown-opcode rejection, and `Chain` commit lifting.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedOracleAdapter
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.OracleAdapter
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedOracleAdapterSpecs
def expectedElfSize : Nat := 25152
def expectedSha256Hex : String :=
  "2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182"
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
  unfold OracleAdapter.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF crank security theorem for `OracleAdapter.entrypoint` (Op 1). -/
theorem certified_oracleAdapter_crank_sound {env opts}
    (art : StrictElfArtifact env ``OracleAdapter.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAdapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
        Input.parseIxOnly x.ptr s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok mkt s ∧
        nextCursor mkt s = .ok feed s ∧ nextCursor feed s = .ok orac s ∧
        nextCursor orac s = .ok perc s ∧ aData = dataPtr adp ∧
        readPubkey s (keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧
        readPubkey s (keyPtr mkt) = readPubkey s (aData + AdpOff.market) ∧
        getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧
        feedType = s1.readU8 (aData + AdpOff.feedType) ∧
        flags = s1.readU8 (aData + AdpOff.flags) ∧
        (feedType = FEED_PYTH_V2 → (flags &&& FLAG_PIN_FID) ≠ 0 →
          readPubkey s1 (dataPtr feed + PythOff.feedId) = readPubkey s1 (aData + AdpOff.feedId)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCrank x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    oracleAdapter_crank_respects_pin_and_auth x.ptr s post hRun⟩

/-- Headline certified-ELF init security theorem for `OracleAdapter.entrypoint` (Op 0). -/
theorem certified_oracleAdapter_init_sound {env opts}
    (art : StrictElfArtifact env ``OracleAdapter.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAdapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
        (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
        Input.parseIxOnly x.ptr s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok admin s ∧
        nextCursor admin s = .ok perc s ∧ nextCursor perc s = .ok mkt s ∧ aData = dataPtr adp ∧
        feedType = s.readU8 (ix.ptr + 2) ∧
        (SpanValid aData AdpOff.hybridSize →
          spansDisjoint aData AdpOff.hybridSize (keyPtr perc) 32 →
          spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32 →
          spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
          (keyPtr perc).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 →
          (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
          post.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧
          post.readU8 (aData + AdpOff.feedType) = feedType ∧
          readPubkey post (aData + AdpOff.percProg) = readPubkey s (keyPtr perc) ∧
          readPubkey post (aData + AdpOff.market) = readPubkey s (keyPtr mkt) ∧
          ((post.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
            readPubkey post (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleInitAdapter x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    oracleAdapter_init_pins_feed_and_market x.ptr s post hRun⟩

/-- Unknown opcodes (`op ∉ {0, 1}`) halt with `PErr.invalidInstruction` (`≠ 0`) on the ELF. -/
theorem certified_oracleAdapter_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``OracleAdapter.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAdapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hNe0 : op ≠ 0) (hNe1 : op ≠ 1) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : OracleAdapter.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe0, hNe1, SolanaM.fail]
  exact certified_elf_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `OracleAdapter.dispatch` transaction. -/
theorem certified_oracleAdapter_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``OracleAdapter.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art OracleAdapter.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : OracleAdapter.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CertifiedChainCommitOutcome art c progId OracleAdapter.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit
end Percolator.Verify.TypedCertifiedOracleAdapter
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAdapter."
