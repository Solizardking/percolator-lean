import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedInsWithdrawPayment

/-!
Certified-ELF composition leaf for `Percolator.InsuranceModule` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `InsuranceModule.entrypoint` / `InsuranceModule.dispatch`
constructive withdrawal payment closure for both insurance (`poolKind = 0`) and buffer
(`poolKind = 1`) pools, unknown-opcode rejection, and persistent `Chain` (`commitTx`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedInsuranceModule

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsWithdrawPayment

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 28056

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    InsuranceModule.entrypoint input s = (0, post) ↔
      InsuranceModule.dispatch input s = .ok () post := by
  unfold InsuranceModule.entrypoint SolanaM.runEntry
  cases h : InsuranceModule.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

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
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold InsuranceModule.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Final-state insurance/buffer payment postcondition (burned shares and exact SPL/cash deltas). -/
def InsuranceWithdrawPost (kind : UInt8) (s post : SvmState)
    (pool receipt mkt destTok vault : AccountView) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  post.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  post.readU64 (receipt.dataPtr + InsRecOff.shares) =
    s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
  (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
    payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
    splBalance post destTok = splBalance s destTok + payout ∧
    splBalance post vault = splBalance s vault - payout ∧
    post.readU64 (mkt.dataPtr + poolCashOff kind) =
      s.readU64 (mkt.dataPtr + poolCashOff kind) - payout)

private theorem peek_kind {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (byte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    peekPoolKind input s = .ok kind s := by
  have n10 := of_decide_eq_true (Bool.and_eq_true_iff.mp H.parsed.ok).1
  have hn : n ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) n10
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind :=
    UInt64.lt_of_lt_of_le (by decide : InsPoolOff.poolKind < InsPoolOff.size) H.guards.poolLen
  unfold peekPoolKind
  rw [bind_ok H.parsed.parse]
  dsimp only
  rw [bind_ok (show AccountView.dataLen pool s =
    .ok (s.readU64 (pool + ABI.accDataLenOffset)) s from rfl)]
  simp only [hn, hl, decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg (SvmStep.ok · s) byte

/-- Headline certified-ELF withdrawal payment closure for `InsuranceModule.entrypoint` Op 2
(`poolKind = 0` insurance pool): lifts `handleWithdrawInsurance_payment_exists` to the exact
strict-certified sBPF ELF binary bound to its SHA-256 digest. -/
theorem certified_insuranceModule_withdraw_insurance_payment_exists {env opts}
    (art : StrictElfArtifact env ``InsuranceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (obs : CursorScratchRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (H : WdHyps 0 s x.ptr n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (hOp : OpcodeInput 2 x.ptr s)
    (hKind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 0)
    (hLink : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    ∃ post, InsuranceModule.entrypoint x.ptr s = (0, post) ∧
      CertifiedMachineOutcome art x 0 post ∧
      InsuranceWithdrawPost 0 s post pool receipt mkt destTok vault ix ins := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawInsurance_payment_exists H X hLink
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa [handleWithdraw, bind_ok (peek_kind H hKind)] using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Headline certified-ELF withdrawal payment closure for `InsuranceModule.entrypoint` Op 2
(`poolKind = 1` buffer pool): lifts `handleWithdrawBuffer_payment_exists` to the exact
strict-certified sBPF ELF binary bound to its SHA-256 digest. -/
theorem certified_insuranceModule_withdraw_buffer_payment_exists {env opts}
    (art : StrictElfArtifact env ``InsuranceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (obs : CursorScratchRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (H : WdHyps 1 s x.ptr n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (hOp : OpcodeInput 2 x.ptr s)
    (hKind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
    (hLink : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    ∃ post, InsuranceModule.entrypoint x.ptr s = (0, post) ∧
      CertifiedMachineOutcome art x 0 post ∧
      InsuranceWithdrawPost 1 s post pool receipt mkt destTok vault ix ins := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawBuffer_payment_exists H X hLink
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa [handleWithdraw, bind_ok (peek_kind H hKind)] using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Unknown opcodes (`op ≥ 6`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_insuranceModule_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``InsuranceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe0 : op ≠ 0 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe1 : op ≠ 1 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe2 : op ≠ 2 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe3 : op ≠ 3 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe4 : op ≠ 4 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe5 : op ≠ 5 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hErr : InsuranceModule.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe0, hNe1, hNe2, hNe3, hNe4, hNe5, SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `InsuranceModule.dispatch` transaction. -/
theorem certified_insuranceModule_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``InsuranceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art InsuranceModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId InsuranceModule.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedInsuranceModule

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
