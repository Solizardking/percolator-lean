import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedRewardClaimTail

/-!
Certified-ELF composition leaf for `Percolator.RewardModule` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `RewardModule.entrypoint` / `RewardModule.dispatch`
constructive claim-quote liveness and solvency (`handleClaimQuote_exists`), unknown-opcode
rejection, and persistent `Chain` (`commitTx` / `executeChainTxnWithCpi`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedRewardModule

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransport
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedRewardClaimTail Percolator.Verify.TypedRewardClaimExists

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 38280

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "90d26feb8c8fe1aa06a8996db790700d1595ae8a6e2c246ae9ca5804d4bfc097"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    RewardModule.entrypoint input s = (0, post) ↔ RewardModule.dispatch input s = .ok () post := by
  unfold RewardModule.entrypoint SolanaM.runEntry
  cases h : RewardModule.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    RewardModule.dispatch input s =
      (if op == 0 then handleInitReward input
       else if op == 1 then handleStartEpoch input
       else if op == 2 then handleSubmitBid input
       else if op == 3 then handleSettleEpoch input
       else if op == 4 then handleClaimQuote input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold RewardModule.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF constructive liveness and solvency theorem for `RewardModule.entrypoint`
Op 4 (`handleClaimQuote`): from any valid 9-account serialized state satisfying `ClaimGuards`,
the exact strict-certified sBPF ELF binary halts fault-free with `retCode = 0`, closes the bid
receipt, and pays the model's exact floor quote payout. -/
theorem certified_rewardModule_claim_payment_exists {env opts}
    (art : StrictElfArtifact env ``RewardModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
      floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
          s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
          s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
          s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r)
    (hOp : OpcodeInput 4 ACC_MEM_LO s) :
    ∃ post, RewardModule.entrypoint ACC_MEM_LO s = (0, post) ∧
      CertifiedMachineOutcome art x 0 post ∧
      ClaimPost cfg ep rc bd qv dt s post := by
  obtain ⟨post, hRun, hPost⟩ := handleClaimQuote_exists
    valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos
  have hDisp : RewardModule.dispatch ACC_MEM_LO s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa using hRun
  have hDisp' : RewardModule.dispatch x.ptr s = .ok () post := by
    rwa [hPtr]
  exact ⟨post, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp', hPost⟩

/-- Unknown opcodes (`op ≥ 5`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_rewardModule_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``RewardModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 5 ≤ op.toNat) :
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
  have hErr : RewardModule.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe0, hNe1, hNe2, hNe3, hNe4, SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `RewardModule.dispatch` transaction. -/
theorem certified_rewardModule_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``RewardModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art RewardModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : RewardModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId RewardModule.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedRewardModule

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedRewardModule."
