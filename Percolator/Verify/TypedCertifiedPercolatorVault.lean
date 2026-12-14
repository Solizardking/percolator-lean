import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedVaultWithdrawFull

/-!
Certified-ELF composition leaf for `Percolator.PercolatorVault` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `PercolatorVault.entrypoint` / `PercolatorVault.dispatch`
constructive delayed-exit request (Op 5) and withdrawal (Op 3) theorems, unknown-opcode rejection,
and persistent `Chain` (`commitTx` / `executeChainTxnWithCpi`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedPercolatorVault

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedVaultWithdrawFull Percolator.Verify.TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 63656

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "9c1b3cec992cd3fa4996f08edbbc8988b0bc9501c98a9958c7112cb1e8dc097a"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    PercolatorVault.entrypoint input s = (0, post) ↔
      PercolatorVault.dispatch input s = .ok () post := by
  unfold PercolatorVault.entrypoint SolanaM.runEntry
  cases h : PercolatorVault.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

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
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold PercolatorVault.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF constructive delayed-withdrawal request theorem for
`PercolatorVault.entrypoint` (Op 5): lifts `handleRequestWithdrawVault_delayed_exists` to the
exact strict-certified sBPF ELF binary bound to its SHA-256 digest. -/
theorem certified_percolatorVault_request_delayed_exists {env opts}
    (art : StrictElfArtifact env ``PercolatorVault.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (obs : CursorScratchRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) x.ptr r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s)
    (hOp : OpcodeInput 5 x.ptr s) :
    ∃ post, PercolatorVault.entrypoint x.ptr s = (0, post) ∧
      CertifiedMachineOutcome art x 0 post ∧ ReqPost r ix s post := by
  obtain ⟨post, hRun, hPost⟩ := handleRequestWithdrawVault_delayed_exists
    x.ptr r mkts ix progId s hDelay hdr room align lay rh fh
  have hDisp : PercolatorVault.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Headline certified-ELF constructive delayed-withdrawal settlement theorem for
`PercolatorVault.entrypoint` (Op 3): lifts `handleWithdrawVault_delayed_exists` (exit-cap
clamping, full-burn receipt clearing, and SPL payout) to the exact strict-certified sBPF ELF
binary bound to its SHA-256 digest. -/
theorem certified_percolatorVault_withdraw_delayed_exists {env opts}
    (art : StrictElfArtifact env ``PercolatorVault.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {nAccounts : UInt64} {x : Input}
    (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (obs : CursorScratchRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts x.ptr a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s)
    (hOp : OpcodeInput 3 x.ptr s) :
    ∃ post, PercolatorVault.entrypoint x.ptr s = (0, post) ∧
      CertifiedMachineOutcome art x 0 post ∧
      WithdrawPostFull a ix s post (fun p => Wall a p ∨ CpiFoot s (WViews a mkts) p) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) =
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawVault_delayed_exists
    x.ptr a mkts ix progId s hDelay hPendPos hBurnLe hMatured safe hdr room align layT nh fh h BH PH C
  have hDisp : PercolatorVault.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Unknown opcodes (`op ≥ 9`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_percolatorVault_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``PercolatorVault.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 9 ≤ op.toNat) :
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
  have hNe6 : op ≠ 6 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe7 : op ≠ 7 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hNe8 : op ≠ 8 := fun h => by
    subst h
    exact absurd hGe (by decide)
  have hErr : PercolatorVault.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe0, hNe1, hNe2, hNe3, hNe4, hNe5, hNe6, hNe7, hNe8, SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `PercolatorVault.dispatch` transaction. -/
theorem certified_percolatorVault_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``PercolatorVault.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art PercolatorVault.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId PercolatorVault.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedPercolatorVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPercolatorVault."
