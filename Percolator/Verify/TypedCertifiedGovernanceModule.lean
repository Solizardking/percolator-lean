import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedGovUnlockStory

/-!
Certified-ELF composition leaf for `Percolator.GovernanceModule` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `GovernanceModule.entrypoint` /
`GovernanceModule.dispatch` end-to-end lock-vote-wait-unlock liveness
(`gov_lock_vote_wait_unlock_liveness`), unknown-opcode rejection (`op ≥ 11`), and persistent
`Chain` (`commitTx` / `executeChainTxnWithCpi`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedGovernanceModule

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockSlotTrace
open Percolator.Verify.TypedGovUnlockStory

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 24912

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "3fafe1206ad823152c1b6c02e26ac04c38ac6281ef17f78a57b72397faa3fe9b"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    GovernanceModule.entrypoint input s = (0, post) ↔
      GovernanceModule.dispatch input s = .ok () post := by
  unfold GovernanceModule.entrypoint SolanaM.runEntry
  cases h : GovernanceModule.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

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
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold GovernanceModule.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF lock-vote-wait-unlock liveness theorem for `GovernanceModule.entrypoint`:
from any reachable `GovEscrowTrace` past `listMaxNat votedEnds`, any vault-backed positive unlock
succeeds on the exact strict-certified sBPF ELF binary (bound to `expectedElfSize` and
`expectedSha256Hex`), and transports all committed protocol conclusions (`executeChainTxn`,
`escrowRecord`, `escrowAmount`, `splTokenAmount`, and `GovEscrowTrace`) directly to
`commitTx c metas [ownerKey] (machineSvmState z)`. -/
theorem certified_governanceModule_unlock_liveness {env opts}
    (art : StrictElfArtifact env ``GovernanceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c0 c : Chain} {votedEnds : List Nat}
    {amount initSp : UInt64} {x : Input} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art GovernanceModule.dispatch lowerPriv x
      (serializeTxSp c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg initSp))
    (hSp : StackSpAccAgreement GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg)
      (serializeTxSp c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg initSp))
    (hFit : ∀ sPost,
      GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
          (unlockIx amount) cfg.govProg) = .ok () sPost →
      CommitSlotsInAccMem c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey] sPost)
    (hWf : cfg.WellFormed) (hInit : escrowUnlockSlot c0 escrowKey = 0)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds)
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hWait : listMaxNat votedEnds ≤ c.slot.toNat)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := unlockMetas cfg escrowKey ownerKey ownerTokKey
    let ix := unlockIx amount
    (escrowUnlockSlot c escrowKey).toNat ≤ listMaxNat votedEnds ∧
    (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat ∧
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) ∧
      let cZ := commitTx c metas [ownerKey] (machineSvmState z)
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix = cZ ∧
      escrowRecord cZ escrowKey =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } ∧
      (escrowAmount cZ escrowKey).toNat = (escrowAmount c escrowKey).toNat - amount.toNat ∧
      (splTokenAmount cZ cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - amount.toNat ∧
      (splTokenAmount cZ ownerTokKey).toNat = (splTokenAmount c ownerTokKey).toNat + amount.toNat ∧
      GovEscrowTrace cfg escrowKey ownerKey c0 cZ votedEnds := by
  obtain ⟨hBound, hSlot, sPost, _, hDisp, hExec, hEsc, hAmt, hVault, hDest, hTr'⟩ :=
    gov_lock_vote_wait_unlock_liveness hWf hInit hTr hR hE hD hDist hSz hWait hPos hLe hVaultBal
      hDestFit
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hDisp
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    certified_elf_refines_dispatch_ok art obs (hPtr ▸ hDispSp)
  have hCommit : commitTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (machineSvmState z) =
      commitTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey] sPost :=
    (hMemZ.trans hAccSp).commitTx_eq (hFit sPost hDisp)
  refine ⟨hBound, hSlot, a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet, ?_⟩
  rw [hCommit]
  exact ⟨hExec, hEsc, hAmt, hVault, hDest, hTr'⟩

/-- Unknown opcodes (`op ≥ 11`) deterministically halt with `GErr.badOp` (`≠ 0`) on the certified
sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_governanceModule_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``GovernanceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 11 ≤ op.toNat) :
    CertifiedMachineOutcome art x GErr.badOp s ∧ GErr.badOp ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 11 → op ≠ k := fun k hk heq => by
    subst heq
    omega
  have hErr : GovernanceModule.dispatch x.ptr s = .err GErr.badOp s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
      hNe 8 (by decide), hNe 9 (by decide), hNe 10 (by decide), SolanaM.fail]
  have hNorm : (if GErr.badOp == 0 then Err.customBase else GErr.badOp) = GErr.badOp := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `GovernanceModule.dispatch` transaction. -/
theorem certified_governanceModule_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``GovernanceModule.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art GovernanceModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId GovernanceModule.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedGovernanceModule

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
