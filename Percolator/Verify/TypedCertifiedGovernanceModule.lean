import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractGovUnlockStory

/-!
Certified-ELF composition leaf for `Percolator.GovernanceModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `GovernanceModule.entrypoint` /
`GovernanceModule.dispatch` lock-vote-wait-unlock liveness (`gov_lock_vote_wait_unlock_liveness`),
unknown-opcode rejection, and `Chain` commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.GovernanceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockSlotTrace
open Percolator.Verify.AbstractGovUnlockStory
def expectedElfSize : Nat := 24912
def expectedSha256Hex : String :=
  "3fafe1206ad823152c1b6c02e26ac04c38ac6281ef17f78a57b72397faa3fe9b"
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
  unfold GovernanceModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF lock-vote-wait-unlock liveness theorem. -/
theorem certified_governanceModule_unlock_liveness
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c0 c : Chain} {votedEnds : List Nat}
    {amount initSp : UInt64} {x : Input} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x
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
      CheckedElfExec art x a z ∧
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
    checked_cursor_refines_dispatch_ok art obs (hPtr ▸ hDispSp)
  have hCommit := (hMemZ.trans hAccSp).commitTx_eq (hFit sPost hDisp)
  refine ⟨hBound, hSlot, a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩, ?_⟩
  rw [hCommit]
  exact ⟨hExec, hEsc, hAmt, hVault, hDest, hTr'⟩

/-- Full replay-certificate lock-vote-wait-unlock liveness theorem directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_governanceModule_full_cursor_replay_unlock_liveness
    (cert : FullCursorReplayCertificate)
    (hSzC : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      GovernanceModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey} {c0 c : Chain}
    {votedEnds : List Nat} {amount : UInt64} {x : Input}
    (hIn : CursorRuntimeInput cert x
      (serializeTxSp c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hSp : StackSpAccAgreement GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg)
      (serializeTxSp c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg sbpfInitStackSp))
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
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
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
  have hRun : SolanaM.runEntry (GovernanceModule.dispatch x.ptr)
      (serializeTxSp c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
        (unlockIx amount) cfg.govProg sbpfInitStackSp) = (0, sPostSp) := by
    rw [hIn.contract.ptrEq]
    exact runEntry_ok_iff.mpr hDispSp
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    checkedCursor_halts_of_spec cert cfg.govProg GovernanceModule.dispatch hSource hIn hSrc hRun
  have hCommit := (hMemZ.trans hAccSp).commitTx_eq (hFit sPost hDisp)
  refine ⟨hBound, hSlot, a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩,
    hSzE.trans hSzC, hSha.trans hHex, ?_⟩
  rw [hCommit]
  exact ⟨hExec, hEsc, hAmt, hVault, hDest, hTr'⟩

/-- Unknown opcodes (`op ≥ 11`) halt with `GErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_governanceModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 11 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x GErr.badOp s ∧ GErr.badOp ≠ 0 := by
  have hErr : GovernanceModule.dispatch x.ptr s = .err GErr.badOp s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      op_ne_of_lt_le hGe (k := 6) (by decide), op_ne_of_lt_le hGe (k := 7) (by decide),
      op_ne_of_lt_le hGe (k := 8) (by decide), op_ne_of_lt_le hGe (k := 9) (by decide),
      op_ne_of_lt_le hGe (k := 10) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `GovernanceModule.dispatch` transaction. -/
theorem certified_governanceModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId GovernanceModule.dispatch metas signers ix cpi
      initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedGovernanceModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
