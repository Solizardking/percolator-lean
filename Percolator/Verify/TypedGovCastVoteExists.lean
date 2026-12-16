import Percolator.Verify.TypedGovCastVoteRun

/-!
# Constructive `CastVote` (Op 4) Execution Over Compiled `GovernanceModule.dispatch`

Lifts `TypedGovCastVoteRun.castVote_state_exec` through `commitTx`, proving that compiled
`GovernanceModule.dispatch` raises `escrow.unlockSlot` to `maxU64 unlockSlot votingEndSlot`,
credits `prop.yesVotes`, preserves `GovEscrowLive`, and leaves all other accounts byte-identical.
-/

namespace Percolator.Verify.TypedGovCastVoteExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.TypedGovCastVoteRun

private noncomputable def castVoteBundle {propKey escrowKey voteRecKey ownerKey pid : Pubkey} {c : Chain}
    (hDist : ((castVoteMetas propKey escrowKey voteRecKey ownerKey).map TxAccMeta.key).Nodup)
    (hP : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat)
    (hE : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hV : (c.acctOrEmpty voteRecKey).data.size = VoteRecord.size.toNat)
    (hO : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    TxSlotBundle c (castVoteMetas propKey escrowKey voteRecKey ownerKey) [ownerKey] castVoteIx pid 4 :=
  mkBundle hDist (by simp [castVoteMetas, mkMetas, MAX_TX_ACCOUNTS]) (by decide) fun m hm => by
    simp only [castVoteMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hP ▸ by decide
    · exact hE ▸ by decide
    · exact hV ▸ by decide
    · exact hO

/-- Constructive execution of compiled `GovernanceModule.dispatch` on `CastVote` (op 4). -/
theorem gov_dispatch_castVote_exists {cfg : GovRealmCfg}
    {propKey escrowKey voteRecKey ownerKey : Pubkey} {c : Chain} {vBump : UInt8}
    (hDist : ((castVoteMetas propKey escrowKey voteRecKey ownerKey).map TxAccMeta.key).Nodup)
    (hPOwn : (c.acctOrEmpty propKey).owner = cfg.govProg) (hPEx : (c.accts propKey).isSome = true)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat)
    (hPMag : (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC)
    (hPRealm : (GovProposal.readBytes (c.acctOrEmpty propKey).data).realm = cfg.realmKey)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hVOwn : (c.acctOrEmpty voteRecKey).owner = cfg.govProg)
    (hVSz : (c.acctOrEmpty voteRecKey).data.size = VoteRecord.size.toNat)
    (hVMag : (VoteRecord.readBytes (c.acctOrEmpty voteRecKey).data).magic = 0)
    (hVPda : tryFindPda (u32ToLeBytes TAG_GOV_VOTE ++ pubkeyToBytes propKey ++ pubkeyToBytes ownerKey)
      (pubkeyToBytes cfg.govProg) = some (pubkeyToBytes voteRecKey, vBump))
    (hOSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hOpen : c.slot.toNat < (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat)
    (hPos : 0 < (escrowAmount c escrowKey).toNat)
    (hYesFit : (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes.toNat +
      (escrowAmount c escrowKey).toNat < 2 ^ 64) :
    let metas := castVoteMetas propKey escrowKey voteRecKey ownerKey
    let s0 := serializeTx c metas [ownerKey] castVoteIx cfg.govProg
    ∃ sPost,
      handleCastVote ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      AgaveTxBounds c metas [ownerKey] castVoteIx ∧
      escrowRecord c' escrowKey = { escrowRecord c escrowKey with
        unlockSlot := maxU64 (escrowUnlockSlot c escrowKey)
          (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot } ∧
      GovProposal.readBytes (c'.acctOrEmpty propKey).data =
        { GovProposal.readBytes (c.acctOrEmpty propKey).data with
          yesVotes := (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes +
            escrowAmount c escrowKey } ∧
      GovEscrowLive cfg escrowKey ownerKey c' ∧
      (c'.accts propKey).isSome = true ∧
      (c'.acctOrEmpty propKey).owner = cfg.govProg ∧
      (c'.acctOrEmpty propKey).data.size = GovProposal.size.toNat ∧
      ∀ k, k ≠ propKey → k ≠ escrowKey → k ≠ voteRecKey → c'.accts k = c.accts k := by
  let b := castVoteBundle (pid := cfg.govProg) hDist hPSz hE.size hVSz hOSz
  have nd : ∀ i : Fin 4, b.nonDup i = true := fun _ => rfl
  obtain ⟨sPost, hRun, hDisp, hFrAll, hEscPost, hPropPost⟩ :=
    castVote_state_exec b nd hPOwn hPSz hPMag hPRealm hE hVOwn hVSz hVMag hVPda hOpen hPos hYesFit
  have hW0 : metaIsWritable (castVoteMetas propKey escrowKey voteRecKey ownerKey) propKey = true := by
    simp [castVoteMetas, mkMetas, metaIsWritable]
  have hW1 : metaIsWritable (castVoteMetas propKey escrowKey voteRecKey ownerKey) escrowKey = true := by
    simp [castVoteMetas, mkMetas, metaIsWritable]
  obtain ⟨eOld, heOld⟩ := Option.isSome_iff_exists.mp hE.exists_
  obtain ⟨pOld, hpOld⟩ := Option.isSome_iff_exists.mp hPEx
  have hRB1 := commitTx_struct_readback b hFrAll (i := 1) (nd 1) heOld hW1 (svm_codec VoteEscrow)
    (by simpa [Chain.acctOrEmpty, heOld] using hE.size)
  have hRB0 := commitTx_struct_readback b hFrAll (i := 0) (nd 0) hpOld hW0 (svm_codec GovProposal)
    (by simpa [Chain.acctOrEmpty, hpOld] using hPSz)
  have hEscC' : escrowRecord (commitTx c (castVoteMetas propKey escrowKey voteRecKey ownerKey)
      [ownerKey] sPost) escrowKey = { escrowRecord c escrowKey with
        unlockSlot := maxU64 (escrowUnlockSlot c escrowKey)
          (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot } :=
    hRB1.2.2.2.trans hEscPost
  refine ⟨sPost, hRun, hDisp, b.hB, hEscC', hRB0.2.2.2.trans hPropPost,
    ⟨hRB1.1, hRB1.2.1.trans (by simpa [Chain.acctOrEmpty, heOld] using hE.ownerProg),
      hRB1.2.2.1.trans (by simpa [Chain.acctOrEmpty, heOld] using hE.size),
      hEscC' ▸ hE.magic, hEscC' ▸ hE.realm, hEscC' ▸ hE.owner⟩,
    hRB0.1, hRB0.2.1.trans (by simpa [Chain.acctOrEmpty, hpOld] using hPOwn),
    hRB0.2.2.1.trans (by simpa [Chain.acctOrEmpty, hpOld] using hPSz),
    fun k hk0 hk1 hk2 => commitTx_clean_of_dataWrites b hFrAll (fun i _ hki hMem => by
      match i with
      | ⟨0, _⟩ => exact hk0 hki.symm
      | ⟨1, _⟩ => exact hk1 hki.symm
      | ⟨2, _⟩ => exact hk2 hki.symm
      | ⟨3, _⟩ => simp at hMem) (fun _ => by
      simp [castVoteMetas, mkMetas, metaIsWritable, hk0.symm, hk1.symm, hk2.symm])⟩

end Percolator.Verify.TypedGovCastVoteExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovCastVoteExists."
