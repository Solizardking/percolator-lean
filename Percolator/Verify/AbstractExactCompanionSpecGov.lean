import Percolator.Verify.AbstractExactCompanionSpecModel
import Percolator.Verify.AbstractGovVaultStepB2
import Percolator.Verify.AbstractGovUnlockCpiPost
import Percolator.Verify.TypedGovCastVoteRun
import LeanSVM.Verify.Hygiene
/-! # Exact Companion Specs: `GovernanceModule` Refinement (`AbstractExactCompanionSpecGov`, Issue #171)

The compiled `GovernanceModule` handlers compute exactly the pure record functions of
`AbstractExactCompanionSpecModel`.  Every theorem here is a corollary of an existing theorem and carries exactly
the hypotheses of its source. No symbolic execution happens in this leaf.

* `LockVoteCoins` (Op 1) and `UnlockVoteCoins` (Op 2) are exact at two levels.  At the prefix state
  (`lock_prefix_exact`, `unlock_prefix_exact`, up to the SPL CPI) the escrow record read from memory is
  `govLock` / `govUnlock` of the record before, with `amt` the parsed instruction amount.  At the committed
  chain (`lock_commit_exact`, `unlock_commit_exact`, after the SPL `TransferChecked`) the committed escrow
  bytes decode to `govLock` / `govUnlock` of the bytes before and the SPL token balances move by the same
  `amt`.  At the committed level `amt` is existential. It is NOT tied to the instruction bytes `ix`.
* `CastVote` (Op 4) is exact for `VoteEscrow` (`govVoteEscrow`) and `GovProposal` (`govVoteProposal`) in the
  canonical-bundle forward form (`vote_exact`): an existence theorem over the canonical 4-account bundle with
  readbacks from the handler post-state, not from a committed chain.
* No exact `VoteRecord` theorem exists in the repo, so none is restated here. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactCompanionSpecGov
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovCastVoteRun
open Percolator.Verify.AbstractExactCompanionSpecModel

/-- The two-branch (fresh / live) field description of Op 1 is the single record equation `govLock`. -/
private theorem govLock_of_branches {pre post : VoteEscrow} {realm owner : Pubkey} {amt : UInt64}
    (h : (pre.magic = 0 ∧ post.magic = GOV_ESCROW_MAGIC ∧ post.realm = realm ∧ post.owner = owner ∧
        post.unlockSlot = 0 ∧ post.amount = amt) ∨
      (pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = realm ∧ pre.owner = owner ∧
        pre.amount.toNat + amt.toNat < 2 ^ 64 ∧ post.magic = GOV_ESCROW_MAGIC ∧ post.realm = pre.realm ∧
        post.owner = pre.owner ∧ post.unlockSlot = pre.unlockSlot ∧ post.amount = pre.amount + amt)) :
    (pre.magic ≠ 0 → pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = realm ∧ pre.owner = owner ∧
      pre.amount.toNat + amt.toNat < 2 ^ 64) ∧ post = govLock pre realm owner amt := by
  have hMag : GOV_ESCROW_MAGIC ≠ 0 := by decide
  cases pre
  cases post
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · simp only at h0 h1 h2 h3 h4 h5
    subst h0 h1 h2 h3 h4 h5
    exact ⟨fun hne => absurd rfl hne, by simp only [govLock, ↓reduceIte]⟩
  · simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8
    subst h0 h1 h2 h4 h5 h6 h7 h8
    exact ⟨fun _ => ⟨rfl, rfl, rfl, h3⟩, by simp only [govLock, hMag, ↓reduceIte]⟩

/-- Op 2 (`UnlockVoteCoins amt`), prefix state: the escrow record is `govUnlock` of the record before. -/
theorem unlock_prefix_exact {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView ×
      AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : unlockPrefix input s = .ok args mid) :
    ∃ n realm ix progId escrow owner ownerTok mint vault escAuth tokProg amt dec bump,
      args = (tokProg, vault, mint, ownerTok, escAuth, amt, dec, AccountView.keyPtr realm, bump) ∧
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok ownerTok s ∧
      AccountView.nextCursor ownerTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok escAuth s ∧
      AccountView.nextCursor escAuth s = .ok tokProg s ∧
      0 < amt.toNat ∧
      (SpanValid (AccountView.dataPtr escrow) VoteEscrow.size →
        (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC ∧
        (VoteEscrow.read s (AccountView.dataPtr escrow)).realm = readPubkey s (AccountView.keyPtr realm) ∧
        (VoteEscrow.read s (AccountView.dataPtr escrow)).owner = readPubkey s (AccountView.keyPtr owner) ∧
        amt.toNat ≤ (VoteEscrow.read s (AccountView.dataPtr escrow)).amount.toNat ∧
        VoteEscrow.read mid (AccountView.dataPtr escrow) =
          govUnlock (VoteEscrow.read s (AccountView.dataPtr escrow)) amt) :=
  AbstractGovVaultStepC.unlockPrefix_post_escrow hLo hHi h

/-- Op 2 (`UnlockVoteCoins`), committed chain: escrow bytes and both SPL balances move by one `amt`. -/
theorem unlock_commit_exact {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∃ (hLen8 : 8 ≤ metas.length) (amt : UInt64),
      0 < amt.toNat ∧
      amt.toNat ≤ (VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data).amount.toNat ∧
      VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data =
        govUnlock (VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data) amt ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[5]'(by omega)).key =
        splTokenAmount c (metas[5]'(by omega)).key - amt ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[3]'(by omega)).key =
        splTokenAmount c (metas[3]'(by omega)).key + amt ∧
      (∀ k, (metas[1]'(by omega)).key ≠ k → (metas[3]'(by omega)).key ≠ k →
        (metas[5]'(by omega)).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  obtain ⟨hLen8, amt, hPos, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h5, h3, -, -, -, -,
    ⟨-, -, -, hLe, hPost⟩, hFr⟩ := AbstractGovUnlockCpiPost.unlock_cpi_bundle hR hB hOk
  exact ⟨hLen8, amt, hPos, hLe, hPost, h5, h3, hFr⟩

/-- Op 1 (`LockVoteCoins amt`), prefix state: the escrow record is `govLock` of the record before. A live
    escrow is bound to `(realm, voter)` and its top-up does not overflow. -/
theorem lock_prefix_exact {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : lockPrefix input s = .ok args mid) :
    ∃ n realm ix progId escrow voter voterTok mint vault tokProg amt dec,
      args = (tokProg, voterTok, mint, vault, voter, amt, dec) ∧
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok voter s ∧
      AccountView.nextCursor voter s = .ok voterTok s ∧
      AccountView.nextCursor voterTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok tokProg s ∧
      0 < amt.toNat ∧
      (SpanValid (AccountView.dataPtr escrow) VoteEscrow.size →
        STACK_MEM_HI.toNat ≤ (AccountView.keyPtr realm).toNat →
        (AccountView.keyPtr realm).toNat + 32 < 2 ^ 64 →
        STACK_MEM_HI.toNat ≤ (AccountView.keyPtr voter).toNat →
        (AccountView.keyPtr voter).toNat + 32 < 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr realm) 32 →
        spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr voter) 32 →
        ((VoteEscrow.read s (AccountView.dataPtr escrow)).magic ≠ 0 →
          (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC ∧
          (VoteEscrow.read s (AccountView.dataPtr escrow)).realm = readPubkey s (AccountView.keyPtr realm) ∧
          (VoteEscrow.read s (AccountView.dataPtr escrow)).owner = readPubkey s (AccountView.keyPtr voter) ∧
          (VoteEscrow.read s (AccountView.dataPtr escrow)).amount.toNat + amt.toNat < 2 ^ 64) ∧
        VoteEscrow.read mid (AccountView.dataPtr escrow) =
          govLock (VoteEscrow.read s (AccountView.dataPtr escrow)) (readPubkey s (AccountView.keyPtr realm))
            (readPubkey s (AccountView.keyPtr voter)) amt) := by
  obtain ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, tokProg, amt, dec, hArgs, hParse, hc0,
    hc1, hc2, hc3, hc4, hc5, hPos, hEsc⟩ := AbstractGovVaultStepB.lockPrefix_post_escrow hLo hHi h
  exact ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, tokProg, amt, dec, hArgs, hParse, hc0,
    hc1, hc2, hc3, hc4, hc5, hPos, fun hSp hRLo hRNW hVLo hVNW hDjR hDjV =>
      govLock_of_branches (hEsc hSp hRLo hRNW hVLo hVNW hDjR hDjV)⟩

/-- Op 1 (`LockVoteCoins`), committed chain: escrow bytes are `govLock` of the bytes before, for realm
    `metas[0]` and owner `metas[2]`, and the vault balance grows by the same `amt`. -/
theorem lock_commit_exact {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∃ (hLen7 : 7 ≤ metas.length) (amt : UInt64),
      0 < amt.toNat ∧
      VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data =
        govLock (VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data)
          (metas[0]'(by omega)).key (metas[2]'(by omega)).key amt ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[5]'(by omega)).key =
        splTokenAmount c (metas[5]'(by omega)).key + amt ∧
      (∀ k, (metas[1]'(by omega)).key ≠ k → (metas[3]'(by omega)).key ≠ k →
        (metas[5]'(by omega)).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  obtain ⟨hLen7, amt, hPos, -, -, -, -, -, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, hEsc, hFr⟩ :=
    AbstractGovVaultStepB2.lock_cpi_bundle hR hB hOk
  exact ⟨hLen7, amt, hPos, (govLock_of_branches hEsc).2, h5, hFr⟩

/-- Op 4 (`CastVote`), canonical bundle: the handler runs and leaves `govVoteEscrow` / `govVoteProposal`. -/
theorem vote_exact {cfg : GovRealmCfg}
    {propKey escrowKey voteRecKey ownerKey : Pubkey} {c : Chain} {vBump : UInt8}
    (b : TxSlotBundle c (castVoteMetas propKey escrowKey voteRecKey ownerKey)
      [ownerKey] castVoteIx cfg.govProg 4)
    (nd : ∀ i : Fin 4, b.nonDup i = true)
    (hPOwn : (c.acctOrEmpty propKey).owner = cfg.govProg)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat)
    (hPMag : (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC)
    (hPRealm : (GovProposal.readBytes (c.acctOrEmpty propKey).data).realm = cfg.realmKey)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hVOwn : (c.acctOrEmpty voteRecKey).owner = cfg.govProg)
    (hVSz : (c.acctOrEmpty voteRecKey).data.size = VoteRecord.size.toNat)
    (hVMag : (VoteRecord.readBytes (c.acctOrEmpty voteRecKey).data).magic = 0)
    (hVPda : tryFindPda (u32ToLeBytes TAG_GOV_VOTE ++ pubkeyToBytes propKey ++ pubkeyToBytes ownerKey)
      (pubkeyToBytes cfg.govProg) = some (pubkeyToBytes voteRecKey, vBump))
    (hOpen : c.slot.toNat < (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat)
    (hPos : 0 < (escrowAmount c escrowKey).toNat)
    (hYesFit : (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes.toNat +
      (escrowAmount c escrowKey).toNat < 2 ^ 64) :
    ∃ sPost,
      handleCastVote ACC_MEM_LO b.sPre = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      VoteEscrow.read sPost (b.dataPtr 1) = govVoteEscrow (escrowRecord c escrowKey)
        (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot ∧
      GovProposal.read sPost (b.dataPtr 0) =
        govVoteProposal (GovProposal.readBytes (c.acctOrEmpty propKey).data) (escrowAmount c escrowKey) :=
  castVote_state_exec b nd hPOwn hPSz hPMag hPRealm hE hVOwn hVSz hVMag hVPda hOpen hPos hYesFit

end Percolator.Verify.AbstractExactCompanionSpecGov
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCompanionSpecGov."
