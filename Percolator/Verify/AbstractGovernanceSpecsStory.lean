import Percolator.Verify.AbstractGovernanceSpecsClose
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.StructFrameAuto
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm` needs a mint without freeze authority and a vault without delegate or close authority, and
       pins the vault key in the realm.
    2. `CreateProposal` is CPI-free and writes only the realm and the new proposal.
    3. `CastVote` is CPI-free, is signed by the escrow owner, keeps the escrow `amount` and `owner`, and moves
       its lock to exactly `max(unlockSlot, votingEndSlot)`.
    4. `FinalizeProposal` is CPI-free and writes only the proposal.
    5. `LockVoteCoins` is voter-signed, pays into the pinned vault, and credits the escrow by the exact amount,
       leaving an existing `owner` and `unlockSlot` unchanged. On a fresh and on an existing escrow alike,
       `VoteEscrow.get_owner` then returns the signing voter's key.
    6. `UnlockVoteCoins` needs only the escrow owner's signature and `nowSlot ≥ unlockSlot`, pays out of the pinned
       vault into a different initialized token account of the realm mint that the owner names (delegated and
       closeable accounts included), and debits the escrow by the exact amount.
    By `WritesOnly.escrow_kept`, every escrow record outside the listed writes keeps all its fields, so no
    instruction reduces another voter's `amount`, changes an `owner`, or moves another escrow's `unlockSlot`:
    the only write to `unlockSlot` of an existing escrow is the owner-signed `CastVote`. -/
theorem gov_participation_risk_free :
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitGovRealm input s = .ok () s' → ∃ n realm ix progId mint vault,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok mint s ∧
        nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCreateProposal input s = .ok () s' → CpiHandlerFree (handleCreateProposal input) ∧
        ∃ n realm ix progId prop, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
        nextCursor realm s = .ok prop s ∧ (SpanValid (dataPtr realm) GovRealm.size →
          SpanValid (dataPtr prop) GovProposal.size →
          WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)])) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCastVote input s = .ok () s' → CpiHandlerFree (handleCastVote input) ∧
        ∃ n prop ix progId escrow voteRec voter, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok escrow s ∧ nextCursor escrow s = .ok voteRec s ∧
        nextCursor voteRec s = .ok voter s ∧ VoteCast s s' prop escrow voteRec voter progId) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleFinalizeProposal input s = .ok () s' → CpiHandlerFree (handleFinalizeProposal input) ∧
        ∃ n prop ix progId realm mint, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok realm s ∧ nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleLockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow voter voterTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
        nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        lockPrefix input s = .ok args mid ∧ args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
        Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1))) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleUnlockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
        nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        unlockPrefix input s = .ok args mid ∧ args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧
        args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧ Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
        Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1))) :=
  ⟨gov_init_pins_unfreezable_single_vault, gov_createProposal_writes_only_realm_and_proposal,
    gov_castVote_no_double_vote_and_locks_past_end, gov_finalize_requires_strict_majority_and_window,
    gov_lock_credits_exact_amount, gov_unlock_owner_only_and_disjoint_from_voting⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation, voting and
    finalization are CPI-free, and the only CPI of `LockVoteCoins`/`UnlockVoteCoins` is the SDK's SPL
    `TransferChecked` (never `MintTo`), reached after a CPI-free prefix. `AllocVoteRecord` invokes only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) ∧
    CpiHandlerFree (lockPrefix input) ∧ CpiHandlerFree (unlockPrefix input) ∧
    handleLockVoteCoins input = (lockPrefix input >>= fun a =>
      tokenTransferChecked a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    handleUnlockVoteCoins input = (unlockPrefix input >>= fun a =>
      tokenTransferCheckedSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        TAG_GOV_ESCROW a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl, rfl⟩
/-- The escrow vault check is the destination check plus exactly three requirements: the token owner is the
    escrow authority, there is no delegate and there is no close authority. `UnlockVoteCoins` runs only the
    first line on the voter's destination, so a delegated or closeable token account is a valid exit. -/
theorem gov_unlock_destination_only_adds_vault_checks (tok tokProg : AccountView) (mintKey ownerKey : Ptr) :
    checkSplAccount tok tokProg mintKey ownerKey = (do
      checkUserSplAccount tok tokProg mintKey
      SolanaM.require (← pubkeyEq (dataPtr tok + 32) ownerKey) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 72) == 0) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 129) == 0) GErr.vaultMismatch) :=
  rfl
/-- `AllocVoteRecord` (op 6) checks the canonical vote record address and invokes only the System program.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `voteRec` at the canonical
    address of `["govr", proposalKey, voterKey]` and writes no account data (`Allocated`). The rest of the
    instruction is `allocTail`: SDK `Transfer`, `Allocate` and `Assign` calls, and every invocation in the CPI
    trace names `sysProg.key`. No token-program call exists on this path, so it cannot mint or move coins, and by
    `WritesOnly.escrow_kept` no `GovRealm` or `VoteEscrow` byte is written by the program. -/
theorem gov_allocVoteRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocVoteRecord input s = .ok () s') :
    CpiHandlerFree (allocVotePrefix input) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ∃ n payer ix progId voteRec sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok voteRec s ∧ nextCursor voteRec s = .ok sysProg s ∧
      allocVotePrefix input s = .ok args mid ∧ args.2.1 = voteRec ∧ args.2.2.1 = sysProg ∧
      Allocated s mid s' voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32 := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocVotePrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, ⟨⟩⟩ := (bind_ok_iff ..).mp pre
  exact ⟨_, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, allocated hLo hHi alloc tail⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow
    (`gov_participation_risk_free`, including the fresh-escrow owner readback of `Locked`), the single unfreezable
    vault covers every escrow at once (`gov_escrow_solvency_trace`), the exit destination needs no delegate or
    close-authority condition (`gov_unlock_destination_only_adds_vault_checks`), the program holds no mint
    authority or treasury (`gov_no_mint_authority_or_treasury`), and record allocation calls only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_unlock_destination_only_adds_vault_checks ∧ gov_no_mint_authority_or_treasury ∧
  gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: no vote counts twice. A vote needs the unused record at the one canonical address of
    `(proposal, voter)` and marks it, one key tuple has one canonical address, and allocating that record only
    calls the System program, which cannot reset a program-owned record. -/
story_theorem story_gov_no_vote_counts_twice := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins past the window end, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := gov_finalize_requires_strict_majority_and_window ∧
  strictMajority_iff ∧ gov_castVote_no_double_vote_and_locks_past_end ∧
  gov_unlock_owner_only_and_disjoint_from_voting
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
