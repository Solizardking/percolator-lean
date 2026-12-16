import Percolator.Verify.AbstractGovernanceSpecsFrame
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-! ## 4. Record allocation: System-program calls only -/
/-- One System-program call: the trace grows by one invocation whose program key is `sysProg.key`. -/
abbrev SystemCall (sysProg : AccountView) (spent : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat - spent ≤ t.stackSp.toNat ∧ ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ inv.progKeyPtr = keyPtr sysProg
set_option hygiene false in
/-- Closes `SystemCall` after `svm_symexec`: the preparation writes keep the CPI trace and the stack pointer of
    the allocation, and the successful invocation appends one entry whose program key is the header's. -/
local macro "system_call " defs:ident* : tactic => `(tactic| (
  unfold $defs* at run
  svm_symexec run
  repeat cases ‹_ = SvmStep.ok () _›
  subst_vars
  have sp : (s.stackSp - _).toNat - 0 ≤ _ := hstack.1
  exact ⟨by omega, _, (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hcpi).1 rfl,
    (memReadU64_eq_readU64 ..).trans hwriteInstruction_1.program⟩))
theorem transfer_trace {sysProg a b : AccountView} {l : UInt64} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (run : systemTransfer sysProg a b l s = .ok () t) : SystemCall sysProg 200 s t := by
  system_call systemTransfer
theorem allocate_trace {sysProg a : AccountView} {size seeds : UInt64} {s t : SvmState}
    (room : 144 ≤ s.stackSp.toNat) (run : Token2022.systemAllocateWithSeeds sysProg a size seeds 4 s = .ok () t) :
    SystemCall sysProg 144 s t := by
  system_call Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup
theorem assign_trace {sysProg a : AccountView} {owner seeds : UInt64} {s t : SvmState}
    (room : 168 ≤ s.stackSp.toNat) (run : Token2022.systemAssignWithSeeds sysProg a owner seeds 4 s = .ok () t) :
    SystemCall sysProg 168 s t := by
  system_call Token2022.systemAssignWithSeeds Token2022.writeSignerGroup
/-- `allocTail` invokes only the System program: every invocation it appends to the CPI trace names
    `sysProg.key` as its program. -/
theorem allocTail_system_only {payer acc sysProg : AccountView} {progId buf : Ptr} {size lamports : UInt64}
    {s t : SvmState} (room : 512 ≤ s.stackSp.toNat)
    (run : allocTail payer acc sysProg progId size lamports buf s = .ok () t) :
    ∃ invs, t.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg := by
  unfold allocTail at run
  split at run
  · obtain ⟨_, u, paid, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp, inv, grown, prog⟩ := transfer_trace (by omega) paid
    obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
    obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
    exact ⟨[inv, inv₂, inv₃], by simp [*], by simp [*]⟩
  · obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
    obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
    exact ⟨[inv₂, inv₃], by simp [*], by simp [*]⟩
/-- What a successful record allocation checked in `s`, left untouched up to `mid` (the state handed to the
    System program) and invoked up to `s'`. The System program is pinned by its all-zero key, the record sits at
    the canonical program address of `[tag, k1, k2]`, the prefix writes no byte of the account input region (no
    realm, escrow, config, pool or token account) and invokes nothing, and every invocation of the whole
    instruction names `sysProg.key` as its program: no token-program call, so no `MintTo` and no transfer. -/
abbrev Allocated (s mid s' : SvmState) (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr)
    (len : UInt64) : Prop :=
  accKey s sysProg = systemProgId ∧ AtCanonicalPda s acc progId tag k1 k2 len ∧ WritesOnly s mid [] ∧
  mid.cpiTrace = s.cpiTrace ∧
  ∃ invs, s'.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg
theorem allocated {payer acc sysProg : AccountView} {progId k1 k2 buf : Ptr} {tag : UInt32}
    {len size lamports : UInt64} {s mid s' : SvmState} (hLo : 616 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pre : allocPrefix acc sysProg progId tag k1 k2 len s = .ok buf mid)
    (tail : allocTail payer acc sysProg progId size lamports buf mid = .ok () s') :
    Allocated s mid s' acc sysProg progId tag k1 k2 len := by
  have run := pre
  unfold allocPrefix at pre run
  svm_symexec pre
  obtain ⟨-, run⟩ := SymExec.step_checkSystemProg run
  obtain ⟨b, u, derive, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  have quiet : mid.cpiTrace = s.cpiTrace := hpost ▸ derivePda_trace ⟨by omega, hHi⟩ derive
  obtain ⟨invs, grown, prog⟩ := allocTail_system_only (Nat.le_trans (by omega) hstack.1) tail
  exact ⟨hsysProg, atCanonicalPda (len := len) hF₁ hHi hderivePda hreq,
    fun x high _ => input_mem_kept hF₁ hHi x (by omega), quiet, invs, quiet ▸ grown, prog⟩
theorem drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold drainClosedAccount at h
  svm_symexec h
  have _redundant := hAccMagicDisj
  rw [← UInt64.add_zero (dataPtr acc)] at hDestMagicDisj ⊢
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
abbrev DrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
/-- What a successful `FinalizeProposal` checked in `s` and wrote in `s'`. -/
abbrev Finalized (s s' : SvmState) (prop realm mint : AccountView) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max p.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  p.realm = readPubkey s (keyPtr realm) ∧ r.mint = readPubkey s (keyPtr mint) ∧
  p.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧ p.actionKind ≠ 3 ∧ p.passed = 0 ∧
  supply < 2 * p.yesVotes.toNat ∧ supply / 2 < p.yesVotes.toNat ∧
  (SpanValid (dataPtr prop) GovProposal.size → GovProposal.read s' (dataPtr prop) = { p with passed := 1 } ∧
    WritesOnly s s' [(dataPtr prop, GovProposal.size)])
theorem gov_finalize_requires_strict_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleFinalizeProposal input s = .ok () s') :
    CpiHandlerFree (handleFinalizeProposal input) ∧ ∃ n prop ix progId realm mint,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleFinalizeProposal checkRec at h
  svm_symexec h
  have majority := (strictMajority_iff ..).mp hreq_12
  exact ⟨_, _, _, _, _, _, hparse, hcursor, hcursor_1, hkey, hkey_1, hadd,
    MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_9, hreq_10, hreq_11, majority,
    Nat.div_lt_of_lt_mul majority, fun valid => ⟨by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `VetoProposal` checked in `s` and wrote in `s'`. -/
abbrev Vetoed (s s' : SvmState) (vetoProp origProp realm mint : AccountView) : Prop :=
  let vp := GovProposal.read s (dataPtr vetoProp)
  let op := GovProposal.read s (dataPtr origProp)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max vp.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  readPubkey s (keyPtr vetoProp) ≠ readPubkey s (keyPtr origProp) ∧
  vp.realm = readPubkey s (keyPtr realm) ∧ op.realm = readPubkey s (keyPtr realm) ∧
  r.mint = readPubkey s (keyPtr mint) ∧ vp.actionKind = 3 ∧ op.actionKind ≠ 3 ∧
  vp.targetKey = readPubkey s (keyPtr origProp) ∧ vp.passed = 0 ∧ op.passed = 1 ∧
  vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧
  0 < supply ∧ supply / 2 < vp.yesVotes.toNat ∧
  min op.yesVotes.toNat (supply - 1) < vp.yesVotes.toNat ∧
  (SpanValid (dataPtr vetoProp) GovProposal.size →
    SpanValid (dataPtr origProp) GovProposal.size →
    spansDisjoint (dataPtr vetoProp) GovProposal.size (dataPtr origProp) GovProposal.size →
    GovProposal.read s' (dataPtr vetoProp) = { vp with passed := 1 } ∧
    GovProposal.read s' (dataPtr origProp) = { op with passed := 2 } ∧
    WritesOnly s s' [(dataPtr vetoProp, GovProposal.size), (dataPtr origProp, GovProposal.size)])
theorem gov_veto_requires_strict_veto_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoProposal input s = .ok () s') :
    CpiHandlerFree (handleVetoProposal input) ∧ ∃ n vetoProp ix progId origProp realm mint,
      parseIxOnly input s = .ok (n, vetoProp, ix, progId) s ∧
      nextCursor vetoProp s = .ok origProp s ∧ nextCursor origProp s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Vetoed s s' vetoProp origProp realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleVetoProposal finalizeEndSlot checkRec at h
  svm_symexec h
  have hmaj := (strictVetoMajority_iff ..).mp hreq_19
  exact ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_12, hkey, hkey_1, hkey_2, hreq_14,
    hreq_15, hkey_3, hreq_16, hreq_17, hadd, MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_18,
    hmaj.1, hmaj.2.1, hmaj.2.2, fun validVp validOp apart =>
      ⟨by svm_struct_update, by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `CastVote` checked in `s` and wrote in `s'`. The vote record sits at the canonical address
    of `[TAG_GOV_VOTE, prop.key, voter.key]`, so a voter has exactly one record per proposal. The signer is the
    escrow owner, the escrow keeps its `amount` and `owner`, and its lock moves to exactly
    `max(unlockSlot, votingEndSlot)`. -/
abbrev VoteCast (s s' : SvmState) (prop escrow voteRec voter : AccountView) (progId : Ptr) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let e := VoteEscrow.read s (dataPtr escrow)
  let v := VoteRecord.read s (dataPtr voteRec)
  let vMagic := s.readU32 (dataPtr voteRec + VoteRecord.magicOff)
  let sameProp := vMagic == GOV_VOTE_MAGIC && decide (v.realm = p.realm) && v.proposalId == p.proposalId
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr voter) ∧ e.realm = p.realm ∧
  s.slot.toNat < p.votingEndSlot.toNat ∧ 0 < e.amount.toNat ∧
  (vMagic = 0 ∨ vMagic = GOV_VOTE_MAGIC) ∧ (sameProp = false ∨ v.voted = 0) ∧
  AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
  (SpanValid (dataPtr prop) GovProposal.size → SpanValid (dataPtr escrow) VoteEscrow.size →
    SpanValid (dataPtr voteRec) VoteRecord.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr escrow) VoteEscrow.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr prop) GovProposal.size →
    spansDisjoint (dataPtr escrow) VoteEscrow.size (dataPtr prop) GovProposal.size →
    (VoteRecord.read s' (dataPtr voteRec)).voted = 1 ∧
    (VoteEscrow.read s' (dataPtr escrow)).unlockSlot.toNat = max e.unlockSlot.toNat p.votingEndSlot.toNat ∧
    (VoteEscrow.read s' (dataPtr escrow)).amount = e.amount ∧
    (VoteEscrow.read s' (dataPtr escrow)).owner = e.owner ∧
    (GovProposal.read s' (dataPtr prop)).yesVotes.toNat = p.yesVotes.toNat + e.amount.toNat ∧
    WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (dataPtr prop, GovProposal.size)])
theorem gov_castVote_no_double_vote_and_locks_past_end (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    CpiHandlerFree (handleCastVote input) ∧ ∃ n prop ix progId escrow voteRec voter,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok escrow s ∧
      nextCursor escrow s = .ok voteRec s ∧ nextCursor voteRec s = .ok voter s ∧
      VoteCast s s' prop escrow voteRec voter progId := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCastVote checkRec checkSized checkPdaKey at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_7, hkey,
    hreq_13, hF₁.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, UInt64.lt_iff_toNat_lt.mp hreq_18, hreq_15,
    by simpa [VoteRecord.read, GovProposal.read] using hreq_16,
    atCanonicalPda hF₁ hHi hderivePda hreq_14, fun validProp validEscrow validRec _ _ _ => ?_⟩
  exact ⟨by svm_struct_update, (congrArg UInt64.toNat (by svm_struct_update)).trans (maxU64_toNat ..),
    by svm_struct_update, by svm_struct_update,
    (congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_add_eq hadd), by close_writes_only hframe⟩
/-- What a successful `UnlockVoteCoins` checked in `s` before its only CPI. The last conjunct states the time
    separation from `CastVote`: once an escrow may exit, every proposal it voted on (`votingEnd ≤ unlockSlot`)
    is closed for voting (`CastVote` needs `nowSlot < votingEnd`). -/
abbrev Unlocked (s : SvmState) (realm escrow owner : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr owner) ∧
  e.realm = readPubkey s (keyPtr realm) ∧ e.unlockSlot.toNat ≤ s.slot.toNat ∧ 0 < amount.toNat ∧
  amount.toNat ≤ e.amount.toNat ∧ ∀ votingEnd : UInt64, votingEnd.toNat ≤ e.unlockSlot.toNat →
    ¬ s.slot.toNat < votingEnd.toNat
/-- Exit path of `UnlockVoteCoins`: the source is the vault pinned in the realm, the destination is a different,
    initialized token account of the realm mint chosen by the signing owner (its delegate and close authority
    are not inspected), and in `mid` (the state handed to the transfer) the escrow is debited by exactly
    `amount`, with `owner` and `unlockSlot` unchanged. The owner's signature and the time lock are the only
    conditions: no fee, no haircut, no pause flag and no quorum. -/
abbrev Exited (s mid : SvmState) (realm escrow ownerTok vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let r := GovRealm.read s (dataPtr realm)
  r.escrowVault = readPubkey s (keyPtr vault) ∧ readPubkey s (keyPtr vault) ≠ readPubkey s (keyPtr ownerTok) ∧
  readPubkey s (dataPtr ownerTok) = r.mint ∧ s.readU8 (dataPtr ownerTok + 108) = 1 ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    (VoteEscrow.read mid (dataPtr escrow)).amount.toNat + amount.toNat = e.amount.toNat ∧
    (VoteEscrow.read mid (dataPtr escrow)).owner = e.owner ∧
    (VoteEscrow.read mid (dataPtr escrow)).unlockSlot = e.unlockSlot ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_unlock_owner_only_and_disjoint_from_voting (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleUnlockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
      nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ unlockPrefix input s = .ok args mid ∧
      args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
      Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold unlockPrefix checkRec checkUserSplAccount at pre
  svm_symexec pre
  subst hret
  have unlocked := UInt64.le_iff_toNat_le.mp hreq_15
  exact ⟨_, _, _, _, escrow, owner, ownerTok, mint, vault, _, mid, hparse, hcursor, hcursor_1,
    hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, rfl, ⟨hreq_7, hkey_1, hkey, unlocked,
      UInt64.lt_iff_toNat_lt.mp hreq_14, hsub, fun _ closed => Nat.not_lt.mpr (Nat.le_trans closed unlocked)⟩,
    hkey_3, hreq_9, hreq_12.trans hkey_2.symm, hreq_13, fun valid => ⟨((Nat.sub_eq_iff_eq_add hsub).mp
      ((congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_sub_eq hsub)).symm).symm,
      by svm_struct_update, by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `InitGovRealm` checked in `s` and pinned in `s'`: the mint has no freeze authority, the
    escrow vault is a token account of that mint with no delegate and no close authority, and its key is stored
    in the realm. -/
abbrev RealmPinned (s s' : SvmState) (realm mint vault : AccountView) : Prop :=
  s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (dataPtr vault) 165 → AboveStack (keyPtr mint) 32 →
    readPubkey s (dataPtr vault) = readPubkey s (keyPtr mint) ∧ s.readU32 (dataPtr vault + 72) = 0 ∧
    s.readU32 (dataPtr vault + 129) = 0) ∧
  (SpanValid (dataPtr realm) GovRealm.size → WritesOnly s s' [(dataPtr realm, GovRealm.size)] ∧
    (spansDisjoint (dataPtr realm) GovRealm.size (keyPtr vault) 32 → AboveStack (keyPtr vault) 32 →
      (GovRealm.read s' (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault)))
theorem gov_init_pins_unfreezable_single_vault (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitGovRealm input s = .ok () s') :
    ∃ n realm ix progId mint vault, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at h
  svm_symexec h
  refine ⟨_, _, _, _, mint, vault, hparse, hcursor, hcursor_1, hreq_9, fun aboveVault aboveMint => ?_,
    fun valid => ⟨by close_writes_only hframe, fun apart aboveKey => ?_⟩⟩
  · rw [← input_pubkey_kept hF₁ hHi ⟨aboveVault.1, by omega⟩,
      ← input_pubkey_kept hF₁ hHi aboveMint, ← input_u32_kept hF₁ hHi aboveVault (off := 72) (by decide),
      ← input_u32_kept hF₁ hHi aboveVault (off := 129) (by decide)]
    exact ⟨hreq_13, hreq_16, hreq_17⟩
  · exact copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x w => by
      rcases w with (((((w | w) | w) | w) | w) | w) | w
      all_goals exact inSpan_of_field valid (by decide) w) hcopy_1
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
