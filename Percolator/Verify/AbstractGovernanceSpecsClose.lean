import Percolator.Verify.AbstractGovernanceSpecsVote
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.StructFrameAuto
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-- A successful `CreateProposal` requires the fresh proposal account to sign. -/
theorem createProposal_requires_prop_signer (input : Ptr) (s s' : SvmState)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      s.readU8 (prop + ABI.accIsSignerOffset) ≠ 0 := by
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h 20
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, hreq_7⟩
/-- A successful `CreateProposal` writes only the realm and the fresh proposal. -/
theorem gov_createProposal_writes_only_realm_and_proposal (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    CpiHandlerFree (handleCreateProposal input) ∧ ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      (SpanValid (dataPtr realm) GovRealm.size → SpanValid (dataPtr prop) GovProposal.size →
        WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)]) := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCreateProposal checkRec checkSized at h
  svm_symexec h
  exact ⟨_, _, _, _, prop, hparse, hcursor, fun validRealm validProp => by close_writes_only hframe⟩
/-- What a successful `LockVoteCoins` checked in `s` and credited in `mid` (the state handed to the transfer):
    the voter signed, the destination is the vault pinned in the realm, an existing escrow belongs to the voter,
    and the escrow grows by exactly `amount` while an existing lock slot and owner are unchanged. A fresh escrow
    (`magic = 0`) is stamped with the escrow magic, an open lock slot and the realm key, whatever its other bytes
    held. On both paths the owner recorded in `mid` is the signing voter's key. -/
abbrev Locked (s mid : SvmState) (realm escrow voter vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let e' := VoteEscrow.read mid (dataPtr escrow)
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
  (e.magic = 0 → s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) ∧
  (GovRealm.read s (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault) ∧ 0 < amount.toNat ∧
  (e.magic ≠ 0 → e.owner = readPubkey s (keyPtr voter)) ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    e'.amount.toNat = (if e.magic = 0 then 0 else e.amount.toNat) + amount.toNat ∧
    (e.magic ≠ 0 → e'.owner = e.owner ∧ e'.unlockSlot = e.unlockSlot) ∧
    (e.magic = 0 → e'.magic = GOV_ESCROW_MAGIC ∧ e'.unlockSlot = 0) ∧
    (spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr voter) 32 → AboveStack (keyPtr voter) 32 →
      VoteEscrow.get_owner (dataPtr escrow) mid = .ok (readPubkey s (keyPtr voter)) mid ∧
      e'.owner = readPubkey s (keyPtr voter)) ∧
    (e.magic = 0 → spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr realm) 32 →
      AboveStack (keyPtr realm) 32 → e'.realm = readPubkey s (keyPtr realm)) ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_lock_credits_exact_amount (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ lockPrefix input s = .ok args mid ∧
      args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount at pre
  svm_symexec +split pre
  all_goals
    subst hret
    refine ⟨_, _, _, _, escrow, voter, voterTok, mint, vault, _, mid, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, hreq_7, by grind [VoteEscrow.read], hkey_1,
      UInt64.lt_iff_toNat_lt.mp hreq_12, by grind [VoteEscrow.read], fun valid => ?_⟩
  · rw [ite_eq_left (beq_iff_eq.mpr hc)] at hs₆
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount = 0 + s.readU64 (ix.ptr + 1) := by
      svm_struct_update
    have tail : ∀ y, ¬ (SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) → mid.mem y = s₄.mem y := fun y out => by
      simp [hs₆, hs₅, SymExec.mem_writeU64_of_not_wspan, not_or.mp out]
    refine ⟨by grind [VoteEscrow.read], fun live => (live hc).elim, fun _ => ⟨by svm_struct_update,
      by svm_struct_update⟩, fun apart above => ?_, fun _ apart above => ?_, by close_writes_only hframe⟩
    · have owner := copied_key_then_kept valid (by decide) apart above hHi hframe (fun x w => by
        rcases w with (((w | w) | w) | w) | w
        all_goals exact inSpan_of_field valid (by decide) w) hcopy_1 tail fun y w => by
        rcases w with w | w
        all_goals exact field_misses_key valid (by decide) (by decide) (by decide) w
      exact ⟨(get_owner_reads ..).trans (congrArg (SvmStep.ok · mid) owner), owner⟩
    have sp : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe (hs₂ ▸ Nat.le_trans hF₁.spLe hHi)
    refine copied_key_then_kept (W₂ := fun y => y.toNat < STACK_MEM_HI.toNat ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.ownerOff) 32 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) valid (by decide) apart above hHi hframe
      (fun x w => ?_) hcopy (fun y out => (tail y fun w => out (.inr (.inr w))).trans (hF₄.mem y fun bad =>
        out (bad.elim (fun low => .inl (Nat.lt_of_lt_of_le low sp)) fun w => .inr (.inl w)))) fun y w => ?_
    · rcases w with (((w | w) | w) | w) | w
      all_goals exact inSpan_of_field valid (by decide) w
    · rcases w with low | w | w | w
      · exact ⟨.inl low, below_misses_key valid (by decide) low⟩
      all_goals exact field_misses_key valid (by decide) (by decide) (by decide) w
  · rw [ite_eq_right (mt beq_iff_eq.mp hc)] at hs₂
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount =
        (VoteEscrow.read s (dataPtr escrow)).amount + s.readU64 (ix.ptr + 1) := by svm_struct_update
    have owned : (VoteEscrow.read mid (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
      svm_struct_update
    exact ⟨by grind [VoteEscrow.read], fun _ => ⟨owned, by svm_struct_update⟩, fun fresh => (hc fresh).elim,
      by grind [get_owner_reads, VoteEscrow.read], fun fresh => (hc fresh).elim, by close_writes_only hframe⟩
theorem gov_lock_fresh_escrow_requires_escrow_signer (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧
      nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧
      nextCursor mint s = .ok vault s ∧
      lockPrefix input s = .ok args mid ∧
      ((VoteEscrow.read s (dataPtr escrow)).magic = 0 →
        s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) := by
  obtain ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, locked⟩ :=
    gov_lock_credits_exact_amount input s s' hLo hHi h
  exact ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, by grind⟩
theorem gov_closeVoteEscrow_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteEscrow input s = .ok () s') :
    ∃ n escrow ix progId owner dest target pre,
      parseIxOnly input s = .ok (n, escrow, ix, progId) s ∧
      nextCursor escrow s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).owner = readPubkey s (keyPtr owner) ∧
      (VoteEscrow.read s (dataPtr escrow)).amount = 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).unlockSlot.toNat ≤ s.slot.toNat ∧
      DrainTargetChoice pre owner dest target 1 ∧
      (SpanValid (dataPtr escrow) VoteEscrow.size →
        (VoteEscrow.read pre (dataPtr escrow)).amount = 0 ∧
        (VoteEscrow.read pre (dataPtr escrow)).unlockSlot = 0) ∧
      drainClosedAccount escrow target pre = .ok () s' := by
  unfold handleCloseVoteEscrow checkRec resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨n, escrow, _, progId, owner, dest, _, s₃, hparse, hcursor, hcursor_1, hreq_5, hkey, hreq_6,
      UInt64.le_iff_toNat_le.mp hreq_7, by simp [DrainTargetChoice], fun valid => ⟨by svm_field_eq, by svm_field_eq⟩, h⟩
theorem gov_closeVoteRecord_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteRecord input s = .ok () s') :
    ∃ n voteRec ix progId prop voter dest target entry pre,
      parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      nextCursor voteRec s = .ok prop s ∧
      nextCursor prop s = .ok voter s ∧
      nextCursor voter s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      entry.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteRecord.read entry (dataPtr voteRec)).voter = readPubkey entry (keyPtr voter) ∧
      AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
      DrainTargetChoice pre voter dest target 2 ∧
      (((readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (((VoteRecord.read entry (dataPtr voteRec)).realm = (GovProposal.read entry (dataPtr prop)).realm ∧
            (VoteRecord.read entry (dataPtr voteRec)).proposalId =
              (GovProposal.read entry (dataPtr prop)).proposalId) →
          (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat ≤ entry.slot.toNat)) ∨
        (readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
        (entry.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
          entry.readU64 (prop + ABI.accLamportsOffset) = 0)) ∧
      (VoteRecord.read pre (dataPtr voteRec)).voted = 0 ∧
      drainClosedAccount voteRec target pre = .ok () s' := by
  unfold handleCloseVoteRecord checkRec checkPdaKey resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨_, _, _, _, prop, voter, dest, _, s₁, _, hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6,
      by simpa [VoteRecord.read] using hreq_7, atCanonicalPda hF₁ hHi hderivePda hreq_4, by simp [DrainTargetChoice],
      by grind [VoteRecord.read, GovProposal.read, UInt64.le_iff_toNat_le], by svm_struct_update, h⟩
theorem gov_closeProposal_drains_after_finalize_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseProposal input s = .ok () s') :
    ∃ n prop ix progId realm dest pre,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok dest s ∧
      (GovProposal.read s (dataPtr prop)).realm = readPubkey s (keyPtr realm) ∧
      ((GovProposal.read s (dataPtr prop)).passed = 0 ∨
        (GovProposal.read s (dataPtr prop)).actionKind = 3) ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat ≤ s.slot.toNat ∧
      drainClosedAccount prop dest pre = .ok () s' := by
  unfold handleCloseProposal finalizeEndSlot checkRec at h
  svm_symexec h
  exact ⟨n, prop, _, progId, realm, dest, _, hparse, hcursor, hcursor_1, hkey, hreq_8,
    by grind [GovProposal.read, GovRealm.read], by grind [GovProposal.read, GovRealm.read], h⟩
theorem gov_closeVoteRecord_later_slots_cannot_cast
    (inputClose inputCast : Ptr) (sClose sClose' sCast sCast' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoCast : 145 ≤ sCast.stackSp.toNat) (hHiCast : sCast.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseVoteRecord inputClose sClose = .ok () sClose')
    (cast : handleCastVote inputCast sCast = .ok () sCast') :
    ∃ nClose voteRecClose ixClose progIdClose propClose voterClose destClose entryClose
      nCast propCast ixCast progIdCast escrowCast voteRecCast voterCast,
      parseIxOnly inputClose sClose = .ok (nClose, voteRecClose, ixClose, progIdClose) sClose ∧
      nextCursor voteRecClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok voterClose sClose ∧
      nextCursor voterClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputCast sCast = .ok (nCast, propCast, ixCast, progIdCast) sCast ∧
      nextCursor propCast sCast = .ok escrowCast sCast ∧
      nextCursor escrowCast sCast = .ok voteRecCast sCast ∧
      nextCursor voteRecCast sCast = .ok voterCast sCast ∧
      (((readPubkey entryClose (ownerPtr propClose) = readPubkey entryClose progIdClose ∧
          entryClose.readU64 (propClose + ABI.accDataLenOffset) = GovProposal.size ∧
          entryClose.readU32 (dataPtr propClose + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).realm =
          (GovProposal.read entryClose (dataPtr propClose)).realm ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).proposalId =
          (GovProposal.read entryClose (dataPtr propClose)).proposalId) →
        sClose.slot.toNat ≤ sCast.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sCast (dataPtr propCast)).votingEndSlot →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, hCloseInfo, -, -⟩ :=
    gov_closeVoteRecord_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, _, _, _, _, _, _, _, hpCast, hh1, hh2, hh3, hCastInfo⟩ :=
    gov_castVote_no_double_vote_and_locks_past_end inputCast sCast sCast' hLoCast hHiCast cast
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpCast, hh1, hh2, hh3,
    by grind [hEntryClose.slotEq]⟩
theorem gov_closeProposal_later_slots_cannot_finalize
    (inputClose inputFin : Ptr) (sClose sClose' sFin sFin' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoFin : 41 ≤ sFin.stackSp.toNat) (hHiFin : sFin.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseProposal inputClose sClose = .ok () sClose')
    (fin : handleFinalizeProposal inputFin sFin = .ok () sFin') :
    ∃ nClose propClose ixClose progIdClose realmClose destClose
      nFin propFin ixFin progIdFin realmFin mintFin,
      parseIxOnly inputClose sClose = .ok (nClose, propClose, ixClose, progIdClose) sClose ∧
      nextCursor propClose sClose = .ok realmClose sClose ∧
      nextCursor realmClose sClose = .ok destClose sClose ∧
      parseIxOnly inputFin sFin = .ok (nFin, propFin, ixFin, progIdFin) sFin ∧
      nextCursor propFin sFin = .ok realmFin sFin ∧
      nextCursor realmFin sFin = .ok mintFin sFin ∧
      (sClose.slot.toNat ≤ sFin.slot.toNat →
        (GovProposal.read sClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sFin (dataPtr propFin)).votingEndSlot →
        (GovRealm.read sClose (dataPtr realmClose)).votingPeriodSlots =
          (GovRealm.read sFin (dataPtr realmFin)).votingPeriodSlots →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, hpClose, hc1, hc2, -, -, -, hCloseLate, -⟩ :=
    gov_closeProposal_drains_after_finalize_window inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, _, _, _, _, _, _, hpFin, hf1, hf2, hFinInfo⟩ :=
    gov_finalize_requires_strict_majority_and_window inputFin sFin sFin' hLoFin hHiFin fin
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hpFin, hf1, hf2, by grind⟩
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
