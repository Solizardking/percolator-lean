import Percolator.Verify.TypedGovExecHelp

/-!
# Constructive `CastVote` (Op 4) State-Level Execution & Frame

Proves state-level execution of `GovernanceModule.handleCastVote` and `GovernanceModule.dispatch`
on the canonical 4-account bundle, producing an opaque post-state `sPost` with exact `VoteEscrow`
and `GovProposal` readbacks and a tight dirty-data-slot frame.
-/

namespace Percolator.Verify.TypedGovCastVoteRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp

/-- Canonical 4-account meta list for `CastVote` (op 4). -/
def castVoteMetas (propKey escrowKey voteRecKey ownerKey : Pubkey) : List TxAccMeta :=
  mkMetas [(propKey, true), (escrowKey, true), (voteRecKey, true), (ownerKey, false)]

/-- Canonical 1-byte instruction data `[4]` for `CastVote`. -/
def castVoteIx : ByteArray := ByteArray.mk #[4]

private theorem pubkeyCopy_in {base off sz src : UInt64} {s s' : SvmState}
    (hSp : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat)
    (h : LeanSVM.pubkeyCopy (base + off) src s = .ok () s') :
    MemStackOr s s' (inSpan base sz) := by
  have hS := hSp.2
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact pubkeyCopy_memStackOr_sub (fun x hx => by
    unfold inSpan at hx ⊢
    rw [hAdd, show (32 : UInt64).toNat = 32 from rfl] at hx
    omega) (by omega) h

private theorem castVote_writes_exec {sPre sClk : SvmState} {d0 d1 d2 k3 : UInt64}
    {pRec : GovProposal} {eRec : VoteEscrow}
    (hSp0 : SpanValid d0 GovProposal.size) (hSp1 : SpanValid d1 VoteEscrow.size)
    (hSp2 : SpanValid d2 VoteRecord.size)
    (hD12 : spansDisjoint d1 VoteEscrow.size d2 VoteRecord.size)
    (hD10 : spansDisjoint d1 VoteEscrow.size d0 GovProposal.size)
    (hD02 : spansDisjoint d0 GovProposal.size d2 VoteRecord.size)
    (hFrClk : MemStackOr sPre sClk (fun _ => False))
    (hPropRec : GovProposal.read sPre d0 = pRec)
    (hEscRec : VoteEscrow.read sPre d1 = eRec) :
    ∃ sPost,
      (do VoteRecord.set_magic d2 GOV_VOTE_MAGIC
          VoteRecord.set_voted d2 1
          VoteRecord.copy_realm d2 (d0 + GovProposal.realmOff)
          VoteRecord.set_proposalId d2 pRec.proposalId
          VoteRecord.copy_voter d2 k3
          VoteEscrow.set_unlockSlot d1 (maxU64 eRec.unlockSlot pRec.votingEndSlot)
          GovProposal.set_yesVotes d0 (pRec.yesVotes + eRec.amount)) sClk = .ok () sPost ∧
      MemStackOr sPre sPost (fun x =>
        (inSpan d2 VoteRecord.size x ∨ inSpan d1 VoteEscrow.size x) ∨ inSpan d0 GovProposal.size x) ∧
      VoteEscrow.read sPost d1 =
        { eRec with unlockSlot := maxU64 eRec.unlockSlot pRec.votingEndSlot } ∧
      GovProposal.read sPost d0 =
        { pRec with yesVotes := pRec.yesVotes + eRec.amount } := by
  let s1 := sClk.writeU32 (d2 + VoteRecord.magicOff) GOV_VOTE_MAGIC
  let s2 := s1.writeU8 (d2 + VoteRecord.votedOff) 1
  obtain ⟨s3, hs3⟩ := pubkeyCopy_ok (d2 + VoteRecord.realmOff) (d0 + GovProposal.realmOff) s2
  let s4 := s3.writeU64 (d2 + VoteRecord.proposalIdOff) pRec.proposalId
  obtain ⟨s5, hs5⟩ := pubkeyCopy_ok (d2 + VoteRecord.voterOff) k3 s4
  let s6 := s5.writeU64 (d1 + VoteEscrow.unlockSlotOff) (maxU64 eRec.unlockSlot pRec.votingEndSlot)
  let sPost := s6.writeU64 (d0 + GovProposal.yesVotesOff) (pRec.yesVotes + eRec.amount)
  have hTail :
      (do VoteRecord.set_magic d2 GOV_VOTE_MAGIC
          VoteRecord.set_voted d2 1
          VoteRecord.copy_realm d2 (d0 + GovProposal.realmOff)
          VoteRecord.set_proposalId d2 pRec.proposalId
          VoteRecord.copy_voter d2 k3
          VoteEscrow.set_unlockSlot d1 (maxU64 eRec.unlockSlot pRec.votingEndSlot)
          GovProposal.set_yesVotes d0 (pRec.yesVotes + eRec.amount)) sClk = .ok () sPost := by
    apply bind_step (rfl : VoteRecord.set_magic d2 GOV_VOTE_MAGIC sClk = .ok () s1)
    apply bind_step (rfl : VoteRecord.set_voted d2 1 s1 = .ok () s2)
    apply bind_step hs3
    apply bind_step (rfl : VoteRecord.set_proposalId d2 pRec.proposalId s3 = .ok () s4)
    apply bind_step hs5
    apply bind_step (rfl : VoteEscrow.set_unlockSlot d1 (maxU64 eRec.unlockSlot pRec.votingEndSlot) s5 = .ok () s6)
    exact (rfl : GovProposal.set_yesVotes d0 (pRec.yesVotes + eRec.amount) s6 = .ok () sPost)
  have hWrV : MemStackOr sPre s5 (inSpan d2 VoteRecord.size) :=
    memStackOr_trans_same (hFrClk.weaken fun _ => False.elim)
      (memStackOr_trans_same (memStackOr_writeU32_in hSp2 (by decide))
      (memStackOr_trans_same (memStackOr_writeU8_in hSp2 (by decide))
      (memStackOr_trans_same (pubkeyCopy_in hSp2 (by decide) hs3)
      (memStackOr_trans_same (memStackOr_writeU64_in hSp2 (by decide))
        (pubkeyCopy_in hSp2 (by decide) hs5)))))
  have hWr1 : MemStackOr s5 s6 (inSpan d1 VoteEscrow.size) := memStackOr_writeU64_in hSp1 (by decide)
  have hWr0 : MemStackOr s6 sPost (inSpan d0 GovProposal.size) := memStackOr_writeU64_in hSp0 (by decide)
  have hEsc5 : VoteEscrow.read s5 d1 = eRec :=
    (VoteEscrow.read_eq_of_mem_agree hSp1 (accUnchanged_of_disj hSp1 hD12 hWrV)).trans hEscRec
  have hEsc6 : VoteEscrow.read s6 d1 = { eRec with unlockSlot := maxU64 eRec.unlockSlot pRec.votingEndSlot } :=
    hEsc5 ▸ VoteEscrow.set_unlockSlot_read d1 (maxU64 eRec.unlockSlot pRec.votingEndSlot) hSp1
      (show VoteEscrow.set_unlockSlot d1 _ s5 = .ok () s6 from rfl)
  have hEscPost : VoteEscrow.read sPost d1 = { eRec with unlockSlot := maxU64 eRec.unlockSlot pRec.votingEndSlot } :=
    (VoteEscrow.read_eq_of_mem_agree hSp1 (accUnchanged_of_disj hSp1 hD10 hWr0)).trans hEsc6
  have hProp5 : GovProposal.read s5 d0 = pRec :=
    (GovProposal.read_eq_of_mem_agree hSp0 (accUnchanged_of_disj hSp0 hD02 hWrV)).trans hPropRec
  have hProp6 : GovProposal.read s6 d0 = pRec :=
    (GovProposal.read_eq_of_mem_agree hSp0 (accUnchanged_of_disj hSp0 (spansDisjoint_symm hD10) hWr1)).trans hProp5
  have hPropPost : GovProposal.read sPost d0 = { pRec with yesVotes := pRec.yesVotes + eRec.amount } :=
    hProp6 ▸ GovProposal.set_yesVotes_read d0 (pRec.yesVotes + eRec.amount) hSp0
      (show GovProposal.set_yesVotes d0 _ s6 = .ok () sPost from rfl)
  exact ⟨sPost, hTail, (hWrV.trans_union hWr1).trans_union hWr0, hEscPost, hPropPost⟩

theorem castVote_state_exec {cfg : GovRealmCfg}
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
      VoteEscrow.read sPost (b.dataPtr 1) = { escrowRecord c escrowKey with
        unlockSlot := maxU64 (escrowUnlockSlot c escrowKey)
          (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot } ∧
      GovProposal.read sPost (b.dataPtr 0) =
        { GovProposal.readBytes (c.acctOrEmpty propKey).data with
          yesVotes := (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes +
            escrowAmount c escrowKey } := by
  have hNext := (nextCursor_chain_ok b).1
  have hW0 : metaIsWritable (castVoteMetas propKey escrowKey voteRecKey ownerKey) propKey = true := by
    simp [castVoteMetas, mkMetas, metaIsWritable]
  have hW1 : metaIsWritable (castVoteMetas propKey escrowKey voteRecKey ownerKey) escrowKey = true := by
    simp [castVoteMetas, mkMetas, metaIsWritable]
  have hW2 : metaIsWritable (castVoteMetas propKey escrowKey voteRecKey ownerKey) voteRecKey = true := by
    simp [castVoteMetas, mkMetas, metaIsWritable]
  have hPropRec : GovProposal.read b.sPre (b.dataPtr 0) = GovProposal.readBytes (c.acctOrEmpty propKey).data :=
    readStruct b (i := 0) (nd 0) (svm_codec GovProposal) (Nat.le_of_eq hPSz.symm)
  have hEscRec : VoteEscrow.read b.sPre (b.dataPtr 1) = escrowRecord c escrowKey :=
    readStruct b (i := 1) (nd 1) (svm_codec VoteEscrow) (Nat.le_of_eq hE.size.symm)
  have hVoteRec : VoteRecord.read b.sPre (b.dataPtr 2) = VoteRecord.readBytes (c.acctOrEmpty voteRecKey).data :=
    readStruct b (i := 2) (nd 2) (svm_codec VoteRecord) (Nat.le_of_eq hVSz.symm)
  have hCheckP := checkRec_bundle b (i := 0) (nd 0) hPOwn hPSz (by decide) hPMag
  have hCheckE := checkRec_bundle b (i := 1) (nd 1) hE.ownerProg hE.size (by decide) hE.magic
  have hCheckV := checkSized_bundle b (i := 2) (nd 2) hW2 hVOwn hVSz
  have hSig3 : AccountView.isSigner (b.slotPtr 3) b.sPre = .ok true b.sPre := by
    have h : AccountView.isSigner (b.slotPtr 3) b.sPre = .ok (decide (ownerKey ∈ [ownerKey])) b.sPre :=
      (slotHeader b (i := 3) (nd 3)).isSigner
    simpa using h
  have hWrt0 : AccountView.isWritable (b.slotPtr 0) b.sPre = .ok true b.sPre :=
    hW0 ▸ (slotHeader b (i := 0) (nd 0)).isWritable
  have hWrt1 : AccountView.isWritable (b.slotPtr 1) b.sPre = .ok true b.sPre :=
    hW1 ▸ (slotHeader b (i := 1) (nd 1)).isWritable
  have hSameR : pubkeyEq (b.dataPtr 1 + VoteEscrow.realmOff) (b.dataPtr 0 + GovProposal.realmOff)
      b.sPre = .ok true b.sPre := by
    have h1 : readPubkey b.sPre (b.dataPtr 1 + VoteEscrow.realmOff) = cfg.realmKey :=
      (congrArg VoteEscrow.realm hEscRec).trans hE.realm
    have h0 : readPubkey b.sPre (b.dataPtr 0 + GovProposal.realmOff) = cfg.realmKey :=
      (congrArg GovProposal.realm hPropRec).trans hPRealm
    exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [h1, h0], rfl⟩
  have hReqOwn : VoteEscrow.require_owner (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 3))
      GErr.notOwner b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((congrArg VoteEscrow.owner hEscRec).trans hE.owner).trans
      ((slotHeader b (i := 3) (nd 3)).key).symm)
  have hK0 := keyPtr_bounds b (i := 0) (nd 0)
  have hK2 := keyPtr_bounds b (i := 2) (nd 2)
  have hK3 := keyPtr_bounds b (i := 3) (nd 3)
  have hPidBnd := progIdPtr_bounds b
  have hk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = propKey := (slotHeader b (i := 0) (nd 0)).key
  have hk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = ownerKey := (slotHeader b (i := 3) (nd 3)).key
  have hPidEq : readPubkey b.sPre b.progIdPtr = cfg.govProg :=
    serializeTx_progId_eq c _ [ownerKey] castVoteIx cfg.govProg b.hB
  have hPdaEq : tryFindPda (u32ToLeBytes TAG_GOV_VOTE ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 3)) (32 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes voteRecKey, vBump) := by
    rw [show (32 : UInt64).toNat = 32 from rfl, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hk0, hk3, hPidEq]
    exact hVPda
  obtain ⟨sPda, hPdaOk, hPdaSp, hPdaSl, -, -, -, -, -, -, hPdaFr⟩ :=
    checkPdaKey_ok (s := b.sPre) (acc := b.slotPtr 2) (progId := b.progIdPtr)
      (tag := TAG_GOV_VOTE) (k1 := AccountView.keyPtr (b.slotPtr 0))
      (k2 := AccountView.keyPtr (b.slotPtr 3)) (k2Len := 32) (expected := voteRecKey) (bump := vBump)
      (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide) (Nat.le_refl _)
      (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
      hK0.1 hK0.2 (Or.inr hK3.1) hK3.2 (by decide) hPidBnd.1 hPidBnd.2 hK2.1 hK2.2
      (slotHeader b (i := 2) (nd 2)).key hPdaEq
  have hPdaSp' : sPda.stackSp = STACK_MEM_HI - 104 := hPdaSp
  obtain ⟨sClk, hClkOk, -, hClkFr⟩ := getClockSlot_succeeds sPda
    (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide)
  have hFrClk : MemStackOr b.sPre sClk (fun _ => False) :=
    memStackOr_trans_same hPdaFr fun x hx => hClkFr x fun hin => by
      have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
      unfold inSpan at hin
      rw [hPdaSp'] at hin
      have : (STACK_MEM_HI - 104 - 40 : UInt64).toNat + (40 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by decide
      omega
  have hSp0 := dataPtr_spanValid b (i := 0) (nd 0) hPSz
  have hSp1 := dataPtr_spanValid b (i := 1) (nd 1) hE.size
  have hSp2 := dataPtr_spanValid b (i := 2) (nd 2) hVSz
  have s0 := slot_data_span (b := b) (i := 0) (nd 0) (w := GovProposal.size) (hPSz ▸ Nat.le_add_right _ _)
  have s1 := slot_data_span (b := b) (i := 1) (nd 1) (w := VoteEscrow.size) (hE.size ▸ Nat.le_add_right _ _)
  have s2 := slot_data_span (b := b) (i := 2) (nd 2) (w := VoteRecord.size) (hVSz ▸ Nat.le_add_right _ _)
  have hD12 := slots_disjoint s1 s2 (by decide) (nd 1) (nd 2)
  have hD10 := slots_disjoint s1 s0 (by decide) (nd 1) (nd 0)
  have hD02 := slots_disjoint s0 s2 (by decide) (nd 0) (nd 2)
  obtain ⟨sPost, hTail, hFr3, hEscPost, hPropPost⟩ :=
    castVote_writes_exec (k3 := AccountView.keyPtr (b.slotPtr 3))
      hSp0 hSp1 hSp2 hD12 hD10 hD02 hFrClk hPropRec hEscRec
  have hFrAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) :=
    hFr3.weaken fun x hx => by
      rcases hx with (h2 | h1) | h0
      · exact ⟨2, by decide, nd 2, dirty_inSlot b (i := 2) (nd 2) (off := 0) (w := VoteRecord.size)
          (by change 0 + VoteRecord.size.toNat ≤ (c.acctOrEmpty voteRecKey).data.size
              omega) (by simpa [u64_add_0] using h2)⟩
      · exact ⟨1, by decide, nd 1, dirty_inSlot b (i := 1) (nd 1) (off := 0) (w := VoteEscrow.size)
          (by have := hE.size
              change 0 + VoteEscrow.size.toNat ≤ (c.acctOrEmpty escrowKey).data.size
              omega) (by simpa [u64_add_0] using h1)⟩
      · exact ⟨0, by decide, nd 0, dirty_inSlot b (i := 0) (nd 0) (off := 0) (w := GovProposal.size)
          (by change 0 + GovProposal.size.toNat ≤ (c.acctOrEmpty propKey).data.size
              omega) (by simpa [u64_add_0] using h0)⟩
  have hRun : handleCastVote ACC_MEM_LO b.sPre = .ok () sPost := by
    unfold handleCastVote
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [castVoteMetas, mkMetas])
    apply bind_step (hNext 0 (by decide))
    apply bind_step (hNext 1 (by decide))
    apply bind_step (hNext 2 (by decide))
    apply bind_step hCheckP
    apply bind_step hCheckE
    apply bind_step (requireNonDup_bundle b (i := 3) (nd 3) GErr.aliased)
    apply bind_step hSig3
    apply req_step rfl
    apply bind_step hWrt0
    apply req_step rfl
    apply bind_step hWrt1
    apply req_step rfl
    apply bind_step hCheckV
    apply bind_step hSameR
    apply req_step rfl
    apply bind_step hReqOwn
    apply bind_step (show GovProposal.get_votingEndSlot (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.votingEndSlot hPropRec))
    apply bind_step (show GovProposal.get_proposalId (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.proposalId hPropRec))
    apply bind_step (show GovProposal.get_yesVotes (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.yesVotes hPropRec))
    apply bind_step (show VoteEscrow.get_amount (b.dataPtr 1) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.amount hEscRec))
    apply bind_step (show VoteEscrow.get_unlockSlot (b.dataPtr 1) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.unlockSlot hEscRec))
    apply bind_step (show VoteRecord.get_magic (b.dataPtr 2) b.sPre = .ok 0 b.sPre from
      congrArg (SvmStep.ok · b.sPre) ((congrArg VoteRecord.magic hVoteRec).trans hVMag))
    apply bind_step (rfl : VoteRecord.get_proposalId (b.dataPtr 2) b.sPre = .ok _ b.sPre)
    apply bind_step (rfl : VoteRecord.get_voted (b.dataPtr 2) b.sPre = .ok _ b.sPre)
    apply bind_step ((pubkeyEq_ok_iff (b.dataPtr 2 + VoteRecord.realmOff)
      (b.dataPtr 0 + GovProposal.realmOff) _ b.sPre b.sPre).mpr ⟨rfl, rfl⟩)
    apply bind_step hPdaOk
    apply bind_step hClkOk
    apply req_step (by decide)
    apply req_step (by simp [show ((0 : UInt32) == GOV_VOTE_MAGIC) = false from by decide])
    apply req_step (by
      rw [hPdaSl]
      exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hOpen))
    apply req_step (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr
      (show (0 : UInt64).toNat < (escrowAmount c escrowKey).toNat from hPos)))
    apply bind_step (checkedAdd64_ok hYesFit)
    exact hTail
  have hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 4 :=
      (by simpa [u64_add_0] using readIxByte b (off := 0) (by decide) :
        b.sPre.readU8 ((ixSlice b).ptr + 0) = byteArrayRead castVoteIx 0).trans (by decide)
    have hIxLen : (ixSlice b).len ≥ 1 := by
      change (1 : UInt64) ≤ UInt64.ofNat castVoteIx.size
      decide
    unfold GovernanceModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (decide_eq_true hIxLen)
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 4 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hRun
  exact ⟨sPost, hRun, hDisp, hFrAll, hEscPost, hPropPost⟩

end Percolator.Verify.TypedGovCastVoteRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovCastVoteRun."
