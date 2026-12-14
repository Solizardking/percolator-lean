import Percolator.Verify.TypedGovVaultStepA3
import Percolator.Verify.TypedGovAllocAllFrame

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `4` and `6`

Proves that `CastVote` (op 4) and `AllocVoteRecord` (op 6) preserve `GovRealmLive cfg`,
`splTokenAmount c cfg.vaultKey`, and `liveEscrowAmt cfg c k` for every key `k : Pubkey`.
-/

namespace Percolator.Verify.TypedGovVaultStepA4

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovAllocAllFrame Percolator.Verify.TypedGovVaultStepA1

private theorem castVote_post_escrow {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    ∃ n prop ix progId esc vr, Input.parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      AccountView.nextCursor prop s = .ok esc s ∧
      AccountView.nextCursor esc s = .ok vr s ∧
      (SpanValid (AccountView.dataPtr prop) GovProposal.size →
        SpanValid (AccountView.dataPtr esc) VoteEscrow.size →
        SpanValid (AccountView.dataPtr vr) VoteRecord.size →
        spansDisjoint (AccountView.dataPtr prop) GovProposal.size
          (AccountView.dataPtr esc) VoteEscrow.size →
        spansDisjoint (AccountView.dataPtr vr) VoteRecord.size
          (AccountView.dataPtr esc) VoteEscrow.size →
        let pre := VoteEscrow.read s (AccountView.dataPtr esc)
        let post := VoteEscrow.read s' (AccountView.dataPtr esc)
        post.magic = pre.magic ∧ post.realm = pre.realm ∧
          post.owner = pre.owner ∧ post.amount = pre.amount) := by
  unfold handleCastVote checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voteRec, hparse, hcursor, hcursor_1, fun _ _ _ _ _ => ?_⟩
  have hUpd : VoteEscrow.read s' (AccountView.dataPtr escrow) =
      { VoteEscrow.read s (AccountView.dataPtr escrow) with
        unlockSlot := maxU64 (s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff))
          (s.readU64 (AccountView.dataPtr v.2.1 + GovProposal.votingEndSlotOff)) } := by
    svm_struct_update
  rw [hUpd]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem op4_castVote_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCastVote ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hOkOrig := hOk
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCastVote checkRec checkSized checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hreq_4 hframe
  have ha1 : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : voteRec = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_13
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_16
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + VoteRecord.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
  have hBodyNe : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → 1 ≠ j → 2 ≠ j →
      ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j h1j h2j =>
    slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      iterate 5 exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h2lt hj h2j hnd2 hndj hSz2 (by decide) hx w
      · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h1lt hj h1j hnd1 hndj hSz1 (by decide) hx w
      · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hx w
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[1]'h1lt).key ≠ k → (metas[2]'h2lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0 h1 h2 =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ hBodyNe j hj hndj (fun e => h0 (e ▸ hkj)) (fun e => h1 (e ▸ hkj)) (fun e => h2 (e ▸ hkj))
  have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
  have hOwn1 : (c.acctOrEmpty (metas[1]'h1lt).key).owner = cfg.govProg :=
    hInfo1.2.2.2.2.1.symm.trans (hreq_6.trans hPid)
  have hOwn2 : (c.acctOrEmpty (metas[2]'h2lt).key).owner = cfg.govProg :=
    hInfo2.2.2.2.2.1.symm.trans (hreq_15.trans hPid)
  have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := fun e => by
    have := e ▸ hSz0
    rw [hR.realmSize] at this
    cases this
  have h1NeR : (metas[1]'h1lt).key ≠ cfg.realmKey := fun e => by
    have hM := slot_magic_from_data (pid := cfg.govProg) hB h1lt hnd1 (by
      rw [hSz1]
      decide)
    have hE : byteArrayReadU32 (c.acctOrEmpty (metas[1]'h1lt).key).data 0 = GOV_ESCROW_MAGIC :=
      hM.symm.trans (by simpa [u64_add_0] using hreq_8)
    rw [e] at hE
    have hBad : GOV_REALM_MAGIC = GOV_ESCROW_MAGIC := hR.realmMagic.symm.trans hE
    cases hBad
  have h2NeR : (metas[2]'h2lt).key ≠ cfg.realmKey := fun e => by
    have := e ▸ hSz2
    rw [hR.realmSize] at this
    cases this
  have hR' := hSameOf cfg.realmKey h0NeR h1NeR h2NeR
  have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)))
    (fun e => hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.mintOwner)))
    (fun e => hWf.govNeSpl (hOwn2.symm.trans (e ▸ hR.mintOwner)))
  have hV' := hSameOf cfg.vaultKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner)))
    (fun e => hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.vaultOwner)))
    (fun e => hWf.govNeSpl (hOwn2.symm.trans (e ▸ hR.vaultOwner)))
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
  have hD02 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h2lt (by decide) hnd0 hnd2
  have hD12 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
  have hHdrOf : ∀ i (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false),
      (i = 0 ∨ i = 1 ∨ i = 2) →
      readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg i)) = (c.acctOrEmpty (metas[i]'hi).key).owner ∧
      sPost.readU64 (slotOf c metas sg i + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size := fun i hi hndi hi012 =>
    read_slot_owner_len_of_data_frame hB hi hndi hframe fun x hx1 hx2 hW => by
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      iterate 5
        have hIn := field_wspan_in_data hHi2 (by decide) w
        unfold inSpan at hIn
        rw [hPD2] at hIn
        rcases hi012 with rfl | rfl | rfl
        · rcases hD02 with hd | hd
          all_goals
            unfold slotOf at *
            omega
        · rcases hD12 with hd | hd
          all_goals
            unfold slotOf at *
            omega
        · omega
      · have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        rcases hi012 with rfl | rfl | rfl
        · rcases hD01 with hd | hd
          all_goals
            unfold slotOf at *
            omega
        · omega
        · rcases hD12 with hd | hd
          all_goals
            unfold slotOf at *
            omega
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        rcases hi012 with rfl | rfl | rfl
        · omega
        · rcases hD01 with hd | hd
          all_goals
            unfold slotOf at *
            omega
        · rcases hD02 with hd | hd
          all_goals
            unfold slotOf at *
            omega
  refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
    by
      unfold splTokenAmount
      rw [hV'.2], fun k => ?_⟩
  by_cases h0k : (metas[0]'h0lt).key = k
  · subst h0k
    have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 :=
      liveEscrowAmt_zero_of_size_ne (by
        rw [hSz0]
        decide)
    rw [hPre0]
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      refine liveEscrowAmt_zero_of_size_ne ?_
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, (hHdrOf 0 h0lt hnd0 (Or.inl rfl)).2, hSz0]
      decide
  · by_cases h2k : (metas[2]'h2lt).key = k
    · subst h2k
      have hPre2 : liveEscrowAmt cfg c (metas[2]'h2lt).key = 0 :=
        liveEscrowAmt_zero_of_size_ne (by
          rw [hSz2]
          decide)
      rw [hPre2]
      rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
        exact hPre2
      · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
        subst hj2
        refine liveEscrowAmt_zero_of_size_ne ?_
        unfold Chain.acctOrEmpty
        rw [hSlot, readChainAcctFromSlot_size, (hHdrOf 2 h2lt hnd2 (Or.inr (Or.inr rfl))).2, hSz2]
        decide
    · by_cases h1k : (metas[1]'h1lt).key = k
      · subst h1k
        rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
        · exact liveEscrowAmt_eq_of_owner_data
            (by simp only [Chain.acctOrEmpty, hEq]) (by simp only [Chain.acctOrEmpty, hEq])
        · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
          subst hj1
          have hHdr1 := hHdrOf 1 h1lt hnd1 (Or.inr (Or.inl rfl))
          have hLen1 : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 :=
            hHdr1.2.trans (congrArg UInt64.ofNat hSz1)
          have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[1]'h1lt).key) hB h1lt hnd1
            (((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isExecutable != 0) hLen1
          have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
          have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
          have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
          have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size := ⟨by omega, by omega⟩
          have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := ⟨by omega, by omega⟩
          have hSp2 : SpanValid (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size := ⟨by omega, by omega⟩
          have hDisj01 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size
              (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := by
            unfold spansDisjoint
            rw [hPD0, hPD1]
            rcases hD01 with hd | hd
            · left
              unfold slotOf at *
              omega
            · right
              unfold slotOf at *
              omega
          have hDisj21 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size
              (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := by
            unfold spansDisjoint
            rw [hPD2, hPD1]
            rcases hD12 with hd | hd
            · right
              unfold slotOf at *
              omega
            · left
              unfold slotOf at *
              omega
          obtain ⟨_, p', _, _, e', vr', hp', hc0', hc1', hEscFn⟩ := castVote_post_escrow hLo hHi hOkOrig
          have ⟨_, hp0, _, _⟩ := parseIxOnly_slot0 hB hp'
          subst hp0
          have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
          subst he1
          have hvr2 : vr' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
          subst hvr2
          have hFlds := hEscFn hSp0 hSp1 hSp2 hDisj01 hDisj21
          let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
          have hPreEsc : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
              (AccountView.dataPtr (slotOf c metas sg 1)) =
              VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'h1lt).key).data :=
            (eCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[1]'h1lt).key).data) hSp1 fun idx hidx =>
              (hInfo1.2.2.2.2.2.2.2.2.2 idx (by
                have : eCodec.size.toNat = 88 := rfl
                have h88 : VoteEscrow.size.toNat = 88 := rfl
                omega)).symm).symm
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hSz1' : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = VoteEscrow.size.toNat := hSz1
          simp only [Chain.acctOrEmpty] at hSz1'
          simp only [liveEscrowAmt, Chain.acctOrEmpty, hSlot, hRd, readChainAcctFromSlot_owner,
            readChainAcctFromSlot_size, hHdr1.1, hLen1, h88, hFlds.1, hFlds.2.1, hFlds.2.2.2, hPreEsc, hSz1']
      · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k h1k h2k).1 (hSameOf k h0k h1k h2k).2

end Percolator.Verify.TypedGovVaultStepA4

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA4."
