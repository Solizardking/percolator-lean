import Percolator.Verify.TypedGovVaultStepA1

/-! # Governance Vault, Realm, and Escrow-Ledger Preservation for Op `3` (`CreateProposal`) -/

namespace Percolator.Verify.TypedGovVaultStepA2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1

private theorem govRealm_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88) :
    GovRealm.readBytes (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data =
      GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) GovRealm.size := by
    have : GovRealm.size.toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  let codec : TypedStructCodec GovRealm := svm_codec GovRealm
  have hCsz : codec.size.toNat = 88 := rfl
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (by
      rw [hLen]
      have : (88 : UInt64).toNat = 88 := rfl
      omega)

private theorem createProp_post_realm {input : Ptr} {s s' : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop, Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok prop s ∧
      (SpanValid (AccountView.dataPtr realm) GovRealm.size →
        SpanValid (AccountView.dataPtr prop) GovProposal.size →
        spansDisjoint (AccountView.dataPtr realm) GovRealm.size
          (AccountView.dataPtr prop) GovProposal.size →
        GovRealm.read s' (AccountView.dataPtr realm) =
          { GovRealm.read s (AccountView.dataPtr realm) with
            nextProposalId := (GovRealm.read s (AccountView.dataPtr realm)).nextProposalId + 1 }) := by
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, fun _ _ _ => ?_⟩
  svm_struct_update

theorem op3_createProp_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCreateProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hOkOrig := hOk
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCreateProposal checkRec checkSized AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hreq_4 hframe
  have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hBodyNe : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → 1 ≠ j →
      ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j h1j =>
    slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hx w
      all_goals exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h1lt hj h1j hnd1 hndj hSz1 (by decide) hx w
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0 h1 =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ hBodyNe j hj hndj (fun h0j => h0 (h0j ▸ hkj)) (fun h1j => h1 (h1j ▸ hkj))
  have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
  have hOwn1 : (c.acctOrEmpty (metas[1]'h1lt).key).owner = cfg.govProg :=
    hInfo1.2.2.2.2.1.symm.trans (hreq_7.trans hPid)
  have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)))
    (fun e => hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.mintOwner)))
  have hV' := hSameOf cfg.vaultKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner)))
    (fun e => hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.vaultOwner)))
  have hHdr0 : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 0)) =
        (c.acctOrEmpty (metas[0]'h0lt).key).owner ∧
      sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
    have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
    have hF := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        omega
      all_goals
        have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        rcases hD01 with hd | hd
        all_goals
          unfold slotOf at *
          omega
    exact ⟨hF.1, hF.2.trans (congrArg UInt64.ofNat hSz0)⟩
  have hHdr1 : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 144 := by
    have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
    have hF := read_slot_owner_len_of_data_frame hB h1lt hnd1 hframe fun x hx1 hx2 hW => by
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        rcases hD01 with hd | hd
        all_goals
          unfold slotOf at *
          omega
      all_goals
        have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        omega
    exact hF.2.trans (congrArg UInt64.ofNat hSz1)
  have hRlmPost : GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg 0)) =
      { GovRealm.read (serializeTx c metas sg ix cfg.govProg) (AccountView.dataPtr (slotOf c metas sg 0)) with
        nextProposalId := (GovRealm.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 0))).nextProposalId + 1 } := by
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
    have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovRealm.size := ⟨by omega, by omega⟩
    have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) GovProposal.size := ⟨by omega, by omega⟩
    have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
    have hDisj : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 0)) GovRealm.size
        (AccountView.dataPtr (slotOf c metas sg 1)) GovProposal.size := by
      unfold spansDisjoint
      rw [hPD0, hPD1]
      rcases hD01 with hd | hd
      · left
        unfold slotOf at *
        omega
      · right
        unfold slotOf at *
        omega
    obtain ⟨_, r', _, _, p', hp', hc0', hRlmFn⟩ := createProp_post_realm hLo hHi hOkOrig
    have ⟨_, hr0, _, _⟩ := parseIxOnly_slot0 hB hp'
    subst hr0
    have hp1 : p' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
    subst hp1
    exact hRlmFn hSp0 hSp1 hDisj
  have hRlmPre : GovRealm.read (serializeTx c metas sg ix cfg.govProg)
      (AccountView.dataPtr (slotOf c metas sg 0)) =
      GovRealm.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data := by
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovRealm.size := ⟨by omega, by omega⟩
    let codec : TypedStructCodec GovRealm := svm_codec GovRealm
    exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0 fun k hk =>
      (hInfo0.2.2.2.2.2.2.2.2.2 k (by
        have : codec.size.toNat = 88 := rfl
        rw [hSz0]
        omega)).symm).symm
  have h1NeR : (metas[1]'h1lt).key ≠ cfg.realmKey := by
    intro hEq
    have h144 : GovProposal.size.toNat = 144 := rfl
    have h88 : GovRealm.size.toNat = 88 := rfl
    have hRsz := hR.realmSize
    rw [hEq, hRsz] at hSz1
    omega
  have hRLive : GovRealmLive cfg (commitTx c metas sg sPost) := by
    by_cases h0R : (metas[0]'h0lt).key = cfg.realmKey
    · rcases commitTx_accts_cases c metas sg sPost cfg.realmKey with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · exact govRealmLive_of_same_accts hR (hEq.symm ▸ hR.realmExists)
          (by simp only [Chain.acctOrEmpty, hEq]) (by simp only [Chain.acctOrEmpty, hEq])
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 (hkj.trans h0R.symm)
        subst hj0
        have hRd := govRealm_read_from_slot (pid := cfg.govProg) (k := cfg.realmKey) hB h0lt hnd0
          (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0) hHdr0.2
        refine govRealmLive_of_accts hR (by
            rw [hSlot]
            rfl)
          (by
            unfold Chain.acctOrEmpty
            rw [hSlot]
            exact hHdr0.1.trans hOwn0)
          (by
            unfold Chain.acctOrEmpty
            rw [hSlot, readChainAcctFromSlot_size, hHdr0.2])
          ?_ (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2
        unfold Chain.acctOrEmpty
        rw [hSlot, hRd, hRlmPost, hRlmPre, h0R]
        exact ⟨hR.realmMagic, hR.realmMint, hR.realmVault, hR.realmBump, hR.realmPeriodPos⟩
    · have hR' := hSameOf cfg.realmKey h0R h1NeR
      exact govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2
  refine ⟨hRLive, by
    unfold splTokenAmount
    rw [hV'.2], fun k => ?_⟩
  by_cases h0k : (metas[0]'h0lt).key = k
  · subst h0k
    have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 := by
      refine liveEscrowAmt_zero_of_magic_ne fun hMag => ?_
      have hM := slot_magic_from_data (pid := cfg.govProg) hB h0lt hnd0 (by
        rw [hSz0]
        decide)
      have hRlm : byteArrayReadU32 (c.acctOrEmpty (metas[0]'h0lt).key).data 0 = GOV_REALM_MAGIC :=
        hM.symm.trans (by simpa [u64_add_0] using hreq_4)
      have hBad : GOV_ESCROW_MAGIC = GOV_REALM_MAGIC := hMag.symm.trans hRlm
      cases hBad
    rw [hPre0]
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold liveEscrowAmt Chain.acctOrEmpty
      rw [hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      refine liveEscrowAmt_zero_of_magic_ne fun hBad => ?_
      have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[0]'h0lt).key) hB h0lt hnd0
        (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0) hHdr0.2
      unfold Chain.acctOrEmpty at hBad
      rw [hSlot, hRd] at hBad
      have hEqMag : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic =
          (GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic := rfl
      rw [hEqMag, hRlmPost] at hBad
      have hPreMag : (GovRealm.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 0))).magic = GOV_REALM_MAGIC := by
        simpa [GovRealm.read, u64_add_0] using hreq_4
      rw [hPreMag] at hBad
      cases hBad
  · by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have hPre1 : liveEscrowAmt cfg c (metas[1]'h1lt).key = 0 :=
        liveEscrowAmt_zero_of_size_ne (by
          rw [hSz1]
          decide)
      rw [hPre1]
      rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · unfold liveEscrowAmt Chain.acctOrEmpty
        rw [hEq]
        exact hPre1
      · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
        subst hj1
        refine liveEscrowAmt_zero_of_size_ne ?_
        unfold Chain.acctOrEmpty
        rw [hSlot, readChainAcctFromSlot_size, hHdr1]
        decide
    · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k h1k).1 (hSameOf k h0k h1k).2

end Percolator.Verify.TypedGovVaultStepA2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA2."
