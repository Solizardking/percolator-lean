import Percolator.Verify.TypedGovVaultStepA4

/-! # Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `6` and `7` -/

namespace Percolator.Verify.TypedGovVaultStepA5

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovAllocAllFrame Percolator.Verify.TypedGovVaultStepA1

theorem op6_allocVote_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleAllocVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  unfold handleAllocVoteRecord at hOk
  obtain ⟨⟨payer, voteRec, sysProg, progId, lamports, buf⟩, mid, hPref, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hPrefOrig := hPref
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovCpiDisjoint.gov_dispatch_cpi_exhaustive ACC_MEM_LO).2.2.2.2.2.2.2.2.2.2.1 hPrefOrig
  have hLo : 616 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocVotePrefix allocPrefix AccountView.requireNonDup at hPref
  simp only [bind_assoc] at hPref
  svm_symexec hPref
  cases hret
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hTail
  have ha1 : voteRec = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
      rw [hSp]
      omega) False.elim
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    have hEq := slot_pubkey_eq_of_mem_agree (s1 := mid) (s2 := serializeTx c metas sg ix cfg.govProg)
      (p := AccountView.keyPtr (slotOf c metas sg 2)) (by omega) fun x h1 h2 => hMidAbv x (by omega)
    exact hEq.trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid v.2.2.snd = cfg.govProg :=
    (slot_pubkey_eq_of_mem_agree (p := v.2.2.snd) (Nat.le_of_lt hProgNW)
      fun x h1 h2 => hMidAbv x (Nat.le_trans hProgLo h1)).trans hPid
  have hAll := fun j (hj : j < metas.length) hndj =>
    allocTail_slotBody_or_zero (pid := cfg.govProg) hB hWf.govNeSys (by decide) hj hndj hLen3 hnd0 hnd1 hnd2
      hMidAbv hMidHand (by
        have := hstack.1
        omega) (by
        have := hstack.2
        omega) hMidSys hProgLo hProgNW hProgVal
      (fun x h1 h2 => hProgDisj 0 h0lt hnd0 x h1 h2)
      (fun x h1 h2 => hProgDisj 1 h1lt hnd1 x h1 h2) hTail
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := (hAll 1 h1lt hnd1).1
  have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ (hAll j hj hndj).2.1 (fun e => h1k (e ▸ hkj))
  have h1NeR : (metas[1]'h1lt).key ≠ cfg.realmKey := fun e => by
    have := e ▸ hSz1
    rw [hR.realmSize] at this
    cases this
  have h1NeM : (metas[1]'h1lt).key ≠ cfg.mintKey := fun e => Nat.noConfusion ((e ▸ hSz1).symm.trans hR.mintSize)
  have h1NeV : (metas[1]'h1lt).key ≠ cfg.vaultKey := fun e => Nat.noConfusion ((e ▸ hSz1).symm.trans hR.vaultSize)
  have hR' := hSameOf cfg.realmKey h1NeR
  have hM' := hSameOf cfg.mintKey h1NeM
  have hV' := hSameOf cfg.vaultKey h1NeV
  refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
    by
      unfold splTokenAmount
      rw [hV'.2], fun k => ?_⟩
  by_cases h1k : (metas[1]'h1lt).key = k
  · subst h1k
    have hPre1 : liveEscrowAmt cfg c (metas[1]'h1lt).key = 0 :=
      liveEscrowAmt_zero_of_size_ne (by
        rw [hSz1]
        decide)
    rw [hPre1]
    rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
      exact hPre1
    · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
      subst hj1
      have hZ := (hAll 1 h1lt hnd1).2.2
      by_cases hLen88 : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size = 88
      · refine liveEscrowAmt_zero_of_magic_ne fun hMag => ?_
        have hDl : (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat = 88 := by
          unfold Chain.acctOrEmpty at hLen88
          rw [hSlot, readChainAcctFromSlot_size] at hLen88
          exact hLen88
        have hByte : ∀ b, b < 4 →
            byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data b = 0 := fun b hb => by
          unfold Chain.acctOrEmpty
          rw [hSlot]
          have h1 := readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1)
            (((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isExecutable != 0) b
            (by omega)
          rw [h1]
          exact hZ b hb (by omega)
        have hRd0 : byteArrayReadU32 ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data 0 = 0 := by
          unfold byteArrayReadU32
          rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
          rfl
        have hBad : GOV_ESCROW_MAGIC = 0 := hMag.symm.trans hRd0
        cases hBad
      · exact liveEscrowAmt_zero_of_size_ne hLen88
  · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h1k).1 (hSameOf k h1k).2

theorem op7_closeEscrow_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseVoteEscrow ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteEscrow checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hreq_4 hreq_8 hframe hOk
  have ha1 : owner = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hSpPre : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hDmk : ∀ d, d < metas.length →
      s₃.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d) := by
    intro d hd
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
    have hDle : d ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
      rw [hv.accPtr_toNat hDle]
      omega
    refine hframe.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
    have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size (slotOf c metas sg d) := by
      rcases hW with w | w
      all_goals exact field_wspan_in_data hHi0 (by decide) w
    exact slot_marker_outside_data (pid := cfg.govProg) hB h0lt hd hnd0 hSz0 hIn
  have hFinish : ∀ d (hd : d < metas.length),
      drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) s₃ = .ok () sPost →
      let c' := commitTx c metas sg sPost
      GovRealmLive cfg c' ∧
      splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
      ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
    intro d hd hDr
    have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd (hDmk d hd) hDr
    have hBodyNe : ∀ j (hj : j < metas.length),
        ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
        0 ≠ j →
        ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j x hx => by
      have hMid := slotBody_eq_of_frame hB hj hndj hframe (fun y hy hW => by
        rcases hW with w | w
        all_goals exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hy w)
        x hx
      exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj h0j hSpPre
        hDr x hx).trans hMid
    have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
      commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
        hkj ▸ hBodyNe j hj hndj (fun e => h0k (e ▸ hkj))
    have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
      hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
    have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := fun e => by
      have hM := slot_magic_from_data (pid := cfg.govProg) hB h0lt hnd0 (by
        rw [hSz0]
        decide)
      have hE : byteArrayReadU32 (c.acctOrEmpty (metas[0]'h0lt).key).data 0 = GOV_ESCROW_MAGIC :=
        hM.symm.trans (by simpa [u64_add_0] using hreq_4)
      rw [e] at hE
      have hBad : GOV_REALM_MAGIC = GOV_ESCROW_MAGIC := hR.realmMagic.symm.trans hE
      cases hBad
    have hR' := hSameOf cfg.realmKey h0NeR
    have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)))
    have hV' := hSameOf cfg.vaultKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner)))
    refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
      by
        unfold splTokenAmount
        rw [hV'.2], fun k => ?_⟩
    by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size := ⟨by omega, by omega⟩
      let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
      have hPreEsc : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 0)) =
          VoteEscrow.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
        (eCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0 fun idx hidx =>
          (hInfo0.2.2.2.2.2.2.2.2.2 idx (by
            have : eCodec.size.toNat = 88 := rfl
            have h88 : VoteEscrow.size.toNat = 88 := rfl
            omega)).symm).symm
      have hPreAmt : (VoteEscrow.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data).amount = 0 := by
        rw [← hPreEsc]
        exact hreq_8
      have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 := by
        simp only [liveEscrowAmt, hPreAmt]
        split
        · rfl
        · rfl
      rw [hPre0]
      rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
        exact hPre0
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpPre (hDmk d hd) hDr
        have hLen0 : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
          have hMidLen := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
            have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := by
              rcases hW with w | w
              all_goals exact field_wspan_in_data hHi0 (by decide) w
            unfold inSpan at hIn
            rw [hPD0] at hIn
            omega
          exact hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz0))
        refine liveEscrowAmt_zero_of_magic_ne fun hBad => ?_
        have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[0]'h0lt).key) hB h0lt hnd0
          (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0) hLen0
        unfold Chain.acctOrEmpty at hBad
        rw [hSlot, hRd] at hBad
        have hMagDead : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic =
            DEAD_MAGIC := by simpa [VoteEscrow.read, u64_add_0] using hDrS.2
        rw [hMagDead] at hBad
        cases hBad
    · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k).1 (hSameOf k h0k).2
  unfold resolveDrainDest at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · exact hFinish 2 h2lt hOk
  · exact hFinish 1 h1lt hOk

end Percolator.Verify.TypedGovVaultStepA5

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA5."
