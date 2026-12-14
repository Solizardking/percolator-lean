import Percolator.Verify.TypedGovPropAuthStepA

/-! # Governance Proposal Authorization Step for Op `4` (`CastVote`) -/

namespace Percolator.Verify.TypedGovPropAuthStepB2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovPropAuthStepA

private theorem prop_prefix136_eq {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 144 < 2 ^ 64)
    (hAg : ∀ idx : Nat, idx < 136 → s1.mem (p + UInt64.ofNat idx) = s2.mem (p + UInt64.ofNat idx)) :
    (GovProposal.read s1 p).magic = (GovProposal.read s2 p).magic ∧
    (GovProposal.read s1 p).passed = (GovProposal.read s2 p).passed ∧
    propPayload (GovProposal.read s1 p) = propPayload (GovProposal.read s2 p) := by
  have hEqOf : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 136 → s1.mem x = s2.mem x := fun x hx1 hx2 => by
    have hEq : x = p + UInt64.ofNat (x.toNat - p.toNat) :=
      UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega)
    rw [hEq]
    exact hAg (x.toNat - p.toNat) (by omega)
  have hU8 : ∀ c : UInt64, c.toNat < 136 → s1.mem (p + c) = s2.mem (p + c) := fun c hc => by
    have := hAg c.toNat hc
    simpa [UInt64.ofNat_toNat] using this
  have hU32 : ∀ c : UInt64, c.toNat + 4 ≤ 136 → s1.readU32 (p + c) = s2.readU32 (p + c) := fun c hc => by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    have h4 : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hEqOf x (by omega) (by omega)
  have hU64 : ∀ c : UInt64, c.toNat + 8 ≤ 136 → s1.readU64 (p + c) = s2.readU64 (p + c) := fun c hc => by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hEqOf x (by omega) (by omega)
  have hPk : ∀ c : UInt64, c.toNat + 32 ≤ 136 → readPubkey s1 (p + c) = readPubkey s2 (p + c) := fun c hc => by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact slot_pubkey_eq_of_mem_agree (by omega) fun x hx1 hx2 => hEqOf x (by omega) (by omega)
  refine ⟨hU32 GovProposal.magicOff (by decide), hU8 GovProposal.passedOff (by decide), ?_⟩
  unfold propPayload GovProposal.read
  simp only [SvmState.readU8, hU8 GovProposal.actionKindOff (by decide), hU8 GovProposal.targetKindOff (by decide),
    hPk GovProposal.realmOff (by decide), hU64 GovProposal.proposalIdOff (by decide),
    hPk GovProposal.targetKeyOff (by decide), hPk GovProposal.receiptProgramOff (by decide),
    hU64 GovProposal.newValueOff (by decide), hU64 GovProposal.votingEndSlotOff (by decide),
    hU64 GovProposal.snapshotSupplyOff (by decide)]

theorem op4_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCastVote ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCastVote checkRec checkSized checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hframe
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
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[1]'h1lt).key ≠ k → (metas[2]'h2lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0 h1 h2 =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
        rcases hW with ((w2 | w1) | w0)
        · rcases w2 with (((w | w) | w) | w) | w
          all_goals
            exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h2lt hj
              (fun e => h2 (e ▸ hkj)) hnd2 hndj hSz2 (by decide) hx w
        · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h1lt hj
            (fun e => h1 (e ▸ hkj)) hnd1 hndj hSz1 (by decide) hx w1
        · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj
            (fun e => h0 (e ▸ hkj)) hnd0 hndj hSz0 (by decide) hx w0
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
  have hD02 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h2lt (by decide) hnd0 hnd2
  have hD12 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
  rw [hSz0, hSz1] at hD01
  rw [hSz0, hSz2] at hD02
  rw [hSz1, hSz2] at hD12
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
  dsimp only [slotOf] at hPD0 hPD1 hPD2 hHi0 hHi1 hHi2
  have h144 : GovProposal.size.toNat = 144 := rfl
  have h88 : VoteEscrow.size.toNat = 88 := rfl
  have h80 : VoteRecord.size.toNat = 80 := rfl
  have hHdrDisj : ∀ m (hm : m < metas.length)
      (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false),
      (m = 0 ∨ m = 1 ∨ m = 2) →
      readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg m)) = (c.acctOrEmpty (metas[m]'hm).key).owner ∧
      sPost.readU64 (slotOf c metas sg m + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[m]'hm).key).data.size := by
    intro m hm hndm hm012
    have hOut2 : ∀ x, (slotOf c metas sg m).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg m).toNat + 88 →
        inSpan (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size x → False := fun x hx1 hx2 hIn => by
      dsimp only [slotOf] at hx1 hx2 hIn
      unfold inSpan at hIn
      rw [hPD2] at hIn
      rcases hm012 with rfl | rfl | rfl
      · rcases hD02 with hd | hd
        all_goals omega
      · rcases hD12 with hd | hd
        all_goals omega
      · omega
    exact read_slot_owner_len_of_data_frame hB hm hndm hframe fun x hx1 hx2 hW => by
      dsimp only [slotOf] at hx1 hx2
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      · exact hOut2 x hx1 hx2 (field_wspan_in_data hHi2 (by decide) w)
      · exact hOut2 x hx1 hx2 (field_wspan_in_data hHi2 (by decide) w)
      · exact hOut2 x hx1 hx2 (field_wspan_in_data hHi2 (by decide) w)
      · exact hOut2 x hx1 hx2 (field_wspan_in_data hHi2 (by decide) w)
      · exact hOut2 x hx1 hx2 (field_wspan_in_data hHi2 (by decide) w)
      · have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        rcases hm012 with rfl | rfl | rfl
        · rcases hD01 with hd | hd
          all_goals omega
        · omega
        · rcases hD12 with hd | hd
          all_goals omega
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        rcases hm012 with rfl | rfl | rfl
        · omega
        · rcases hD01 with hd | hd
          all_goals omega
        · rcases hD02 with hd | hd
          all_goals omega
  have hNon0Sz : ∀ m (hm : m < metas.length)
      (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false),
      (m = 1 ∨ m = 2) → ((commitTx c metas sg sPost).acctOrEmpty (metas[m]'hm).key).data.size ≠ 144 := by
    intro m hm hndm hm12
    have hSzM : (c.acctOrEmpty (metas[m]'hm).key).data.size ≠ 144 := by
      rcases hm12 with rfl | rfl
      · rw [hSz1]
        decide
      · rw [hSz2]
        decide
    rcases commitTx_accts_cases c metas sg sPost (metas[m]'hm).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold Chain.acctOrEmpty
      rw [hEq]
      exact hSzM
    · have hjm : j = m := txAccSpecs_nonDup_unique c metas sg hj hm hndj hndm hkj
      subst hjm
      have hHdr := hHdrDisj j hj hndj (Or.inr hm12)
      unfold Chain.acctOrEmpty
      rw [hSlot]
      dsimp only
      rw [readChainAcctFromSlot_size, hHdr.2]
      rcases hm12 with rfl | rfl
      · rw [hSz1]
        decide
      · rw [hSz2]
        decide
  have hPostProp0 :
      let c' := commitTx c metas sg sPost
      (c'.acctOrEmpty (metas[0]'h0lt).key).owner = (c.acctOrEmpty (metas[0]'h0lt).key).owner ∧
      (c'.acctOrEmpty (metas[0]'h0lt).key).data.size = 144 ∧
      (propRecord c' (metas[0]'h0lt).key).magic = (propRecord c (metas[0]'h0lt).key).magic ∧
      (propRecord c' (metas[0]'h0lt).key).passed = (propRecord c (metas[0]'h0lt).key).passed ∧
      propPayload (propRecord c' (metas[0]'h0lt).key) = propPayload (propRecord c (metas[0]'h0lt).key) := by
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · refine ⟨by simp only [Chain.acctOrEmpty, hEq], by simpa [Chain.acctOrEmpty, hEq, h144] using hSz0,
        by simp only [propRecord, Chain.acctOrEmpty, hEq], by simp only [propRecord, Chain.acctOrEmpty, hEq],
        by simp only [propPayload, propRecord, Chain.acctOrEmpty, hEq]⟩
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      have hHdr := hHdrDisj 0 h0lt hnd0 (Or.inl rfl)
      have hLen0P : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 144 :=
        hHdr.2.trans (congrArg UInt64.ofNat hSz0)
      have hPre0 := govProp_pre_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 hSz0
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      dsimp only [slotOf] at hLo0
      have hAg136 : ∀ idx : Nat, idx < 136 →
          sPost.mem (AccountView.dataPtr (slotOf c metas sg 0) + UInt64.ofNat idx) =
          (serializeTx c metas sg ix cfg.govProg).mem
            (AccountView.dataPtr (slotOf c metas sg 0) + UInt64.ofNat idx) := by
        intro idx hidx
        dsimp only [slotOf]
        have hPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat idx).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + idx := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), hPD0]
        have hOut2 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2))
            VoteRecord.size
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat idx) →
            False := fun hIn => by
          unfold inSpan at hIn
          rw [hPD2] at hIn
          rcases hD02 with hd | hd
          all_goals omega
        refine hframe.mem _ fun hBad => hBad.elim (by
          have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
          rw [hSp]
          omega) fun hW => ?_
        rcases hW with (((((w | w) | w) | w) | w) | w) | w
        · exact hOut2 (field_wspan_in_data hHi2 (by decide) w)
        · exact hOut2 (field_wspan_in_data hHi2 (by decide) w)
        · exact hOut2 (field_wspan_in_data hHi2 (by decide) w)
        · exact hOut2 (field_wspan_in_data hHi2 (by decide) w)
        · exact hOut2 (field_wspan_in_data hHi2 (by decide) w)
        · have hIn := field_wspan_in_data hHi1 (by decide) w
          unfold inSpan at hIn
          rw [hPD1] at hIn
          rcases hD01 with hd | hd
          all_goals omega
        · have hOff : GovProposal.yesVotesOff.toNat = 136 := rfl
          have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
              GovProposal.yesVotesOff).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + 136 := by
            rw [u64_add_toNat_noWrap (by omega), hPD0, hOff]
          unfold SymExec.WSpan at w
          rw [hAdd] at w
          omega
      have hPfx := prop_prefix136_eq (by
        dsimp only [slotOf]
        omega) hAg136
      have hRdPost : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key =
          GovProposal.read sPost (AccountView.dataPtr (slotOf c metas sg 0)) := by
        unfold propRecord Chain.acctOrEmpty
        rw [hSlot, govProp_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 _ hLen0P]
      refine ⟨by
          unfold Chain.acctOrEmpty
          rw [hSlot, readChainAcctFromSlot_owner]
          exact hHdr.1, by
          unfold Chain.acctOrEmpty
          rw [hSlot, readChainAcctFromSlot_size, hLen0P]
          rfl, by rw [hRdPost, hPfx.1, hPre0], by rw [hRdPost, hPfx.2.1, hPre0],
        by rw [hRdPost, hPfx.2.2, hPre0]⟩
  refine ⟨fun k hL hNV => ?_, fun k hL _ hP2 => ?_⟩
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      have hL0 : GovPropLive cfg (metas[0]'h0lt).key c :=
        ⟨hPostProp0.1.symm.trans hL.ownerProg, hSz0, hPostProp0.2.2.1.symm.trans hL.magic, by
          have hP := congrArg PropActionPayload.realm hPostProp0.2.2.2.2
          exact hP.symm.trans hL.realm⟩
      have hNV0 : (propRecord c (metas[0]'h0lt).key).actionKind ≠ 3 := by
        have hP := congrArg PropActionPayload.actionKind hPostProp0.2.2.2.2
        intro hEq
        exact hNV (hP.trans hEq)
      rw [hPostProp0.2.2.2.1, hPostProp0.2.2.2.2]
      exact hInv _ hL0 hNV0
    by_cases h1k : (metas[1]'h1lt).key = k
    · exact absurd (h1k ▸ hL.size) (hNon0Sz 1 h1lt hnd1 (Or.inl rfl))
    by_cases h2k : (metas[2]'h2lt).key = k
    · exact absurd (h2k ▸ hL.size) (hNon0Sz 2 h2lt hnd2 (Or.inr rfl))
    have hEq := hSameOf k h0k h1k h2k
    have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
    have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := congrArg GovProposal.readBytes hEq.2
    rw [hR] at hNV ⊢
    exact hInv k hL0 hNV
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      refine ⟨⟨hPostProp0.1.trans hL.ownerProg, hPostProp0.2.1, hPostProp0.2.2.1.trans hL.magic,
        (congrArg PropActionPayload.realm hPostProp0.2.2.2.2).trans hL.realm⟩,
        hPostProp0.2.2.2.1.trans hP2, hPostProp0.2.2.2.2⟩
    by_cases h1k : (metas[1]'h1lt).key = k
    · exact absurd (h1k ▸ hL.size) (by omega)
    by_cases h2k : (metas[2]'h2lt).key = k
    · exact absurd (h2k ▸ hL.size) (by omega)
    have hEq := hSameOf k h0k h1k h2k
    exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

end Percolator.Verify.TypedGovPropAuthStepB2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthStepB2."
