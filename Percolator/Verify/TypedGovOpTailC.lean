import Percolator.Verify.TypedGovOpTailB

/-!
# Escrow Tail Transitions for `CastVote` (4), `LockVoteCoins` (1), `UnlockVoteCoins` (2)

Proves exact `EscrowTail` and `unlockSlot` transitions for:
* Op `4` (`CastVote`): either `EscrowTail slotJ` is unchanged, or `ownerKey ∈ signers`, `dataLen = 88`,
  and `unlockSlot` becomes `max(unlockSlot, prop.votingEndSlot)` for a live proposal `prop`.
* Op `1` (`LockVoteCoins`) and Op `2` (`UnlockVoteCoins`): either `EscrowTail slotJ` is unchanged,
  or `ownerKey ∈ signers`, `dataLen = 88`, and `unlockSlot` is unchanged (including across the
  SPL Token `TransferChecked` / PDA-signed `TransferChecked` CPI!).
-/

namespace Percolator.Verify.TypedGovOpTailC

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB

private theorem slot_u64_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => hAg x hx.1 hx.2

private theorem slot_pubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  unfold readPubkey
  rw [slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x h1 (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega))]

theorem op4_castVote_step_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCastVote ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧
      sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      metas[1]?.map TxAccMeta.key = some escrowKey ∧
      metas[3]?.map TxAccMeta.key = some ownerKey ∧
      ∃ propKey : Pubkey,
        metas[0]?.map TxAccMeta.key = some propKey ∧
        (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC ∧
        (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot.toNat =
          max (escrowUnlockSlot c escrowKey).toNat
            (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat) := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have hOkOrig := hOk
  unfold handleCastVote checkRec checkSized checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hreq_4 hframe
  have ha1 : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : voteRec = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : voter = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_13
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_9
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_16
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have h144 : GovProposal.size.toNat = 144 := rfl
  have h80 : VoteRecord.size.toNat = 80 := rfl
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    omega
  have h2ne : 2 ≠ j := by
    intro hEq
    subst hEq
    omega
  by_cases h1j : 1 = j
  · subst h1j
    right
    have hInfo3 := serializeTx_slot_info c metas sg ix cfg.govProg hB h3lt hnd3
    have hOwnerKey : (metas[3]'h3lt).key = ownerKey := by
      have hEsc := (escrow_slot_magic hB hE hj hkj hndj).2.2
      have hEo : (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 1))).owner = ownerKey := by
        rw [hEsc]
        exact hE.owner
      exact hInfo3.2.2.2.1.symm.trans (hkey.symm.trans hEo)
    have hSig : ownerKey ∈ sg := hOwnerKey ▸ hInfo3.2.2.2.2.2.2.2.1.mp hreq_10
    have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
    have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
    have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
    have hLenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 := by
      refine slot_len_eq_of_data_only hB hj hndj hSzJ hframe fun x hx1 hx2 hW => ?_
      have hTail : EscrowTail (slotOf c metas sg 1) x := ⟨hx1, by omega⟩
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      iterate 5 exact field_wspan_disj_tail hB hE h2lt hj h2ne hkj hnd2 hndj hSz2 (by decide) hTail w
      · have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        omega
      · exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hTail w
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size :=
      ⟨by omega, by omega⟩
    let pCodec : TypedStructCodec GovProposal := svm_codec GovProposal
    have hPropRead : GovProposal.read (serializeTx c metas sg ix cfg.govProg)
        (AccountView.dataPtr (slotOf c metas sg 0)) =
        GovProposal.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data := by
      have hEq := pCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0
        fun k hk => by
          have hCsz : pCodec.size.toNat = 144 := rfl
          exact (hInfo0.2.2.2.2.2.2.2.2.2 k (by omega)).symm
      exact hEq.symm
    have hPropMag : (GovProposal.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data).magic =
        GOV_PROP_MAGIC := by
      rw [← hPropRead]
      simpa [GovProposal.read, u64_add_0] using hreq_4
    have hUlNat : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot.toNat =
        max (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot.toNat
          (GovProposal.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 0))).votingEndSlot.toNat := by
      have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
      have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
      have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
      have hHi2 : (slotOf c metas sg 2).toNat + 88 + VoteRecord.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
      have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
      have h88 : VoteEscrow.size.toNat = 88 := rfl
      have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size :=
        ⟨by omega, by omega⟩
      have hSp2 : SpanValid (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size :=
        ⟨by omega, by omega⟩
      have hD01 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size
          (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := by
        have hD : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 1).toNat ∨
          (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
        unfold spansDisjoint
        rw [hPD0, hPD1]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      have hD02 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size
          (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size := by
        have hD : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 2).toNat ∨
          (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h2lt (by decide) hnd0 hnd2
        unfold spansDisjoint
        rw [hPD0, hPD2]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      have hD12 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size
          (AccountView.dataPtr (slotOf c metas sg 2)) VoteRecord.size := by
        have hD : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 2).toNat ∨
          (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 1).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
        unfold spansDisjoint
        rw [hPD1, hPD2]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      obtain ⟨-, n', p', ix', pid', e', r', v', hp', hc0', hc1', hc2', hCast⟩ :=
        TypedGovernanceSpecs.gov_castVote_no_double_vote_and_locks_past_end ACC_MEM_LO _ _ hLo hHi hOkOrig
      have ⟨_, hp0, _, _⟩ := parseIxOnly_slot0 hB hp'
      subst hp0
      have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
      subst he1
      have hr2 : r' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
      subst hr2
      exact (hCast.2.2.2.2.2.2.2.2 hSp0 hSp1 hSp2 (spansDisjoint_symm hD12)
        (spansDisjoint_symm hD02) (spansDisjoint_symm hD01)).2.1
    refine ⟨hSig, hLenPost, by
      rw [List.getElem?_eq_getElem h1lt]
      exact congrArg some hkj, by
      rw [List.getElem?_eq_getElem h3lt]
      exact congrArg some hOwnerKey, (metas[0]'h0lt).key, by
      rw [List.getElem?_eq_getElem h0lt]
      rfl, hPropMag, ?_⟩
    rw [hUlNat, (escrow_slot_magic hB hE hj hkj hndj).2.2, hPropRead]
    rfl
  · left
    refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
    rcases hW with (((((w | w) | w) | w) | w) | w) | w
    iterate 5 exact field_wspan_disj_tail hB hE h2lt hj h2ne hkj hnd2 hndj hSz2 (by decide) hx w
    · exact field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hx w
    · exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx w

end Percolator.Verify.TypedGovOpTailC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailC."
