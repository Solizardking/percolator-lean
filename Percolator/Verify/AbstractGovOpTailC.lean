import Percolator.Verify.AbstractGovOpTailB
/-! Escrow-tail transition for `CastVote` (op 4): the tail is kept, or the owner signed, `dataLen` stays 88 and
`unlockSlot` becomes `max unlockSlot prop.votingEndSlot` for the live proposal in slot 0. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailC
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs SplTransferAuto Percolator GovernanceModule
open AbstractGovUnlockLayout TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB
variable {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray}
/-- The data regions of two distinct sized non-dup slots are disjoint. -/
private theorem data_spans_disj (hB : AgaveTxBounds c metas sg ix) {i k : Nat} (hi : i < metas.length)
    (hk : k < metas.length) (hne : i ≠ k)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {szI szK : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = szI.toNat)
    (hSzK : (c.acctOrEmpty (metas[k]'hk).key).data.size = szK.toNat) :
    spansDisjoint (AccountView.dataPtr (slotOf c metas sg i)) szI (AccountView.dataPtr (slotOf c metas sg k)) szK := by
  have hD : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg k).toNat ∨
    (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg i).toNat :=
    serializeTx_nonDup_disj_slots c metas sg ix (metas[i]'hi).key hB hi hk hne hndi hndk
  unfold spansDisjoint
  rw [(slot_data_bounds hB hi hndi hSzI).2.2.1, (slot_data_bounds hB hk hndk hSzK).2.2.1]
  omega
theorem op4_castVote_step_tail {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c) {j : Nat} (hj : j < metas.length)
    (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCastVote ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧ sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      metas[1]?.map TxAccMeta.key = some escrowKey ∧ metas[3]?.map TxAccMeta.key = some ownerKey ∧
      ∃ propKey : Pubkey, metas[0]?.map TxAccMeta.key = some propKey ∧
        (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC ∧
        (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot.toNat =
          max (escrowUnlockSlot c escrowKey).toNat
            (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat) := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 145 ≤ STACK_MEM_HI.toNat)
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
  obtain rfl : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  obtain rfl : voteRec = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  obtain rfl : voter = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_13
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_16
  by_cases h1j : 1 = j
  · subst h1j
    right
    obtain ⟨hOwnerKey, hSig⟩ := escrow_owner_signer hB hE hj hkj hndj h3lt hreq_9 hkey hreq_10
    obtain ⟨-, -, -, hSp0⟩ := slot_data_bounds hB h0lt hnd0 hSz0
    obtain ⟨-, hHi1, hPD1, hSp1⟩ := slot_data_bounds hB h1lt hnd1 hSz1
    have hLenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 := by
      refine slot_len_eq_of_data_only hB hj hndj (hkj.symm ▸ hE.size) hframe fun x hx1 hx2 hW => ?_
      have hTail : EscrowTail (slotOf c metas sg 1) x := ⟨hx1, by omega⟩
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      iterate 5 exact escTail_miss hB hE hj hkj hndj h2lt hreq_13 hreq_16 (.inl (by decide)) (by decide) hTail w
      · have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        omega
      · exact escTail_miss hB hE hj hkj hndj h0lt hreq_1 hreq_3 (.inl (by decide)) (by decide) hTail w
    let pCodec : TypedStructCodec GovProposal := svm_codec GovProposal
    have hPropRead : GovProposal.read (serializeTx c metas sg ix cfg.govProg)
        (AccountView.dataPtr (slotOf c metas sg 0)) =
        GovProposal.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
      (pCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0 fun k hk => by
        have hCsz : pCodec.size.toNat = 144 := rfl
        have h144 : GovProposal.size.toNat = 144 := rfl
        exact ((serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0).2.2.2.2.2.2.2.2.2 k (by omega)).symm).symm
    have hUlNat : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot.toNat =
        max (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot.toNat
          (GovProposal.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 0))).votingEndSlot.toNat := by
      obtain ⟨-, n', p', ix', pid', e', r', v', hp', hc0', hc1', hc2', hCast⟩ :=
        AbstractGovernanceSpecs.gov_castVote_no_double_vote_and_locks_past_end ACC_MEM_LO _ _ hLo hHi hOkOrig
      obtain ⟨-, rfl, -, -⟩ := parseIxOnly_slot0 hB hp'
      obtain rfl : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
      obtain rfl : r' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
      exact (hCast.2.2.2.2.2.2.2.2 hSp0 hSp1 (slot_data_bounds hB h2lt hnd2 hSz2).2.2.2
        (data_spans_disj hB h2lt h1lt (by decide) hnd2 hnd1 hSz2 hSz1)
        (data_spans_disj hB h2lt h0lt (by decide) hnd2 hnd0 hSz2 hSz0)
        (data_spans_disj hB h1lt h0lt (by decide) hnd1 hnd0 hSz1 hSz0)).2.1
    refine ⟨hSig, hLenPost, by
      rw [List.getElem?_eq_getElem h1lt]
      exact congrArg some hkj, by
      rw [List.getElem?_eq_getElem h3lt]
      exact congrArg some hOwnerKey, (metas[0]'h0lt).key, by
      rw [List.getElem?_eq_getElem h0lt]
      rfl, by
      rw [← hPropRead]
      simpa [GovProposal.read, u64_add_0] using hreq_4, ?_⟩
    rw [hUlNat, (escrow_slot_magic hB hE hj hkj hndj).2.2, hPropRead]
    rfl
  · left
    refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
    rcases hW with (((((w | w) | w) | w) | w) | w) | w
    iterate 5 exact escTail_miss hB hE hj hkj hndj h2lt hreq_13 hreq_16 (.inl (by decide)) (by decide) hx w
    · exact field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hx w
    · exact escTail_miss hB hE hj hkj hndj h0lt hreq_1 hreq_3 (.inl (by decide)) (by decide) hx w
end Percolator.Verify.AbstractGovOpTailC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailC."
