import Percolator.Verify.TypedGovSplTailHelpers
/-! Escrow-tail transition for `UnlockVoteCoins` (op 2, including its PDA-signed `TransferChecked` CPI): the tail is
kept, or the owner signed and both `dataLen = 88` and `unlockSlot` are unchanged. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailD
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs Percolator GovernanceModule AbstractGovUnlockLayout
open TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB AbstractGovOpTailC
open TypedGovSplTailHelpers
theorem op2_unlockVoteCoins_step_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧ sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot =
        escrowUnlockSlot c escrowKey) := by
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hPreOrig := hPre
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 41 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold unlockPrefix checkRec checkUserSplAccount AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  subst hret
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen8 : 8 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h1lt : 1 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  rw [ha0] at hcursor hCpi
  obtain rfl : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
  obtain rfl : owner = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  obtain rfl : ownerTok = slotOf c metas sg 3 := nextCursor_eq_slot hB (by omega) hcursor_2
  obtain rfl : mint = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hcursor_3
  obtain rfl : vault = slotOf c metas sg 5 := nextCursor_eq_slot hB (by omega) hcursor_4
  obtain rfl : escAuth = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hcursor_5
  obtain rfl : tokProg = slotOf c metas sg 7 := nextCursor_eq_slot hB (by omega) hcursor_6
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_17
  have hnd5 := nonDup_of_mem_marker hB h5lt hreq_11
  have hnd7 := nonDup_of_mem_marker hB h7lt hreq_13
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  obtain ⟨hLo1, hHi1, hPD1, -⟩ := slot_data_bounds hB h1lt hnd1 hSz1
  have hHdr : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
      accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
      mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size ∧ ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat ∧
      (slotOf c metas sg k).toNat + 88 + (mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset)).toNat <
        2 ^ 64 := fun k hk hndk => by
    have h := header_fields_from_agree hB hk hndk (slot_header_eq_of_data_frame hB hk h1lt hndk hnd1 hSz1 hframe
      fun x hx => field_wspan_in_data hHi1 (by decide) hx)
    have hInfo := serializeTx_slot_info c metas sg ix cfg.govProg hB hk hndk
    have hSm := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    refine ⟨h.1, h.2.1, h.2.2, hInfo.1, ?_⟩
    rw [h.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hH : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size + _ < 2 ^ 64 := hInfo.2.1
    omega
  obtain ⟨hK3, hO3, hL3, hOk3⟩ := hHdr 3 h3lt hnd3
  obtain ⟨hK5, hO5, hL5, hOk5⟩ := hHdr 5 h5lt hnd5
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.govProg hB h7lt hnd7
  have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  have hBig : 488 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨hStLo, hStHi⟩ := hstack
  rw [hSp0] at hStLo hStHi
  have hCpiF := tokenTransferCheckedSigned_general_frame (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg)
    (cpiHandlerFree_preserves_cpiHandler
      (AbstractGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.2.1 hPreOrig)
    (by omega) (by omega) hInfo7.1 (by
      have := hInfo7.2.1
      omega) ((hHdr 7 h7lt hnd7).1.trans (hInfo7.2.2.2.1.symm.trans htokProg)) hOk5 hOk3 hCpi
  have hDst3 := hCpiF.2.2.2.2.2.1 (by
    rw [hK5, hK3]
    exact txAccSpecs_nonDup_key_ne c metas sg h5lt h3lt (by decide) hnd5 hnd3)
  have h5ne : 5 ≠ j := by
    rintro rfl
    exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans (hO5.symm.trans hCpiF.2.2.2.2.1))
  have h3ne : 3 ≠ j := by
    rintro rfl
    exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans (hO3.symm.trans hDst3.1))
  have hSz5 := size_165_of_read hB h5lt (hL5.symm.trans hCpiF.2.2.2.2.2.2.2.1)
  have hSz3 := size_165_of_read hB h3lt (hL3.symm.trans hDst3.2)
  have hCpiTail : ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = mid.mem x := fun x hx =>
    have hD5 := spl_span_disj_tail hB hE h5lt hj h5ne hkj hnd5 hndj hSz5 hx
    have hD3 := spl_span_disj_tail hB hE h3lt hj h3ne hkj hnd3 hndj hSz3 hx
    hCpiF.2.2.2.2.2.2.2.2 x (escrowTail_ge_stackHi (serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj).1 hx)
      hD5.1 hD3.2.1 hD5.2.2 hD3.2.2
  by_cases h1j : 1 = j
  · subst h1j
    right
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hUlNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.unlockSlotOff).toNat =
        (slotOf c metas sg 1).toNat + 168 := by
      have h80u : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPD1, h80u]
    have hAmtNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.amountOff).toNat =
        (slotOf c metas sg 1).toNat + 160 := by
      have h72 : VoteEscrow.amountOff.toNat = 72 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPD1, h72]
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMidUl : (VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
        (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
      unfold VoteEscrow.read
      refine slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hframe.mem x fun hBad => hBad.elim (by
        rw [hSp0]
        omega) fun hW => ?_
      unfold SymExec.WSpan at hW
      rw [hAmtNW] at hW
      omega
    have hPostUl : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
        (VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
      unfold VoteEscrow.read
      exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩
    exact ⟨(escrow_owner_signer hB hE hj hkj hndj (by omega) hreq_9 hkey_1 hreq_14).2,
      (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩).trans
        ((hHdr 1 h1lt hnd1).2.2.1.trans (congrArg UInt64.ofNat (hkj.symm ▸ hE.size))),
      hPostUl.trans (hMidUl.trans (congrArg VoteEscrow.unlockSlot (escrow_slot_magic hB hE hj hkj hndj).2.2))⟩
  · left
    intro x hx
    exact (hCpiTail x hx).trans (escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW =>
      field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hy hW) x hx)
end Percolator.Verify.AbstractGovOpTailD

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailD."
