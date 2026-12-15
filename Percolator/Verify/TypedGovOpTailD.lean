import Percolator.Verify.TypedGovSplTailHelpers

/-!
# Escrow Tail Transition for `UnlockVoteCoins` (Op 2)

Proves that compiled `handleUnlockVoteCoins` (including its PDA-signed SPL Token
`TransferChecked` CPI) either leaves `EscrowTail slotJ` byte-for-byte unchanged, or requires
`ownerKey ∈ signers` and preserves `dataLen = 88` and `unlockSlot` unchanged.
-/

namespace Percolator.Verify.TypedGovOpTailD

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC
open Percolator.Verify.TypedGovSplTailHelpers

theorem op2_unlockVoteCoins_step_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧
      sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot =
        escrowUnlockSlot c escrowKey) := by
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hPreOrig := hPre
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold unlockPrefix checkRec checkUserSplAccount AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  subst hret
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen8 : 8 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  rw [ha0] at hcursor hCpi
  have ha1 : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : owner = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : ownerTok = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have ha4 : mint = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hcursor_3
  subst ha4
  have ha5 : vault = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hcursor_4
  subst ha5
  have ha6 : escAuth = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hcursor_5
  subst ha6
  have ha7 : tokProg = slotOf c metas sg 7 := nextCursor_eq_slot hB h6lt hcursor_6
  subst ha7
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_17
  have hnd5 := nonDup_of_mem_marker hB h5lt hreq_11
  have hnd7 := nonDup_of_mem_marker hB h7lt hreq_13
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hHdr : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
      accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
      mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size := fun k hk hndk =>
    header_fields_from_agree hB hk hndk
      (slot_header_eq_of_data_frame hB hk h1lt hndk hnd1 hSz1 hframe fun x hx =>
        field_wspan_in_data hHi1 (by decide) hx)
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.govProg hB h3lt hnd3
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.govProg hB h7lt hnd7
  have hTokKey : accKey mid (slotOf c metas sg 7) = splTokenProgId :=
    (hHdr 7 h7lt hnd7).1.trans (hInfo7.2.2.2.1.symm.trans htokProg)
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.2.1 hPreOrig
  have hMidSpLo : 448 ≤ mid.stackSp.toNat := by
    have := hstack.1
    have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 488 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hCpiF := tokenTransferCheckedSigned_general_frame
    (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg) hMidHand hMidSpLo hMidSpHi
    hInfo7.1 (by
      have := hInfo7.2.1
      omega) hTokKey
    ⟨hInfo5.1, by
      rw [(hHdr 5 h5lt hnd5).2.2]
      have hSm := hB.2.1 (metas[5]'h5lt) (List.getElem_mem h5lt)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have := hInfo5.2.1
      omega⟩
    ⟨hInfo3.1, by
      rw [(hHdr 3 h3lt hnd3).2.2]
      have hSm := hB.2.1 (metas[3]'h3lt) (List.getElem_mem h3lt)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have := hInfo3.2.1
      omega⟩
    hCpi
  have hNe53 : accKey mid (slotOf c metas sg 5) ≠ accKey mid (slotOf c metas sg 3) := by
    rw [(hHdr 5 h5lt hnd5).1, (hHdr 3 h3lt hnd3).1]
    exact txAccSpecs_nonDup_key_ne c metas sg h5lt h3lt (by decide) hnd5 hnd3
  have hDst3 := hCpiF.2.2.2.2.2.1 hNe53
  have h5ne : 5 ≠ j := by
    intro hEq
    subst hEq
    exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans
      ((hHdr 5 h5lt hnd5).2.1.symm.trans hCpiF.2.2.2.2.1))
  have h3ne : 3 ≠ j := by
    intro hEq
    subst hEq
    exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans
      ((hHdr 3 h3lt hnd3).2.1.symm.trans hDst3.1))
  have hSz5 := size_165_of_read hB h5lt ((hHdr 5 h5lt hnd5).2.2.symm.trans hCpiF.2.2.2.2.2.2.2.1)
  have hSz3 := size_165_of_read hB h3lt ((hHdr 3 h3lt hnd3).2.2.symm.trans hDst3.2)
  have hCpiTail : ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = mid.mem x := by
    intro x hx
    have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
    have hD5 := spl_span_disj_tail hB hE h5lt hj h5ne hkj hnd5 hndj hSz5 hx
    have hD3 := spl_span_disj_tail hB hE h3lt hj h3ne hkj hnd3 hndj hSz3 hx
    exact hCpiF.2.2.2.2.2.2.2.2 x (escrowTail_ge_stackHi hInfoJ.1 hx) hD5.1 hD3.2.1 hD5.2.2 hD3.2.2
  by_cases h1j : 1 = j
  · subst h1j
    right
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
    have hOwnerKey : (metas[2]'h2lt).key = ownerKey := by
      have hEsc := (escrow_slot_magic hB hE hj hkj hndj).2.2
      have hEo : (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 1))).owner = ownerKey := by
        rw [hEsc]
        exact hE.owner
      exact hInfo2.2.2.2.1.symm.trans (hkey_1.symm.trans hEo)
    have hSig : ownerKey ∈ sg := hOwnerKey ▸ hInfo2.2.2.2.2.2.2.2.1.mp hreq_14
    have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 :=
      (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩).trans
        ((hHdr 1 h1lt hnd1).2.2.trans (congrArg UInt64.ofNat (hkj.symm ▸ hE.size)))
    have hUlNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.unlockSlotOff).toNat =
        (slotOf c metas sg 1).toNat + 168 := by
      have h80u : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPD1, h80u]
    have hUlPost : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
        escrowUnlockSlot c escrowKey := by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
      have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
      have hAmtNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.amountOff).toNat =
          (slotOf c metas sg 1).toNat + 160 := by
        have h72 : VoteEscrow.amountOff.toNat = 72 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPD1, h72]
      have hMidUl : (VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
          (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
        unfold VoteEscrow.read
        refine slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hframe.mem x fun hBad =>
          hBad.elim (by
            rw [hSp0]
            omega) fun hW => ?_
        unfold SymExec.WSpan at hW
        rw [hAmtNW] at hW
        have h1 : x.toNat + (2 ^ 64 - ((slotOf c metas sg 1).toNat + 160)) =
            2 ^ 64 + (x.toNat - ((slotOf c metas sg 1).toNat + 160)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
        omega
      have hPostEq : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
          (VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
        unfold VoteEscrow.read
        exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩
      exact hPostEq.trans (hMidUl.trans (congrArg VoteEscrow.unlockSlot
        (escrow_slot_magic hB hE hj hkj hndj).2.2))
    exact ⟨hSig, hLenPost, hUlPost⟩
  · left
    intro x hx
    exact (hCpiTail x hx).trans (escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW =>
      field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hy hW) x hx)

end Percolator.Verify.TypedGovOpTailD

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailD."
