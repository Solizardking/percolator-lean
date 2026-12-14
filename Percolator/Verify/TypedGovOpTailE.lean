import Percolator.Verify.TypedGovOpTailD

/-!
# Escrow Tail Transition for `LockVoteCoins` (Op 1)

Proves that compiled `handleLockVoteCoins` (including its user-signed SPL Token `TransferChecked`
CPI, both distinct-account and self-transfer paths) either leaves `EscrowTail slotJ` byte-for-byte
unchanged, or requires `ownerKey ∈ signers` and preserves `dataLen = 88` and `unlockSlot` unchanged.
-/

namespace Percolator.Verify.TypedGovOpTailE

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovOpTailD

private theorem nonDup_of_stackFrame_marker {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hFr : SymExec.SymFrame (fun _ => False) (serializeTx c metas sg ix pid) s1)
    (hMk : s1.readU8 (slotOf c metas sg k) = ABI.nonDupMarker) :
    ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hKle : k ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    omega
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat := by
    rw [hv.accPtr_toNat hKle]
    omega
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hEq : s1.mem (slotOf c metas sg k) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg k) :=
    hFr.mem _ fun hBad => hBad.elim (by
      rw [hSp]
      omega) id
  exact nonDup_of_mem_marker hB hk (hEq.symm.trans hMk)

theorem op1_lockVoteCoins_step_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧
      sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot =
        escrowUnlockSlot c escrowKey) := by
  have hOkOrig := hOk
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hPreOrig := hPre
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.1 hPreOrig
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount
    AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec +split hPre
  all_goals try exact hLo
  all_goals try exact hHi
  · subst hret
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen7 : 7 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have h4lt : 4 < metas.length := by omega
    have h5lt : 5 < metas.length := by omega
    have h6lt : 6 < metas.length := by omega
    rw [ha0] at hcursor
    have ha1 : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
    subst ha1
    have ha2 : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
    subst ha2
    have ha3 : voterTok = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
    subst ha3
    have ha4 : mint = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hcursor_3
    subst ha4
    have ha5 : vault = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hcursor_4
    subst ha5
    have ha6 : tokProg = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hcursor_5
    subst ha6
    have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
    have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
    have hnd3 := nonDup_of_mem_marker hB h3lt hreq_10
    have hnd4 := nonDup_of_mem_marker hB h4lt hreq_13
    have hnd5 := nonDup_of_stackFrame_marker hB h5lt hF₁ hreq_23
    have hnd6 := nonDup_of_mem_marker hB h6lt hreq_11
    have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
    have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
    have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
    have h1ne : 1 ≠ j := by
      intro hEq
      subst hEq
      have hMag := (escrow_slot_magic hB hE hj hkj hndj).2.1
      have hZero : (serializeTx c metas sg ix cfg.govProg).readU32
          (AccountView.dataPtr (slotOf c metas sg 1)) = 0 := by
        simpa [u64_add_0] using hc
      have hBad : GOV_ESCROW_MAGIC = 0 := hMag.symm.trans hZero
      cases hBad
    have hHdr : ∀ k (hk : k < metas.length)
        (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
        accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
        accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
        mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size := fun k hk hndk =>
      header_fields_from_agree hB hk hndk
        (slot_header_eq_of_data_frame hB hk h1lt hndk hnd1 hSz1 hframe fun x hx => by
          rcases hx with (((w | w) | w) | w) | w
          all_goals exact field_wspan_in_data hHi1 (by decide) w)
    have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
    have hTokKey : accKey mid (slotOf c metas sg 6) = splTokenProgId :=
      (hHdr 6 h6lt hnd6).1.trans (hInfo6.2.2.2.1.symm.trans htokProg)
    have hMidSpLo : 376 ≤ mid.stackSp.toNat := by
      have := hstack.1
      have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hBig : 520 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := hstack.2
      omega
    have hCpiTail := tokenTransferChecked_preserves_tail hWf hB hE hj hkj hndj hLen7 hnd2 hnd3 hnd4
      hnd5 hnd6 hHdr hTokKey hMidHand hMidSpLo hMidSpHi hCpi
    left
    intro x hx
    exact (hCpiTail x hx).trans (escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW => by
      rcases hW with (((w | w) | w) | w) | w
      all_goals exact field_wspan_disj_tail hB hE h1lt hj h1ne hkj hnd1 hndj hSz1 (by decide) hy w) x hx)
  · subst hret
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen7 : 7 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have h4lt : 4 < metas.length := by omega
    have h5lt : 5 < metas.length := by omega
    have h6lt : 6 < metas.length := by omega
    rw [ha0] at hcursor
    have ha1 : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
    subst ha1
    have ha2 : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
    subst ha2
    have ha3 : voterTok = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
    subst ha3
    have ha4 : mint = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hcursor_3
    subst ha4
    have ha5 : vault = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hcursor_4
    subst ha5
    have ha6 : tokProg = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hcursor_5
    subst ha6
    have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
    have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
    have hnd3 := nonDup_of_mem_marker hB h3lt hreq_10
    have hnd4 := nonDup_of_mem_marker hB h4lt hreq_13
    have hnd5 := nonDup_of_stackFrame_marker hB h5lt hF₁ hreq_22
    have hnd6 := nonDup_of_mem_marker hB h6lt hreq_11
    have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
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
    have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
    have hTokKey : accKey mid (slotOf c metas sg 6) = splTokenProgId :=
      (hHdr 6 h6lt hnd6).1.trans (hInfo6.2.2.2.1.symm.trans htokProg)
    have hMidSpLo : 376 ≤ mid.stackSp.toNat := by
      have := hstack.1
      have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hBig : 520 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := hstack.2
      omega
    have hCpiTail := tokenTransferChecked_preserves_tail hWf hB hE hj hkj hndj hLen7 hnd2 hnd3 hnd4
      hnd5 hnd6 hHdr hTokKey hMidHand hMidSpLo hMidSpHi hCpi
    by_cases h1j : 1 = j
    · subst h1j
      right
      obtain ⟨_, r', _, _, e', v', _, _, _, _, m', hp', hc0', hc1', -, -, -, hLock', -, -, hLocked⟩ :=
        TypedGovernanceSpecs.gov_lock_credits_exact_amount ACC_MEM_LO _ _ hLo hHi hOkOrig
      have hMidEq : m' = mid := (SvmStep.ok.inj (hLock'.symm.trans hPreOrig)).2
      subst hMidEq
      have ⟨_, hr0, _, _⟩ := parseIxOnly_slot0 hB hp'
      subst hr0
      have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
      subst he1
      have hv2 : v' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
      subst hv2
      have hEsc := (escrow_slot_magic hB hE hj hkj hndj).2.2
      have hMagNe0 : (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 1))).magic ≠ 0 := by
        rw [hEsc, hE.magic]
        decide
      have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
      have hOwnerKey : (metas[2]'h2lt).key = ownerKey := by
        have hSame := hLocked.2.2.2.2.1 hMagNe0
        rw [hEsc, hE.owner] at hSame
        exact hInfo2.2.2.2.1.symm.trans hSame.symm
      have hSig : ownerKey ∈ sg := hOwnerKey ▸ hInfo2.2.2.2.2.2.2.2.1.mp hLocked.1
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      have h88 : VoteEscrow.size.toNat = 88 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 :=
        (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩).trans
          ((hHdr 1 h1lt hnd1).2.2.trans (congrArg UInt64.ofNat (hkj.symm ▸ hE.size)))
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
      have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size :=
        ⟨by omega, by omega⟩
      have hMidUl := ((hLocked.2.2.2.2.2 hSp1).2.1 hMagNe0).2
      have hUlNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.unlockSlotOff).toNat =
          (slotOf c metas sg 1).toNat + 168 := by
        have h80u : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPD1, h80u]
      have hPostEq : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
          (VoteEscrow.read m' (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
        unfold VoteEscrow.read
        exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩
      exact ⟨hSig, hLenPost, hPostEq.trans (hMidUl.trans (congrArg VoteEscrow.unlockSlot hEsc))⟩
    · left
      intro x hx
      exact (hCpiTail x hx).trans (escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW =>
        field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hy hW) x hx)

end Percolator.Verify.TypedGovOpTailE

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailE."
