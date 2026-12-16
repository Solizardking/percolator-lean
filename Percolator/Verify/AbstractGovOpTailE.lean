import Percolator.Verify.AbstractGovOpTailD
/-! Escrow tail transition for compiled `LockVoteCoins` (op 1, SPL `TransferChecked` CPI) plus slot-pointer helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailE
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs SplTransferAuto Percolator GovernanceModule
open AbstractGovUnlockLayout TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB
open AbstractGovOpTailC TypedGovSplTailHelpers AbstractGovOpTailD
/-- A non-dup slot lies above the stack, inside account memory, and its padded extent does not wrap. -/
theorem govSlot_bounds {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false) :
    STACK_MEM_HI.toNat ≤ (slotOf c metas sg k).toNat ∧ ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat ∧
      (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size + 10240 < 2 ^ 64 :=
  have h := serializeTx_slot_info c metas sg ix ⟨0, 0, 0, 0⟩ hB hk hnd
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1, h.1, h.2.1⟩
/-- The account key is determined by header bytes `[a + 8, a + 40)`. -/
theorem govKey_agree {s1 s2 : SvmState} {a : Ptr} (hNW : a.toNat + 40 < 2 ^ 64)
    (h : ∀ x : Ptr, a.toNat + 8 ≤ x.toNat → x.toNat < a.toNat + 40 → s1.mem x = s2.mem x) :
    accKey s1 a = accKey s2 a := by
  have hK := keyPtr_toNat_of_lt (a := a) (by omega)
  exact slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => h x (by omega) (by omega)
/-- The `dataLen` header word is determined by header bytes `[a + 80, a + 88)`. -/
theorem govLen_agree {s1 s2 : SvmState} {a : Ptr} (hNW : a.toNat + 88 < 2 ^ 64)
    (h : ∀ x : Ptr, a.toNat + 80 ≤ x.toNat → x.toNat < a.toNat + 88 → s1.mem x = s2.mem x) :
    s1.readU64 (a + ABI.accDataLenOffset) = s2.readU64 (a + ABI.accDataLenOffset) := by
  have hL : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    omega)
  exact slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => h x (by omega) (by omega)
private theorem nonDup_of_stackFrame_marker {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 : SvmState} (hB : AgaveTxBounds c metas sg ix) {k : Nat}
    (hk : k < metas.length) (hFr : SymExec.SymFrame (fun _ => False) (serializeTx c metas sg ix pid) s1)
    (hMk : s1.readU8 (slotOf c metas sg k) = ABI.nonDupMarker) :
    ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo := (serializeTx_valid_input_of_bounds c metas sg ix pid hB).accPtr_toNat (k := k) (by
    rw [txAccSpecs_length]
    omega)
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  exact nonDup_of_mem_marker hB hk ((hFr.mem _ fun hBad => hBad.elim (by
    rw [hSp, hLo]
    omega) id).symm.trans hMk)
/-- Op 1 either preserves the escrow tail or is owner-signed and keeps `dataLen = 88` and `unlockSlot`. -/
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
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hPreOrig := hPre
  have hMidHand : mid.cpiHandler = defaultCpiHandler := cpiHandlerFree_preserves_cpiHandler
    (AbstractGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.1 hPre
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount
    AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec +split hPre
  all_goals try exact hLo
  all_goals try exact hHi
  all_goals
    subst hret
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen7 : 7 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    rw [ha0] at hcursor
    obtain rfl : escrow = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
    obtain rfl : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
    obtain rfl : voterTok = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
    obtain rfl : mint = slotOf c metas sg 4 := nextCursor_eq_slot hB (by omega) hcursor_3
    obtain rfl : vault = slotOf c metas sg 5 := nextCursor_eq_slot hB (by omega) hcursor_4
    obtain rfl : tokProg = slotOf c metas sg 6 := nextCursor_eq_slot hB (by omega) hcursor_5
    have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
    have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
    have hnd3 := nonDup_of_mem_marker hB (k := 3) (by omega) hreq_10
    have hnd4 := nonDup_of_mem_marker hB (k := 4) (by omega) hreq_13
    have hnd5 := nonDup_of_stackFrame_marker hB (k := 5) (by omega) hF₁ (by assumption)
    have hnd6 := nonDup_of_mem_marker hB (k := 6) (by omega) hreq_11
    have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
    obtain ⟨hSt1, -, hHi1⟩ := govSlot_bounds hB h1lt hnd1
    rw [hSz1] at hHi1
    have hHdr : ∀ k (hk : k < metas.length)
        (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
        accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
        accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
        mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size := fun k hk hndk =>
      header_fields_from_agree hB hk hndk
        (slot_header_eq_of_data_frame hB hk h1lt hndk hnd1 hSz1 hframe fun x hx => by
          first
          | exact field_wspan_in_data hHi1 (by decide) hx
          | rcases hx with (((w | w) | w) | w) | w
            all_goals exact field_wspan_in_data hHi1 (by decide) w)
    have hTokKey : accKey mid (slotOf c metas sg 6) = splTokenProgId := (hHdr 6 (by omega) hnd6).1.trans
      ((serializeTx_slot_info c metas sg ix cfg.govProg hB (by omega) hnd6).2.2.2.1.symm.trans htokProg)
    have hBig : 520 ≤ STACK_MEM_HI.toNat := by decide
    have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hCpiTail := tokenTransferChecked_preserves_tail hWf hB hE hj hkj hndj hLen7 hnd2 hnd3 hnd4
      hnd5 hnd6 hHdr hTokKey hMidHand (Nat.le_trans (by omega) hstack.1) (Nat.le_trans hstack.2 (by omega)) hCpi
    have hNe : 1 ≠ j → ∀ x, EscrowTail (slotOf c metas sg j) x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun h1j x hx =>
      (hCpiTail x hx).trans (escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW => by
        first
        | exact field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hy hW
        | rcases hW with (((w | w) | w) | w) | w
          all_goals exact field_wspan_disj_tail hB hE h1lt hj h1j hkj hnd1 hndj hSz1 (by decide) hy w) x hx)
  · refine Or.inl (hNe fun hEq => ?_)
    subst hEq
    have hZero : (serializeTx c metas sg ix cfg.govProg).readU32 (AccountView.dataPtr (slotOf c metas sg 1)) = 0 := by
      simpa [u64_add_0] using hc
    cases (escrow_slot_magic hB hE hj hkj hndj).2.1.symm.trans hZero
  · by_cases h1j : 1 = j
    · subst h1j
      obtain ⟨_, r', _, _, e', v', _, _, _, _, m', hp', hc0', hc1', -, -, -, hLock', -, -, hLocked⟩ :=
        AbstractGovernanceSpecs.gov_lock_credits_exact_amount ACC_MEM_LO _ _ hLo hHi hOk
      have hMidEq : m' = mid := (SvmStep.ok.inj (hLock'.symm.trans hPreOrig)).2
      subst hMidEq
      have ⟨_, hr0, _, _⟩ := parseIxOnly_slot0 hB hp'
      subst hr0
      have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hc0'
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
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      have h88 : VoteEscrow.size.toNat = 88 := rfl
      have hUlNW : (AccountView.dataPtr (slotOf c metas sg 1) + VoteEscrow.unlockSlotOff).toNat =
          (slotOf c metas sg 1).toNat + 168 := by
        have h80u : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPD1, h80u]
      have hPostEq : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot =
          (VoteEscrow.read m' (AccountView.dataPtr (slotOf c metas sg 1))).unlockSlot := by
        unfold VoteEscrow.read
        exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨by omega, by omega⟩
      exact Or.inr ⟨hOwnerKey ▸ hInfo2.2.2.2.2.2.2.2.1.mp hLocked.1,
        (govLen_agree (by omega) fun x hx1 hx2 => hCpiTail x ⟨hx1, by omega⟩).trans
          ((hHdr 1 h1lt hnd1).2.2.trans (congrArg UInt64.ofNat (hkj.symm ▸ hE.size))),
        hPostEq.trans ((((hLocked.2.2.2.2.2 ⟨by omega, by omega⟩).2.1 hMagNe0).2).trans
          (congrArg VoteEscrow.unlockSlot hEsc))⟩
    · exact Or.inl (hNe h1j)
end Percolator.Verify.AbstractGovOpTailE
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailE."
