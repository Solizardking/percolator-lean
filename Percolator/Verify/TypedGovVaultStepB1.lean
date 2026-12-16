import Percolator.Verify.TypedGovVaultStepB

/-! # `LockVoteCoins` (Op 1) Serialized-Tx Prefix Extraction -/

namespace Percolator.Verify.TypedGovVaultStepB1

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.TypedGovVaultStepB

theorem lockPrefix_facts {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hPre : lockPrefix ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok args mid) :
    ∃ (hLen7 : 7 ≤ metas.length) (amt : UInt64) (dec : UInt8)
      (_hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd6 : ((txAccSpecs c metas sg)[6]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false),
      args = (slotOf c metas sg 6, slotOf c metas sg 3, slotOf c metas sg 4,
        slotOf c metas sg 5, slotOf c metas sg 2, amt, dec) ∧
      0 < amt.toNat ∧
      mid.cpiHandler = defaultCpiHandler ∧
      376 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      metaIsWritable metas (metas[1]'(by omega)).key = true ∧
      (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 82 ∧
      (metas[2]'(by omega)).key ∈ sg ∧
      (metas[6]'(by omega)).key = splTokenProgId ∧
      ((metas[0]'(by omega)).key = cfg.realmKey → (metas[5]'(by omega)).key = cfg.vaultKey) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size x →
        mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∧
      (let pre := VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data
       let post := VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))
       (pre.magic = 0 ∧ post.magic = GOV_ESCROW_MAGIC ∧ post.realm = (metas[0]'(by omega)).key ∧
         post.owner = (metas[2]'(by omega)).key ∧ post.unlockSlot = 0 ∧ post.amount = amt) ∨
       (pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = (metas[0]'(by omega)).key ∧
         pre.owner = (metas[2]'(by omega)).key ∧ pre.amount.toNat + amt.toNat < 2 ^ 64 ∧
         post.magic = GOV_ESCROW_MAGIC ∧ post.realm = pre.realm ∧ post.owner = pre.owner ∧
         post.unlockSlot = pre.unlockSlot ∧ post.amount = pre.amount + amt)) := by
  have hPreOrig := hPre
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.1 hPreOrig
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, r', _, _, e', v', vt', m', va', tp', amt, dec, hArgs, hp', hc0', hc1', hc2', hc3', hc4', hc5',
    hAmtPos, hEscFn⟩ := lockPrefix_post_escrow hLo hHi hPreOrig
  obtain ⟨_, hr0, -, -⟩ := parseIxOnly_slot0 hB hp'
  subst hr0
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount
    AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec +split hPre
  all_goals try exact hLo
  all_goals try exact hHi
  all_goals
    obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
    have hLen7 : 7 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have h4lt : 4 < metas.length := by omega
    have h5lt : 5 < metas.length := by omega
    have h6lt : 6 < metas.length := by omega
    rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hkey_1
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
    have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
    subst he1
    have hv2 : v' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
    subst hv2
    have hvt3 : vt' = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hc2'
    subst hvt3
    have hm4 : m' = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hc3'
    subst hm4
    have hva5 : va' = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hc4'
    subst hva5
    have htp6 : tp' = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hc5'
    subst htp6
    have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
    have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
    have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
    have hnd3 := nonDup_of_mem_marker hB h3lt hreq_10
    have hnd4 := nonDup_of_mem_marker hB h4lt hreq_13
    have hnd6 := nonDup_of_mem_marker hB h6lt hreq_11
    have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
    have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
    have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
    have hInfo4 := serializeTx_slot_info c metas sg ix cfg.govProg hB h4lt hnd4
    have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
    have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
    have hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false := by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
      have h5le : 5 ≤ (txAccSpecs c metas sg).length := by
        rw [txAccSpecs_length]
        omega
      have hLo5 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 5).toNat := by
        rw [hv.accPtr_toNat h5le]
        omega
      have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
      have hEq := hF₁.mem (slotOf c metas sg 5) fun hBad => hBad.elim (by
        rw [hSp0]
        omega) False.elim
      first
      | exact nonDup_of_mem_marker hB h5lt (hEq.symm.trans hreq_23)
      | exact nonDup_of_mem_marker hB h5lt (hEq.symm.trans hreq_22)
    have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
    have hSpLoMid : 376 ≤ mid.stackSp.toNat := by
      have := hstack.1
      have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hBig : 600 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hSpHiMid : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := hstack.2
      omega
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hRlmV : (metas[0]'h0lt).key = cfg.realmKey → (metas[5]'h5lt).key = cfg.vaultKey := fun h0R => by
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovRealm.size := ⟨by omega, by omega⟩
      let rCodec : TypedStructCodec GovRealm := svm_codec GovRealm
      have hPreR : GovRealm.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 0)) =
          GovRealm.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
        (rCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0 fun k hk =>
          (hInfo0.2.2.2.2.2.2.2.2.2 k (by
            have : rCodec.size.toNat = 88 := rfl
            have : GovRealm.size.toNat = 88 := rfl
            omega)).symm).symm
      have hVeq : (GovRealm.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 0))).escrowVault = (metas[5]'h5lt).key :=
        hkey_1.trans hInfo5.2.2.2.1
      rw [hPreR, h0R, hR.realmVault] at hVeq
      exact hVeq.symm
    have hEscPost := by
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
      have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
      have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
      have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have hK0 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
          (slotOf c metas sg 0).toNat + 8 := by
        rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
      have hK2 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
        rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := ⟨by omega, by omega⟩
      let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
      have hPreE : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
          (AccountView.dataPtr (slotOf c metas sg 1)) =
          VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'h1lt).key).data :=
        (eCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[1]'h1lt).key).data) hSp1 fun k hk =>
          (hInfo1.2.2.2.2.2.2.2.2.2 k (by
            have : eCodec.size.toNat = 88 := rfl
            have : VoteEscrow.size.toNat = 88 := rfl
            omega)).symm).symm
      have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
      have hD12 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hDj0 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) 32 := by
        unfold spansDisjoint
        rw [hPD1, hK0, h32]
        rcases hD01 with hd | hd
        · right
          unfold slotOf at *
          omega
        · left
          unfold slotOf at *
          omega
      have hDj2 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size
          (AccountView.keyPtr (slotOf c metas sg 2)) 32 := by
        unfold spansDisjoint
        rw [hPD1, hK2, h32]
        rcases hD12 with hd | hd
        · left
          unfold slotOf at *
          omega
        · right
          unfold slotOf at *
          omega
      have hRes := hEscFn hSp1 (by omega) (by omega) (by omega) (by omega) hDj0 hDj2
      rw [hPreE, hInfo0.2.2.2.1, hInfo2.2.2.2.1] at hRes
      exact hRes
    refine ⟨hLen7, amt, dec, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hArgs, hAmtPos,
      hMidHand, hSpLoMid, hSpHiMid,
      hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid),
      hInfo1.2.2.2.2.1.symm.trans (hreq_7.trans hPid), hSz1,
      hInfo1.2.2.2.2.2.2.2.2.1.mp hreq_6,
      slot_size_of_read hB h4lt hnd4 hreq_15,
      hInfo2.2.2.2.2.2.2.2.1.mp hreq_12,
      hInfo6.2.2.2.1.symm.trans htokProg, hRlmV, fun x hx hNot => ?_, hEscPost⟩
    have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
    refine hframe.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) fun hW => hNot ?_
    try exact field_wspan_in_data hHi1 (by decide) hW
    try
      rcases hW with (((w | w) | w) | w) | w
      all_goals exact field_wspan_in_data hHi1 (by decide) w

end Percolator.Verify.TypedGovVaultStepB1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepB1."
