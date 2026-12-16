import Percolator.Verify.AbstractGovVaultStepC

/-! # `UnlockVoteCoins` (Op 2) Serialized-Tx Prefix Extraction -/

namespace Percolator.Verify.AbstractGovUnlockCpiPre

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.AbstractGovVaultStepC

theorem unlockPrefix_facts {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView ×
      AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hPre : unlockPrefix ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok args mid) :
    ∃ (hLen8 : 8 ≤ metas.length) (amt : UInt64) (dec bump : UInt8)
      (_hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd6 : ((txAccSpecs c metas sg)[6]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
      (_hnd7 : ((txAccSpecs c metas sg)[7]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false),
      args = (slotOf c metas sg 7, slotOf c metas sg 5, slotOf c metas sg 4,
        slotOf c metas sg 3, slotOf c metas sg 6, amt, dec,
        AccountView.keyPtr (slotOf c metas sg 0), bump) ∧
      0 < amt.toNat ∧
      mid.cpiHandler = defaultCpiHandler ∧
      mid.callerProgramId = pubkeyToBytes cfg.govProg ∧
      449 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      metaIsWritable metas (metas[1]'(by omega)).key = true ∧
      (metas[2]'(by omega)).key ∈ sg ∧
      (metas[5]'(by omega)).key ≠ (metas[3]'(by omega)).key ∧
      (metas[7]'(by omega)).key = splTokenProgId ∧
      ((metas[0]'(by omega)).key = cfg.realmKey → (metas[5]'(by omega)).key = cfg.vaultKey) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size x →
        mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∧
      (let pre := VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data
       let post := VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1))
       pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = (metas[0]'(by omega)).key ∧
       pre.owner = (metas[2]'(by omega)).key ∧ amt.toNat ≤ pre.amount.toNat ∧
       post = { pre with amount := pre.amount - amt }) := by
  have hPreOrig := hPre
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (AbstractGovernanceSpecs.gov_no_mint_authority_or_treasury ACC_MEM_LO).2.2.2.2.2.1 hPreOrig
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, r', _, _, e', o', ot', m', va', ea', tp', amt, dec, bump, hArgs, hp',
    hc0', hc1', hc2', hc3', hc4', hc5', hc6', hAmtPos, hEscFn⟩ := unlockPrefix_post_escrow hLo hHi hPreOrig
  obtain ⟨_, hr0, -, -⟩ := parseIxOnly_slot0 hB hp'
  subst hr0
  unfold unlockPrefix checkRec checkUserSplAccount AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen8 : 8 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hkey_3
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
  have he1 : e' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0'
  subst he1
  have ho2 : o' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1'
  subst ho2
  have hot3 : ot' = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hc2'
  subst hot3
  have hm4 : m' = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hc3'
  subst hm4
  have hva5 : va' = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hc4'
  subst hva5
  have hea6 : ea' = slotOf c metas sg 6 := nextCursor_eq_slot hB h5lt hc5'
  subst hea6
  have htp7 : tp' = slotOf c metas sg 7 := nextCursor_eq_slot hB h6lt hc6'
  subst htp7
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_17
  have hnd4 := nonDup_of_mem_marker hB h4lt hreq_10
  have hnd5 := nonDup_of_mem_marker hB h5lt hreq_11
  have hnd6 := nonDup_of_mem_marker hB h6lt hreq_12
  have hnd7 := nonDup_of_mem_marker hB h7lt hreq_13
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.govProg hB h7lt hnd7
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hSpLoMid : 449 ≤ mid.stackSp.toNat := by
    have := hstack.1
    have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 520 ≤ STACK_MEM_HI.toNat := by decide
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
      hkey_3.trans hInfo5.2.2.2.1
    rw [hPreR, h0R, hR.realmVault] at hVeq
    exact hVeq.symm
  have hEscPost := by
    have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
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
    have hRes := hEscFn hSp1
    rw [hPreE, hInfo0.2.2.2.1, hInfo2.2.2.2.1] at hRes
    exact hRes
  refine ⟨hLen8, amt, dec, bump, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hnd7, hArgs, hAmtPos,
    hMidHand, unlockPrefix_callerProgId hPreOrig, hSpLoMid, hSpHiMid,
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid),
    hInfo1.2.2.2.2.1.symm.trans (hreq_6.trans hPid), hSz1,
    hInfo1.2.2.2.2.2.2.2.2.1.mp hreq_15,
    hInfo2.2.2.2.2.2.2.2.1.mp hreq_14,
    txAccSpecs_nonDup_key_ne c metas sg h5lt h3lt (by decide) hnd5 hnd3,
    hInfo7.2.2.2.1.symm.trans htokProg, hRlmV, fun x hx hNot => ?_, hEscPost⟩
  have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  exact hframe.mem x fun hBad => hBad.elim (by
    rw [hSp0]
    omega) fun hW => hNot (field_wspan_in_data hHi1 (by decide) hW)

end Percolator.Verify.AbstractGovUnlockCpiPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockCpiPre."
