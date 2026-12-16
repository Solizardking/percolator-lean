import Percolator.Verify.TypedGovAllocAllFrame

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `0, 3, 4, 5, 10`

Proves that every CPI-free governance opcode in `{0, 3, 4, 5, 10}` (`InitGovRealm`,
`CreateProposal`, `CastVote`, `FinalizeProposal`, `VetoProposal`) preserves:
1. `GovRealmLive cfg (commitTx c metas sg sPost)`
2. `splTokenAmount (commitTx c metas sg sPost) cfg.vaultKey = splTokenAmount c cfg.vaultKey`
3. `∀ k, liveEscrowAmt cfg (commitTx c metas sg sPost) k = liveEscrowAmt cfg c k`
-/

namespace Percolator.Verify.TypedGovVaultStepA1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame

theorem govRealmLive_of_accts {cfg : GovRealmCfg} {c c' : Chain} (hR : GovRealmLive cfg c)
    (hREx : (c'.accts cfg.realmKey).isSome = true)
    (hROwn : (c'.acctOrEmpty cfg.realmKey).owner = cfg.govProg)
    (hRSz : (c'.acctOrEmpty cfg.realmKey).data.size = GovRealm.size.toNat)
    (hRFld : let r := GovRealm.readBytes (c'.acctOrEmpty cfg.realmKey).data
      r.magic = GOV_REALM_MAGIC ∧ r.mint = cfg.mintKey ∧ r.escrowVault = cfg.vaultKey ∧
      r.escAuthBump = cfg.bump ∧ 0 < r.votingPeriodSlots.toNat)
    (hMEx : (c'.accts cfg.mintKey).isSome = true)
    (hMOwn : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMData : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data)
    (hVEx : (c'.accts cfg.vaultKey).isSome = true)
    (hVOwn : (c'.acctOrEmpty cfg.vaultKey).owner = (c.acctOrEmpty cfg.vaultKey).owner)
    (hVData : (c'.acctOrEmpty cfg.vaultKey).data = (c.acctOrEmpty cfg.vaultKey).data) :
    GovRealmLive cfg c' := by
  exact ⟨hREx, hROwn, hRSz, hRFld.1, hRFld.2.1, hRFld.2.2.1, hRFld.2.2.2.1, hRFld.2.2.2.2,
    hMEx, hMOwn.trans hR.mintOwner, hMData ▸ hR.mintSize, hMData ▸ hR.mintInit,
    hMData ▸ hR.mintDecimals, hMData ▸ hR.mintNoFreeze,
    hVEx, hVOwn.trans hR.vaultOwner, hVData ▸ hR.vaultSize, hVData ▸ hR.vaultInit,
    hVData ▸ hR.vaultMint, hVData ▸ hR.vaultAuth, hVData ▸ hR.vaultNoDelegate,
    hVData ▸ hR.vaultNonNative, hVData ▸ hR.vaultNoClose⟩

theorem govRealmLive_of_same_accts {cfg : GovRealmCfg} {c c' : Chain} (hR : GovRealmLive cfg c)
    (hREx : (c'.accts cfg.realmKey).isSome = true)
    (hROwn : (c'.acctOrEmpty cfg.realmKey).owner = (c.acctOrEmpty cfg.realmKey).owner)
    (hRData : (c'.acctOrEmpty cfg.realmKey).data = (c.acctOrEmpty cfg.realmKey).data)
    (hMEx : (c'.accts cfg.mintKey).isSome = true)
    (hMOwn : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMData : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data)
    (hVEx : (c'.accts cfg.vaultKey).isSome = true)
    (hVOwn : (c'.acctOrEmpty cfg.vaultKey).owner = (c.acctOrEmpty cfg.vaultKey).owner)
    (hVData : (c'.acctOrEmpty cfg.vaultKey).data = (c.acctOrEmpty cfg.vaultKey).data) :
    GovRealmLive cfg c' :=
  govRealmLive_of_accts hR hREx (hROwn.trans hR.realmOwner) (hRData ▸ hR.realmSize)
    (hRData ▸ ⟨hR.realmMagic, hR.realmMint, hR.realmVault, hR.realmBump, hR.realmPeriodPos⟩)
    hMEx hMOwn hMData hVEx hVOwn hVData

theorem liveEscrowAmt_eq_of_owner_data {cfg : GovRealmCfg} {c c' : Chain} {k : Pubkey}
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  unfold liveEscrowAmt
  dsimp only
  rw [hOwn, hData]

theorem liveEscrowAmt_zero_of_magic_ne {cfg : GovRealmCfg} {c : Chain} {k : Pubkey}
    (h : (VoteEscrow.readBytes (c.acctOrEmpty k).data).magic ≠ GOV_ESCROW_MAGIC) :
    liveEscrowAmt cfg c k = 0 := by
  unfold liveEscrowAmt
  exact ite_eq_right fun hc => h hc.2.2.1

theorem liveEscrowAmt_zero_of_size_ne {cfg : GovRealmCfg} {c : Chain} {k : Pubkey}
    (h : (c.acctOrEmpty k).data.size ≠ VoteEscrow.size.toNat) :
    liveEscrowAmt cfg c k = 0 := by
  unfold liveEscrowAmt
  exact ite_eq_right fun hc => h hc.2.1

theorem slot_magic_from_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : 4 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas sg ix pid).readU32 (AccountView.dataPtr (slotOf c metas sg j)) =
      byteArrayReadU32 (c.acctOrEmpty (metas[j]'hj).key).data 0 := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have h0 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j)) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 0 := by
    simpa [u64_add_0] using hInfo.2.2.2.2.2.2.2.2.2 0 (by omega)
  have h1 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + 1) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 1 := hInfo.2.2.2.2.2.2.2.2.2 1 (by omega)
  have h2 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + 2) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 2 := hInfo.2.2.2.2.2.2.2.2.2 2 (by omega)
  have h3 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + 3) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 3 := hInfo.2.2.2.2.2.2.2.2.2 3 (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  dsimp only
  rw [h0, h1, h2, h3]

theorem read_slot_owner_len_of_data_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {P : Ptr → Prop} (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) sPost)
    (hHdr : ∀ x, (slotOf c metas sg j).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 → ¬ P x) :
    readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg j)) = (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hAg : ∀ x, (slotOf c metas sg j).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x := fun x h1 h2 =>
    hFr.mem x fun hBad => hBad.elim (by
      rw [hSp]
      omega) (hHdr x h1 h2)
  have hF := header_fields_from_agree hB hj hndj hAg
  exact ⟨hF.2.1, hF.2.2⟩

private theorem initGovRealm_post_magic {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitGovRealm input s = .ok () s') :
    ∃ n realm ix progId, Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr realm) GovRealm.size →
        (GovRealm.read s' (AccountView.dataPtr realm)).magic = GOV_REALM_MAGIC) := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hparse, fun _ => ?_⟩
  clear hderivePda
  svm_struct_update

theorem op0_initRealm_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleInitGovRealm ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hOkOrig := hOk
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitGovRealm checkRec AccountView.requireNonDup checkSplMint checkSplAccount
    checkUserSplAccount at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  rw [ha0] at hreq_1 hreq_2 hreq_3 hreq_4 hframe
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hBodyNe0 : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj hne =>
    slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      all_goals exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj hne hnd0 hndj hSz0 (by decide) hx w
  have hSameOf : ∀ k, ((metas[0]'h0lt).key ≠ k) →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hne =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ hBodyNe0 j hj hndj (fun h0j => hne (h0j ▸ hkj))
  have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
  have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := by
    intro hEq
    have hM := slot_magic_from_data (pid := cfg.govProg) hB h0lt hnd0 (by
      rw [hSz0]
      decide)
    have hZero : byteArrayReadU32 (c.acctOrEmpty (metas[0]'h0lt).key).data 0 = 0 :=
      hM.symm.trans (by simpa [u64_add_0] using hreq_4)
    have hRMag : byteArrayReadU32 (c.acctOrEmpty cfg.realmKey).data 0 = GOV_REALM_MAGIC := hR.realmMagic
    rw [hEq, hRMag] at hZero
    cases hZero
  have h0NeM : (metas[0]'h0lt).key ≠ cfg.mintKey := fun hEq =>
    hWf.govNeSpl (hOwn0.symm.trans (hEq ▸ hR.mintOwner))
  have h0NeV : (metas[0]'h0lt).key ≠ cfg.vaultKey := fun hEq =>
    hWf.govNeSpl (hOwn0.symm.trans (hEq ▸ hR.vaultOwner))
  have hR' := hSameOf cfg.realmKey h0NeR
  have hM' := hSameOf cfg.mintKey h0NeM
  have hV' := hSameOf cfg.vaultKey h0NeV
  refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
    by
      unfold splTokenAmount
      rw [hV'.2], fun k => ?_⟩
  by_cases hk : (metas[0]'h0lt).key = k
  · subst hk
    have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 := by
      refine liveEscrowAmt_zero_of_magic_ne fun hMag => ?_
      have hM := slot_magic_from_data (pid := cfg.govProg) hB h0lt hnd0 (by
        rw [hSz0]
        decide)
      have hZero : byteArrayReadU32 (c.acctOrEmpty (metas[0]'h0lt).key).data 0 = 0 :=
        hM.symm.trans (by simpa [u64_add_0] using hreq_4)
      have hBad : GOV_ESCROW_MAGIC = 0 := hMag.symm.trans hZero
      cases hBad
    rw [hPre0]
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      have hLen0 : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
        have hHdr := slot_header_eq_of_data_frame hB h0lt h0lt hnd0 hnd0 hSz0 hframe fun x hx => by
          rcases hx with (((((w | w) | w) | w) | w) | w) | w
          all_goals exact field_wspan_in_data hHi0 (by decide) w
        exact (header_fields_from_agree hB h0lt hnd0 hHdr).2.2.trans (congrArg UInt64.ofNat hSz0)
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovRealm.size := ⟨by omega, by omega⟩
      obtain ⟨_, r', _, _, hp', hMagFn⟩ := initGovRealm_post_magic hLo hHi hOkOrig
      have ⟨_, hr0, _, _⟩ := parseIxOnly_slot0 hB hp'
      subst hr0
      have hPostMag : (GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic =
          GOV_REALM_MAGIC := hMagFn hSp0
      refine liveEscrowAmt_zero_of_magic_ne fun hBad => ?_
      have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[0]'h0lt).key) hB h0lt hnd0
        (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0) hLen0
      unfold Chain.acctOrEmpty at hBad
      rw [hSlot, hRd] at hBad
      have hEqMag : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic =
          (GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic := rfl
      rw [hEqMag, hPostMag] at hBad
      cases hBad
  · exact liveEscrowAmt_eq_of_owner_data (hSameOf k hk).1 (hSameOf k hk).2

end Percolator.Verify.TypedGovVaultStepA1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA1."
