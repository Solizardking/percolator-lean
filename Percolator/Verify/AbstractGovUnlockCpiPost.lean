import Percolator.Verify.AbstractGovUnlockCpiPre
import Percolator.Verify.TypedGovSplNonAmt

/-! # `UnlockVoteCoins` (Op 2) Post-CPI Committed Account Bundle -/

namespace Percolator.Verify.AbstractGovUnlockCpiPost

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.AbstractGovVaultStepC Percolator.Verify.AbstractGovUnlockCpiPre
open Percolator.Verify.TypedGovSplNonAmt

private theorem commit_slot_owner_size {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {sPost : SvmState} {j : Nat} (hj : j < metas.length) {own : Pubkey} {sz : UInt64}
    (hCommit : (commitTx c metas sg sPost).accts (metas[j]'hj).key =
      some (readChainAcctFromSlot sPost (metas[j]'hj).key (slotOf c metas sg j)
        (c.acctOrEmpty (metas[j]'hj).key).executable))
    (hOwn : accOwner sPost (slotOf c metas sg j) = own)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = sz) :
    ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).owner = own ∧
    ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat :=
  ⟨by
    simp only [Chain.acctOrEmpty, hCommit, readChainAcctFromSlot_owner]
    exact hOwn,
   by simp only [Chain.acctOrEmpty, hCommit, readChainAcctFromSlot_size, hLen]⟩

theorem unlock_cpi_bundle {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∃ (hLen8 : 8 ≤ metas.length) (amt : UInt64),
      0 < amt.toNat ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'(by omega)).key).owner = splTokenProgId ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 ∧
      (metas[2]'(by omega)).key ∈ sg ∧
      (metas[5]'(by omega)).key ≠ (metas[3]'(by omega)).key ∧
      ((metas[0]'(by omega)).key = cfg.realmKey → (metas[5]'(by omega)).key = cfg.vaultKey) ∧
      (byteArrayReadPubkey (c.acctOrEmpty (metas[5]'(by omega)).key).data 32 = (metas[6]'(by omega)).key ∨
        byteArrayReadU32 (c.acctOrEmpty (metas[5]'(by omega)).key).data 72 = 1) ∧
      ((metas[6]'(by omega)).key ∉ sg →
        ∃ bump : UInt8,
          pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (metas[0]'(by omega)).key bump) (pubkeyToBytes cfg.govProg) =
            pubkeyToBytes (metas[6]'(by omega)).key) ∧
      amt.toNat ≤ (splTokenAmount c (metas[5]'(by omega)).key).toNat ∧
      (splTokenAmount c (metas[3]'(by omega)).key).toNat + amt.toNat < 2 ^ 64 ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[5]'(by omega)).key =
        splTokenAmount c (metas[5]'(by omega)).key - amt ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[3]'(by omega)).key =
        splTokenAmount c (metas[3]'(by omega)).key + amt ∧
      (byteArrayReadU32 (c.acctOrEmpty (metas[5]'(by omega)).key).data 72 = 0 →
        ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
          byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).data i =
          byteArrayRead (c.acctOrEmpty (metas[5]'(by omega)).key).data i) ∧
      (∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
        byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'(by omega)).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[3]'(by omega)).key).data i) ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      (let pre := VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data
       let post := VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data
       pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = (metas[0]'(by omega)).key ∧
       pre.owner = (metas[2]'(by omega)).key ∧ amt.toNat ≤ pre.amount.toNat ∧
       post = { pre with amount := pre.amount - amt }) ∧
      (∀ k, (metas[1]'(by omega)).key ≠ k → (metas[3]'(by omega)).key ≠ k →
        (metas[5]'(by omega)).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hMidPriv := (unlockPrefix_meta hPre).2
  obtain ⟨hLen8, amt, dec, bump, hnd0, hnd1, _, hnd3, hnd4, hnd5, hnd6, hnd7, hArgs, hAmtPos,
    hMidHand, hMidPid, hSpLoMid, hSpHiMid, hOwn0, hOwn1, hSz1, hW1, hSig2, h5Ne3, hKey7, hRlmV,
    hMidOut, hEscMid⟩ := unlockPrefix_facts hR hB hPre
  subst hArgs
  have ⟨h0lt, h1lt, h3lt, h4lt, h5lt, h6lt, h7lt⟩ :
      0 < metas.length ∧ 1 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧
      5 < metas.length ∧ 6 < metas.length ∧ 7 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.govProg hB h3lt hnd3
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.govProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
  have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.govProg hB h7lt hnd7
  have hMidSlot : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → ∀ x, inSlotFull (slotOf c metas sg k) (c.acctOrEmpty (metas[k]'hk).key).data.size x →
        mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun k hk hndk h1k x hx =>
    hMidOut x (slot_outside_data1 (pid := cfg.govProg) hB hk h1lt hndk hnd1 hSz1 h1k hx).1
      (slot_outside_data1 (pid := cfg.govProg) hB hk h1lt hndk hnd1 hSz1 h1k hx).2
  have hHdrOf : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
        accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
        mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size := fun k hk hndk h1k =>
    header_fields_from_agree hB hk hndk fun x hx1 hx2 => hMidSlot k hk hndk h1k x ⟨hx1, by omega⟩
  have h88 : VoteEscrow.size.toNat = 88 := rfl
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + 88 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz1 ▸ hInfo1.2.1
  have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have hHdr1 : accKey mid (slotOf c metas sg 1) = (metas[1]'h1lt).key ∧
      accOwner mid (slotOf c metas sg 1) = (c.acctOrEmpty (metas[1]'h1lt).key).owner ∧
      mid.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 := by
    have hH := header_fields_from_agree hB h1lt hnd1 (mid := mid) fun x hx1 hx2 =>
      hMidOut x (by omega) fun hIn => by
        unfold inSpan at hIn
        rw [hPD1] at hIn
        omega
    exact ⟨hH.1, hH.2.1, hH.2.2.trans (congrArg UInt64.ofNat hSz1)⟩
  have hDisj53 : spansDisjoint (slotOf c metas sg 5) 253 (slotOf c metas sg 3) 253 := by
    have hD := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h5lt h3lt (by decide) hnd5 hnd3
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    unfold slotOf at *
    exact hD.imp (fun h => by omega) (fun h => by omega)
  have hTokHi : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → (slotOf c metas sg k).toNat + 88 +
        (mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    intro k hk hndk h1k
    rw [(hHdrOf k hk hndk h1k).2.2]
    have hSm := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
    have hR' : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hInfoK := (serializeTx_slot_info c metas sg ix cfg.govProg hB hk hndk).2.1
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold slotOf at *
    omega
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h7Hi := hInfo7.2.1
  have h4Hi := hInfo4.2.1
  have h6Hi' : (slotOf c metas sg 6).toNat + 88 + (c.acctOrEmpty (metas[6]'h6lt).key).data.size + 10240 < 2 ^ 64 :=
    hInfo6.2.1
  have h0Lo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
  have h0Hi : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size + 10240 < 2 ^ 64 :=
    hInfo0.2.1
  have hKey0NW : (AccountView.keyPtr (slotOf c metas sg 0)).toNat = (slotOf c metas sg 0).toNat + 8 := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
  have h5Ne3Mid : accKey mid (slotOf c metas sg 5) ≠ accKey mid (slotOf c metas sg 3) := by
    rw [(hHdrOf 5 h5lt hnd5 (by decide)).1, (hHdrOf 3 h3lt hnd3 (by decide)).1]
    exact h5Ne3
  have hCpiOk := tokenTransferCheckedSigned_general_ok_spec
    (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg) hMidHand hSpLoMid hSpHiMid
    hInfo7.1 (by omega) ((hHdrOf 7 h7lt hnd7 (by decide)).1.trans hKey7)
    hInfo5.1 (hTokHi 5 h5lt hnd5 (by decide)) hInfo3.1 (hTokHi 3 h3lt hnd3 (by decide))
    hInfo4.1 (by omega) hInfo6.1 (by
      have := hInfo6.2.1
      omega)
    (by omega) (by omega) h5Ne3Mid hDisj53 hCpi
  rcases hCpiOk with ⟨_, _, _, _, hLe5, hNoOv3, hBal5, hBal3, hOwn5P, hOwn3P, hLen5P, hLen3P, _, _,
    hAuth5, _, _, _, _, _, _, _, _, _, hW5Mid, hW3Mid, hPdaCpi, hFrGen, hFrTight,
    hOwn5Pre, hOwn3Pre, hLen5Pre, hLen3Pre, _, _⟩
  have hSz3 := size_165_of_read hB h3lt ((hHdrOf 3 h3lt hnd3 (by decide)).2.2.symm.trans hLen3Pre)
  have hSz5 := size_165_of_read hB h5lt ((hHdrOf 5 h5lt hnd5 (by decide)).2.2.symm.trans hLen5Pre)
  have hWOf : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → accCallerWritable mid (slotOf c metas sg k) = true →
      metaIsWritable metas (metas[k]'hk).key = true := fun k hk hndk h1k hWm => by
    have hInfoK := serializeTx_slot_info c metas sg ix cfg.govProg hB hk hndk
    have hHiK : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
    have hWOff : (slotOf c metas sg k + ABI.accIsWritableOffset).toNat = (slotOf c metas sg k).toNat + 2 := by
      have : ABI.accIsWritableOffset.toNat = 2 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    exact callerWritable_of_priv_mem (pid := cfg.govProg) hB hk hndk hMidPriv
      (hMidSlot k hk hndk h1k _ ⟨by omega, by omega⟩) hWm
  have hW3 := hWOf 3 h3lt hnd3 (by decide) hW3Mid
  have hW5 := hWOf 5 h5lt hnd5 (by decide) hW5Mid
  have hRd3 := spl_slot_read_bytes_eq (pid := cfg.govProg) hB h3lt hnd3 hSz3 (hSz3 ▸ hMidSlot 3 h3lt hnd3 (by decide))
  have hRd5 := spl_slot_read_bytes_eq (pid := cfg.govProg) hB h5lt hnd5 hSz5 (hSz5 ▸ hMidSlot 5 h5lt hnd5 (by decide))
  have hSlot1Post : ∀ x, SlotBody (slotOf c metas sg 1) 88 x → sPost.mem x = mid.mem x := fun x hx =>
    hFrGen x (by
      unfold SlotBody at hx
      omega) (spl_footprint_disj_slotBody (pid := cfg.govProg) hB h5lt h3lt h1lt (by decide) (by decide)
      hnd5 hnd3 hnd1 hSz5 hSz3 (hSz1.symm ▸ hx))
  have hCommit1 := commitTx_writable_at_slot c metas sg sPost hW1 h1lt rfl hnd1
  have hCommit3 := commitTx_writable_at_slot c metas sg sPost hW3 h3lt rfl hnd3
  have hCommit5 := commitTx_writable_at_slot c metas sg sPost hW5 h5lt rfl hnd5
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLm1 : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hNoLm : ∀ x, (x.toNat < (slotOf c metas sg 1).toNat + 72 ∨ (slotOf c metas sg 1).toNat + 80 ≤ x.toNat) →
      ¬ inSpan (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 x := fun x hx hIn => by
    unfold inSpan at hIn
    rw [hLm1] at hIn
    omega
  have h1OwnPost : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 1)) = cfg.govProg := by
    have hOOff : (AccountView.ownerPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 40 := by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
    exact (slot_pubkey_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
      hSlot1Post x ⟨by omega, by omega, hNoLm x (by omega)⟩).trans (hHdr1.2.1.trans hOwn1)
  have h1LenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 := by
    have hLOff : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    exact (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
      hSlot1Post x ⟨by omega, by omega, hNoLm x (by omega)⟩).trans hHdr1.2.2
  have h1EscEq : VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data =
      VoteEscrow.read mid (AccountView.dataPtr (slotOf c metas sg 1)) := by
    have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[1]'h1lt).key) hB h1lt hnd1
      (c.acctOrEmpty (metas[1]'h1lt).key).executable h1LenPost
    unfold Chain.acctOrEmpty
    rw [hCommit1, hRd]
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hSp1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size := ⟨by omega, by omega⟩
    let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
    exact eCodec.read_local hSp1 fun x hx => (hSlot1Post x (by
      have hCsz : eCodec.size.toNat = 88 := rfl
      unfold inSpan at hx
      rw [hPD1, hCsz] at hx
      exact ⟨by omega, by omega, hNoLm x (by omega)⟩)).symm
  have h5NonAmt : byteArrayReadU32 (c.acctOrEmpty (metas[5]'h5lt).key).data 72 = 0 →
      ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
        byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'h5lt).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[5]'h5lt).key).data i := fun hDel0 =>
    spl_slot_nonAmt_bytes_of_mem_agree (pid := cfg.govProg) hB h5lt hnd5 hW5 hSz5 hLen5P fun i hi hNot => by
      have hG := (nonAmt_outside_spl (pid := cfg.govProg) hB h5lt h3lt (by decide) hnd5 hnd3 hSz5 hSz3 hi hNot).1
      exact (hFrTight (hRd5.2.2.trans hDel0) _ hG.1 hG.2.2).trans (hMidSlot 5 h5lt hnd5 (by decide) _ hG.2.1)
  have h3NonAmt := spl_slot_nonAmt_bytes_of_mem_agree (pid := cfg.govProg) hB h3lt hnd3 hW3 hSz3 hLen3P
    fun i hi hNot => by
      have hG := (nonAmt_outside_spl (pid := cfg.govProg) hB h5lt h3lt (by decide) hnd5 hnd3 hSz5 hSz3 hi hNot).2
      exact (hFrGen _ hG.1 hG.2.2).trans (hMidSlot 3 h3lt hnd3 (by decide) _ hG.2.1)
  have hPdaOut : (metas[6]'h6lt).key ∉ sg →
      pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (metas[0]'h0lt).key bump) (pubkeyToBytes cfg.govProg) =
        pubkeyToBytes (metas[6]'h6lt).key := fun hNotSg => by
    have hNoSigK : ∀ k (hk : k < metas.length)
        (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
        1 ≠ k → (metas[k]'hk).key ∉ sg → accCallerSigner mid (slotOf c metas sg k) = false := by
      intro k hk hndk h1k hNotSgK
      have hInfoK := serializeTx_slot_info c metas sg ix cfg.govProg hB hk hndk
      have hHiK : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
      have hSOffK : (slotOf c metas sg k + ABI.accIsSignerOffset).toNat = (slotOf c metas sg k).toNat + 1 := by
        have : ABI.accIsSignerOffset.toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact callerNotSigner_of_priv_mem (pid := cfg.govProg) hB hk hndk hMidPriv
        (hMidSlot k hk hndk h1k _ ⟨by omega, by omega⟩) hNotSgK
    have hKey6 := (hHdrOf 6 h6lt hnd6 (by decide)).1
    have hNoSigAll : ∀ a ∈ [slotOf c metas sg 5, slotOf c metas sg 4, slotOf c metas sg 3,
        slotOf c metas sg 6], accKey mid a = accKey mid (slotOf c metas sg 6) →
        accCallerSigner mid a = false := by
      intro a ha hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hNoSigK 5 h5lt hnd5 (by decide)
          (((hHdrOf 5 h5lt hnd5 (by decide)).1.symm.trans (hEq.trans hKey6)) ▸ hNotSg)
      · exact hNoSigK 4 h4lt hnd4 (by decide)
          (((hHdrOf 4 h4lt hnd4 (by decide)).1.symm.trans (hEq.trans hKey6)) ▸ hNotSg)
      · exact hNoSigK 3 h3lt hnd3 (by decide)
          (((hHdrOf 3 h3lt hnd3 (by decide)).1.symm.trans (hEq.trans hKey6)) ▸ hNotSg)
      · exact hNoSigK 6 h6lt hnd6 (by decide) hNotSg
    have hD := (hPdaCpi hNoSigAll).1
    rw [hMidPid, (hHdrOf 6 h6lt hnd6 (by decide)).1,
      show readPubkey mid (AccountView.keyPtr (slotOf c metas sg 0)) = (metas[0]'h0lt).key from
        (hHdrOf 0 h0lt hnd0 (by decide)).1] at hD
    exact hD
  have hCS3 := commit_slot_owner_size h3lt hCommit3 hOwn3P hLen3P
  have hCS5 := commit_slot_owner_size h5lt hCommit5 hOwn5P hLen5P
  have hCS1 := commit_slot_owner_size h1lt hCommit1 h1OwnPost h1LenPost
  refine ⟨hLen8, amt, hAmtPos, hOwn0, hOwn1, hSz1,
    (hHdrOf 3 h3lt hnd3 (by decide)).2.1.symm.trans hOwn3Pre, hSz3, hCS3.1, hCS3.2,
    (hHdrOf 5 h5lt hnd5 (by decide)).2.1.symm.trans hOwn5Pre, hSz5, hCS5.1, hCS5.2,
    hSig2, h5Ne3, hRlmV,
    hAuth5.imp (fun h => hRd5.2.1.symm.trans (h.trans (hHdrOf 6 h6lt hnd6 (by decide)).1))
      (fun h => hRd5.2.2.symm.trans h),
    fun hNs => ⟨bump, hPdaOut hNs⟩, hRd5.1 ▸ hLe5, hRd3.1 ▸ hNoOv3,
    spl_slot_amount_from_read (pid := cfg.govProg) hB h5lt hnd5 hW5 hLen5P (hBal5.trans (hRd5.1 ▸ rfl)),
    spl_slot_amount_from_read (pid := cfg.govProg) hB h3lt hnd3 hW3 hLen3P (hBal3.trans (hRd3.1 ▸ rfl)),
    h5NonAmt, h3NonAmt, hCS1.1, hCS1.2,
    h1EscEq.symm ▸ hEscMid, fun k h1k h3k h5k =>
      commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx => by
        have hLoJ := (serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj).1
        have hXLo : ACC_MEM_LO.toNat ≤ x.toNat := by
          unfold SlotBody at hx
          dsimp only [slotOf] at hLoJ hx
          omega
        have hx' : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := hkj.symm ▸ hx
        exact (hFrGen x hXLo (spl_footprint_disj_slotBody (pid := cfg.govProg) hB h5lt h3lt hj
          (fun e => h5k (e ▸ hkj)) (fun e => h3k (e ▸ hkj)) hnd5 hnd3 hndj hSz5 hSz3 hx')).trans
          (hMidSlot j hj hndj (fun e => h1k (e ▸ hkj)) x (slotBody_sub_inSlotFull hx'))⟩

end Percolator.Verify.AbstractGovUnlockCpiPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockCpiPost."
