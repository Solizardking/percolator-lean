import Percolator.Verify.TypedGovVaultStepB1
import Percolator.Verify.TypedGovSplNonAmt
import Percolator.Verify.TypedGovLockPriv

/-! # `LockVoteCoins` (Op 1) Post-CPI Committed Account Bundle -/

namespace Percolator.Verify.TypedGovVaultStepB2

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.TypedGovVaultStepB1 Percolator.Verify.TypedGovSplNonAmt
open Percolator.Verify.TypedGovLockPriv

theorem lock_cpi_bundle {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∃ (hLen7 : 7 ≤ metas.length) (amt : UInt64),
      0 < amt.toNat ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 ∧
      (metas[2]'(by omega)).key ∈ sg ∧
      (byteArrayReadPubkey (c.acctOrEmpty (metas[3]'(by omega)).key).data 32 = (metas[2]'(by omega)).key ∨
        byteArrayReadU32 (c.acctOrEmpty (metas[3]'(by omega)).key).data 72 = 1) ∧
      ((metas[0]'(by omega)).key = cfg.realmKey → (metas[5]'(by omega)).key = cfg.vaultKey) ∧
      (splTokenAmount c (metas[5]'(by omega)).key).toNat + amt.toNat < 2 ^ 64 ∧
      splTokenAmount (commitTx c metas sg sPost) (metas[5]'(by omega)).key =
        splTokenAmount c (metas[5]'(by omega)).key + amt ∧
      (∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
        byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[5]'(by omega)).key).data i) ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 ∧
      ((commitTx c metas sg sPost).accts (metas[1]'(by omega)).key).isSome = true ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.govProg ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data.size = 88 ∧
      (let pre := VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data
       let post := VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'(by omega)).key).data
       (pre.magic = 0 ∧ post.magic = GOV_ESCROW_MAGIC ∧ post.realm = (metas[0]'(by omega)).key ∧
         post.owner = (metas[2]'(by omega)).key ∧ post.unlockSlot = 0 ∧ post.amount = amt) ∨
       (pre.magic = GOV_ESCROW_MAGIC ∧ pre.realm = (metas[0]'(by omega)).key ∧
         pre.owner = (metas[2]'(by omega)).key ∧ pre.amount.toNat + amt.toNat < 2 ^ 64 ∧
         post.magic = GOV_ESCROW_MAGIC ∧ post.realm = pre.realm ∧ post.owner = pre.owner ∧
         post.unlockSlot = pre.unlockSlot ∧ post.amount = pre.amount + amt)) ∧
      (∀ k, (metas[1]'(by omega)).key ≠ k → (metas[3]'(by omega)).key ≠ k →
        (metas[5]'(by omega)).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hOk
  have hMidPriv := lockPrefix_callerPriv hPre
  obtain ⟨hLen7, amt, dec, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hArgs, hAmtPos,
    hMidHand, hSpLoMid, hSpHiMid, hOwn0, hOwn1, hSz1, hW1, hSz4, hSig2, hKey6, hRlmV,
    hMidOut, hEscMid⟩ := lockPrefix_facts hR hB hPre
  subst hArgs
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.govProg hB h3lt hnd3
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.govProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
  have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
  have hMidSlot : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → ∀ x, inSlotFull (slotOf c metas sg k) (c.acctOrEmpty (metas[k]'hk).key).data.size x →
        mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun k hk hndk h1k x hx => by
    have hO := slot_outside_data1 (pid := cfg.govProg) hB hk h1lt hndk hnd1 hSz1 h1k hx
    exact hMidOut x hO.1 hO.2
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
  have hDisj35 : spansDisjoint (slotOf c metas sg 3) 253 (slotOf c metas sg 5) 253 := by
    have hD := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h3lt h5lt (by decide) hnd3 hnd5
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    rcases hD with h | h
    · left
      unfold slotOf at *
      omega
    · right
      unfold slotOf at *
      omega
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
  have h6Hi : (slotOf c metas sg 6).toNat + 88 + (c.acctOrEmpty (metas[6]'h6lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo6.2.1
  have h4Hi : (slotOf c metas sg 4).toNat + 88 + (c.acctOrEmpty (metas[4]'h4lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
  have h2Hi : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h3Ne5Mid : accKey mid (slotOf c metas sg 3) ≠ accKey mid (slotOf c metas sg 5) := by
    rw [(hHdrOf 3 h3lt hnd3 (by decide)).1, (hHdrOf 5 h5lt hnd5 (by decide)).1]
    exact txAccSpecs_nonDup_key_ne c metas sg h3lt h5lt (by decide) hnd3 hnd5
  have hCpiOk := tokenTransferChecked_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg) hMidHand hSpLoMid hSpHiMid
    hInfo6.1 (by omega) ((hHdrOf 6 h6lt hnd6 (by decide)).1.trans hKey6)
    hInfo3.1 (hTokHi 3 h3lt hnd3 (by decide)) hInfo5.1 (hTokHi 5 h5lt hnd5 (by decide))
    hInfo4.1 (by omega) hInfo2.1 (by omega) h3Ne5Mid hDisj35 hCpi
  rcases hCpiOk with ⟨_, _, _, _, _, hNoOv5, _, hBal5, _, hOwn5P, hLen3P, hLen5P, _, _, hAuth3, _, _, _, _,
    _, _, _, _, _, hW3Mid, hW5Mid, _, hFrCpi, _, hOwn3Pre, hOwn5Pre, hLen3Pre, hLen5Pre, _, _⟩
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
    hFrCpi x (by
      unfold SlotBody at hx
      omega) (spl_footprint_disj_slotBody (pid := cfg.govProg) hB h3lt h5lt h1lt (by decide) (by decide)
      hnd3 hnd5 hnd1 hSz3 hSz5 (hSz1.symm ▸ hx))
  have hCommit1 := commitTx_writable_at_slot c metas sg sPost hW1 h1lt rfl hnd1
  have hCommit3 := commitTx_writable_at_slot c metas sg sPost hW3 h3lt rfl hnd3
  have hCommit5 := commitTx_writable_at_slot c metas sg sPost hW5 h5lt rfl hnd5
  have h5NonAmt := spl_slot_nonAmt_bytes_of_mem_agree (pid := cfg.govProg) hB h5lt hnd5 hW5 hSz5 hLen5P
    fun i hi hNot => by
      have hG := (nonAmt_outside_spl (pid := cfg.govProg) hB h3lt h5lt (by decide) hnd3 hnd5 hSz3 hSz5 hi hNot).2
      exact (hFrCpi _ hG.1 hG.2.2).trans (hMidSlot 5 h5lt hnd5 (by decide) _ hG.2.1)
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLm1 : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have h1OwnPost : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 1)) = cfg.govProg := by
    have hOOff : (AccountView.ownerPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 40 := by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
    refine (slot_pubkey_eq_of_mem_agree (by omega) fun x hx1 hx2 => hSlot1Post x ⟨by omega, by omega, fun hIn => by
      unfold inSpan at hIn
      rw [hLm1] at hIn
      omega⟩).trans (hHdr1.2.1.trans hOwn1)
  have h1LenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 88 := by
    have hLOff : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    exact (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hSlot1Post x ⟨by omega, by omega, fun hIn => by
      unfold inSpan at hIn
      rw [hLm1] at hIn
      omega⟩).trans hHdr1.2.2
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
      exact ⟨by omega, by omega, fun hIn => by
        unfold inSpan at hIn
        rw [hLm1] at hIn
        omega⟩)).symm
  refine ⟨hLen7, amt, hAmtPos, hOwn0, hOwn1, hSz1,
    (hHdrOf 3 h3lt hnd3 (by decide)).2.1.symm.trans hOwn3Pre, hSz3,
    by
      simp only [Chain.acctOrEmpty, hCommit3, readChainAcctFromSlot_size, hLen3P]
      rfl,
    (hHdrOf 5 h5lt hnd5 (by decide)).2.1.symm.trans hOwn5Pre, hSz5, hSig2,
    hAuth3.imp (fun h => hRd3.2.1.symm.trans (h.trans (hHdrOf 2 h2lt hnd2 (by decide)).1))
      (fun h => hRd3.2.2.symm.trans h),
    hRlmV, hRd5.1 ▸ hNoOv5,
    spl_slot_amount_from_read (pid := cfg.govProg) hB h5lt hnd5 hW5 hLen5P (hBal5.trans (hRd5.1 ▸ rfl)),
    h5NonAmt,
    by
      simp only [Chain.acctOrEmpty, hCommit5, readChainAcctFromSlot_owner]
      exact hOwn5P,
    by
      simp only [Chain.acctOrEmpty, hCommit5, readChainAcctFromSlot_size, hLen5P]
      rfl,
    by simp [hCommit1],
    by
      simp only [Chain.acctOrEmpty, hCommit1, readChainAcctFromSlot_owner]
      exact h1OwnPost,
    by
      simp only [Chain.acctOrEmpty, hCommit1, readChainAcctFromSlot_size, h1LenPost]
      rfl,
    h1EscEq.symm ▸ hEscMid, fun k h1k h3k h5k =>
      commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx => by
        have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat :=
          (serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj).1
        have hXLo : ACC_MEM_LO.toNat ≤ x.toNat := by
          unfold SlotBody at hx
          omega
        have hx' : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := hkj.symm ▸ hx
        exact (hFrCpi x hXLo (spl_footprint_disj_slotBody (pid := cfg.govProg) hB h3lt h5lt hj
          (fun e => h3k (e ▸ hkj)) (fun e => h5k (e ▸ hkj)) hnd3 hnd5 hndj hSz3 hSz5 hx')).trans
          (hMidSlot j hj hndj (fun e => h1k (e ▸ hkj)) x (slotBody_sub_inSlotFull hx'))⟩

end Percolator.Verify.TypedGovVaultStepB2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepB2."
