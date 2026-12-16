import Percolator.Verify.AbstractIncClaimOp3Step

/-!
# Invariant Preservation for Op 3 (`ClaimEpoch`)

Proves `op3_claimEpoch_preserves_inv`: any successful compiled execution of `handleClaimEpoch`
(with authentic SPL Token `MintTo` CPI under `defaultCpiHandler`) preserves
`∃ cs', IncPoolLedgerInv cfg keys cs' (commitTx ...)`.
-/

namespace Percolator.Verify.AbstractIncClaimOp3Pres

open LeanSVM LeanSVM.Verify
open Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractIncClaimOp5Pres Percolator.Verify.AbstractIncClaimOp4Aux
open Percolator.Verify.AbstractIncClaimOp2Bridge
open Percolator.Verify.AbstractIncClaimCpiBack Percolator.Verify.AbstractIncClaimOp3Aux
open Percolator.Verify.AbstractIncClaimOp3Step Percolator.Verify.AbstractIncClaimOp2Step

theorem op3_claimEpoch_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hNotSpl : cfg.incProg ≠ splTokenProgId)
    (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleClaimEpoch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ cs', IncPoolLedgerInv cfg keys cs' (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  obtain ⟨⟨tokProg, mint, destTok, incAuth, payout, cfgKey, bump⟩, sMid, hPre, hCpi⟩ :=
    (bind_ok_iff ..).mp hOk
  obtain ⟨n, cfgA, ixS, pidPtr, poolA, chkA, ownerA, hp, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hnGe,
    hMk0, hMk1, hMk2, hMk3, hMk4, hMk5, hMk6, hMk7, hW1, hW2, hOwn1, hOwn2, hTokKey, hL0, hL1, hL2,
    hPMag, hPCfg, hPTgt, hKMag, hKCfg, hKEp, hKCl0, hOpen, hPayNat, hAddFit,
    hMidHand, hSpLo, hSpHi, hMidMem, hMidReads⟩ :=
    claimPrefix_write_frame (show 49 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hPre
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hp
  have hLen8 : 8 ≤ metas.length := AbstractGovOpTailA.metas_len_ge hB hn hnGe (by decide)
  have ⟨h0lt, h1lt, h2lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  have ⟨h3lt, h4lt, h5lt, h6lt, h7lt⟩ :
      3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length ∧ 7 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  have ha1 : poolA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt (ha0' ▸ hC1)
  have ha2 : chkA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt (ha1 ▸ hC2)
  have ha3 : ownerA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt (ha2 ▸ hC3)
  have ha4 : mint = incSlotOf c metas sg 4 := nextCursor_eq_slot hB h3lt (ha3 ▸ hC4)
  have ha5 : destTok = incSlotOf c metas sg 5 := nextCursor_eq_slot hB h4lt (ha4 ▸ hC5)
  have ha6 : incAuth = incSlotOf c metas sg 6 := nextCursor_eq_slot hB h5lt (ha5 ▸ hC6)
  have ha7 : tokProg = incSlotOf c metas sg 7 := nextCursor_eq_slot hB h6lt (ha6 ▸ hC7)
  subst ha0' ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hnd0 := nonDup_of_mem_marker hB h0lt hMk0
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hnd4 := nonDup_of_mem_marker hB h4lt hMk4
  have hnd5 := nonDup_of_mem_marker hB h5lt hMk5
  have hnd7 := nonDup_of_mem_marker hB h7lt hMk7
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h0lt hnd0 hL0
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h1lt hnd1 hL1
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 hL2
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hValid1 := slot_spanValid (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt hnd1 hSz1
  have hValid2 := slot_spanValid (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt hnd2 hSz2
  have hDisj12 := slot_spansDisjoint (pid := cfg.incProg) (szi := EpochPool.size) (szj := ReceiptCheckpoint.size)
    hB h1lt h2lt (by decide) hnd1 hnd2 hSz1 hSz2
  have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD1 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 1) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have hMidOut := dirty2_frame (pid := cfg.incProg) (t := sMid) hB h1lt hnd1 (Nat.le_of_eq hSz1.symm) h2lt hnd2
    (Nat.le_of_eq hSz2.symm) fun x hx hNP hNK => hMidMem (by omega) (by omega) x hx
      (fun hIn => hNP (hValid1.inSpan_sub (by decide) hIn)) fun hIn => hNK (hValid2.inSpan_sub (by decide) hIn)
  have hTokMid : readPubkey sMid (AccountView.keyPtr (incSlotOf c metas sg 7)) = splTokenProgId := by
    have hInfo7 := serializeTx_slot_info c metas sg ix cfg.incProg hB h7lt hnd7
    have hLo7 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 7).toNat := hInfo7.1
    have hHi7 : (incSlotOf c metas sg 7).toNat + 88 + (c.acctOrEmpty (metas[7]'h7lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
    have hK7 := keyPtr_toNat_of_lt (a := incSlotOf c metas sg 7) (by omega)
    have hD71 := (slot_key_disj_data (pid := cfg.incProg) (sz := EpochPool.size)
      hB h1lt h7lt (by decide) hnd1 hnd7 hSz1).2
    have hD72 := (slot_key_disj_data (pid := cfg.incProg) (sz := ReceiptCheckpoint.size)
      hB h2lt h7lt (by decide) hnd2 hnd7 hSz2).2
    exact (readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := s0) (by omega) fun x hx =>
      hMidMem (by omega) (by omega) x (Nat.le_trans (by omega) hx.1)
        (fun hIn => not_inSpan_of_spansDisjoint hD71 hx (hValid1.inSpan_sub (by decide) hIn))
        (fun hIn => not_inSpan_of_spansDisjoint hD72 hx (hValid2.inSpan_sub (by decide) hIn))).trans hTokKey
  have hStackLo : 368 ≤ sMid.stackSp.toNat := by
    have : 368 + 48 ≤ STACK_MEM_HI.toNat := by decide
    change STACK_MEM_HI.toNat - 48 ≤ sMid.stackSp.toNat at hSpLo
    omega
  obtain ⟨hCpiHdr, hCpiBody⟩ := tokenMintToSigned_preserves_inc (pid := cfg.incProg) hB hLen8 hnd4 hnd5 hnd7
    hMidHand hStackLo hSpHi hTokMid hCpi
  let c' := commitTx c metas sg sPost
  let poolKey := (metas[1]'h1lt).key
  let chkKey := (metas[2]'h2lt).key
  have hHdr := fun (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false) =>
    acct_hdr_of_mem_agree (pid := cfg.incProg) (sPost := sPost) hB hj hndj fun x hx =>
      (hCpiHdr j hj hndj x hx).trans (hMidOut j hj hndj (Or.inr hx))
  have hOwnPres : ∀ k, (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := fun k => (acct_hdr_all hB hHdr k).1
  have hOwnMid : ∀ j (hj : j < metas.length)
      (_hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false),
      readPubkey sMid (AccountView.ownerPtr (incSlotOf c metas sg j)) = (c.acctOrEmpty (metas[j]'hj).key).owner :=
    fun j hj hndj => by
      have hInfoJ := serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj
      have hHiJ : (incSlotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
      have hOJ := ownerPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact (readPubkey_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
        hMidOut j hj hndj (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans hInfoJ.2.2.2.2.1
  have hCleanInc : ∀ k, k ≠ poolKey → k ≠ chkKey → (c.acctOrEmpty k).owner = cfg.incProg →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hnp hnc hOwnK =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have hMidNotSpl : readPubkey sMid (AccountView.ownerPtr (incSlotOf c metas sg j)) ≠ splTokenProgId := by
        rw [hOwnMid j hj hndj, hkj, hOwnK]
        exact hNotSpl
      exact (hCpiBody j hj hndj hMidNotSpl x (hkj.symm ▸ hx)).trans
        (hMidOut j hj hndj (Or.inl ⟨⟨fun h => hnp (hkj.symm.trans h.symm), fun h => hnc (hkj.symm.trans h.symm)⟩,
          hkj.symm ▸ hx⟩))
  have hCfgClean := hCleanInc cfg.cfgKey
    (fun h => absurd (hSz1.symm.trans (h ▸ inv.cfgLive.size)) (by decide))
    (fun h => absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide)) inv.cfgLive.ownerProg
  have hCfgOk := cfgLive_of_same inv.cfgLive hCfgClean.1 hCfgClean.2.1 hCfgClean.2.2
  have hWr1 : metaIsWritable metas poolKey = true := hInfo1.2.2.2.2.2.2.2.2.1.mp (by exact hW1)
  have hWr2 : metaIsWritable metas chkKey = true := hInfo2.2.2.2.2.2.2.2.2.1.mp (by exact hW2)
  have hPoolOwn : (c.acctOrEmpty poolKey).owner = cfg.incProg := hInfo1.2.2.2.2.1.symm.trans (hOwn1.trans hPid)
  have hChkOwn : (c.acctOrEmpty chkKey).owner = cfg.incProg := hInfo2.2.2.2.2.1.symm.trans (hOwn2.trans hPid)
  have hPRecPre : poolRecord c poolKey = _ := poolRecord_eq_read_pre (pid := cfg.incProg) (ix := ix) hB h1lt hnd1 hSz1
  have hKRecPre : chkRecord c chkKey = _ := chkRecord_eq_read_pre (pid := cfg.incProg) (ix := ix) hB h2lt hnd2 hSz2
  have hMidPair := hMidReads hValid1 hValid2 hDisj12
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  rw [← hPRecPre] at hPMag hPCfg hPTgt hKEp hOpen hPayNat hAddFit hMidPair
  rw [← hKRecPre] at hPTgt hKMag hKCfg hKEp hKCl0 hPayNat hMidPair
  have hPRecPost : poolRecord c' poolKey =
      { poolRecord c poolKey with totalMinted := (poolRecord c poolKey).totalMinted + payout } :=
    (poolRecord_eq_read_slot (pid := cfg.incProg) hB h1lt hnd1 hWr1 ((hHdr 1 h1lt hnd1).2.trans hSz1)).trans
      ((EpochPool.read_eq_of_mem_agree hValid1 fun x ⟨h1, h2⟩ => (hCpiBody 1 h1lt hnd1
        (((hOwnMid 1 h1lt hnd1).trans hPoolOwn) ▸ hNotSpl) x (Or.inr ⟨by omega, by omega⟩)).symm).trans hMidPair.1)
  have hKRecPost : chkRecord c' chkKey = { chkRecord c chkKey with hasClaimed := 1 } :=
    (chkRecord_eq_read_slot (pid := cfg.incProg) hB h2lt hnd2 hWr2 ((hHdr 2 h2lt hnd2).2.trans hSz2)).trans
      ((ReceiptCheckpoint.read_eq_of_mem_agree hValid2 fun x ⟨h1, h2⟩ => (hCpiBody 2 h2lt hnd2
        (((hOwnMid 2 h2lt hnd2).trans hChkOwn) ▸ hNotSpl) x (Or.inr ⟨by omega, by omega⟩)).symm).trans hMidPair.2)
  have hPoolEx' : (c'.accts poolKey).isSome = true :=
    (commitTx_writable_at_slot c metas sg sPost hWr1 h1lt rfl hnd1).symm ▸ rfl
  have hChkEx' : (c'.accts chkKey).isSome = true :=
    (commitTx_writable_at_slot c metas sg sPost hWr2 h2lt rfl hnd2).symm ▸ rfl
  by_cases hPoolEq : poolKey = cfg.poolKey
  · rw [hPoolEq] at hPCfg hPTgt hKEp hOpen hPayNat hAddFit
    have hCfgEq : (metas[0]'h0lt).key = cfg.cfgKey :=
      hInfo0.2.2.2.1.symm.trans (hPCfg.symm.trans inv.poolLive.cfgMatch)
    have hCfgRec0 : cfgRecord c cfg.cfgKey =
        IncentiveConfig.read s0 (AccountView.dataPtr (incSlotOf c metas sg 0)) :=
      hCfgEq ▸ (TypedIncDrainFrame.incCfg_pre_read_from_slot hB h0lt hnd0 hSz0).symm
    have hChkLivePre : isLiveChkFor cfg c chkKey :=
      isLiveChkFor_of_rec (isSome_of_data_sz_pos (hSz2.symm ▸ by decide)) hChkOwn hSz2 hKMag
        (hKCfg.trans (hInfo0.2.2.2.1.trans hCfgEq)) (hPTgt.symm.trans inv.poolLive.targetMatch)
        (hKEp.trans inv.poolLive.epochMatch)
    exact ⟨(chkRecord c chkKey).epochScore.toNat :: cs,
      op3_samePool_step inv rfl
        (by rw [cfgClaimOpenSlot, hCfgRec0, ← inv.poolLive.epochMatch]
            exact hOpen)
        hCfgOk (hPoolEq ▸ hPoolEx') hChkEx' (hPoolEq ▸ (hHdr 1 h1lt hnd1).1.trans hPoolOwn)
        (hPoolEq ▸ (hHdr 1 h1lt hnd1).2.trans hSz1) ((hHdr 2 h2lt hnd2).1.trans hChkOwn)
        ((hHdr 2 h2lt hnd2).2.trans hSz2) (hPoolEq ▸ hPRecPost) hKRecPost hChkLivePre
        hKCl0 hPayNat hAddFit hOwnPres (fun k hnp hnc => hCleanInc k (hPoolEq ▸ hnp) hnc)⟩
  · have hNL : ∀ {ch : Chain}, (chkRecord ch chkKey).cfg = (chkRecord c chkKey).cfg →
        (chkRecord ch chkKey).target = (chkRecord c chkKey).target →
        (chkRecord ch chkKey).lastEpoch = (chkRecord c chkKey).lastEpoch → ¬ isLiveChkFor cfg ch chkKey :=
      fun e1 e2 e3 h => by
        obtain ⟨-, -, -, hC, hT, hE⟩ := live_chk_hdr h
        exact hPoolEq (inv.uniquePool poolKey (isLivePoolFor_of_rec (isSome_of_data_sz_pos (hSz1.symm ▸ by decide))
          hPoolOwn hSz1 hPMag (hPCfg.trans (hKCfg.symm.trans (e1.symm.trans hC))) (hPTgt.trans (e2.symm.trans hT))
          (hKEp.symm.trans (e3.symm.trans hE))))
    exact ⟨cs, op3_otherPool_step inv rfl hPoolEq hPoolOwn ⟨hSz1, (hHdr 1 h1lt hnd1).2.trans hSz1⟩
      ⟨hSz2, (hHdr 2 h2lt hnd2).2.trans hSz2⟩ hPMag hPRecPost
      ⟨hNL rfl rfl rfl, hNL (by rw [hKRecPost]) (by rw [hKRecPost]) (by rw [hKRecPost])⟩ hCfgOk hOwnPres hCleanInc⟩

end Percolator.Verify.AbstractIncClaimOp3Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp3Pres."
