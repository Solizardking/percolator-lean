import Percolator.Verify.AbstractIncClaimOp2Step

/-!
# Invariant Preservation for Op 2 (`SubmitReceipt`)

Proves `op2_submitReceipt_preserves_inv` for compiled `handleSubmitReceipt`.
-/

namespace Percolator.Verify.AbstractIncClaimOp2Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractIncClaimMath
open Percolator.Verify.AbstractIncClaimLayout Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractIncClaimOp5Pres
open Percolator.Verify.AbstractIncClaimOp4Aux Percolator.Verify.AbstractIncClaimCfgFrame
open Percolator.Verify.AbstractIncClaimOp2Bridge Percolator.Verify.AbstractIncClaimOp2Aux
open Percolator.Verify.AbstractIncClaimOp2Step

theorem op2_submitReceipt_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleSubmitReceipt ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ keys' cs', IncPoolLedgerInv cfg keys' cs' (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  obtain ⟨n, cfgA, ixS, pidPtr, tgtA, poolA, chkA, _, hp, hC1, hC2, hC3, -, hnGe,
    hMk0, hMk1, hMk2, hMk3, hW2, hW3, hOwn2, hOwn3, hL0, -, hL2, hL3, hPMag, hPCfg, hPTgt,
    hEarly, hPreChk, hPost⟩ := submitReceipt_write_frame (show 265 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hp
  have hLen6 : 6 ≤ metas.length := by
    have h6 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h6
    exact h6
  have ⟨h0lt, h1lt, h2lt, h3lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length :=
    ⟨by omega, by omega, by omega, by omega⟩
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  have ha1 : tgtA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt (ha0' ▸ hC1)
  have ha2 : poolA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt (ha1 ▸ hC2)
  have ha3 : chkA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt (ha2 ▸ hC3)
  subst ha0' ha1 ha2 ha3
  have hnd0 := nonDup_of_mem_marker hB h0lt hMk0
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hnd3 := nonDup_of_mem_marker hB h3lt hMk3
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h0lt hnd0 hL0
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 104 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 hL2
  have hSz3 : (c.acctOrEmpty (metas[3]'h3lt).key).data.size = 160 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h3lt hnd3 hL3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have hValid2 := slot_spanValid (pid := cfg.incProg) (sz := EpochPool.size) hB h2lt hnd2 hSz2
  have hValid3 := slot_spanValid (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h3lt hnd3 hSz3
  obtain ⟨hFr, hFields⟩ := hPost hValid2.2 hValid3.2
  have hDisj32 := slot_spansDisjoint (pid := cfg.incProg) (szi := ReceiptCheckpoint.size) (szj := EpochPool.size)
    hB h3lt h2lt (by decide) hnd3 hnd2 hSz3 hSz2
  obtain ⟨hAbv0, hDisj30⟩ := slot_key_disj_data (pid := cfg.incProg) (sz := ReceiptCheckpoint.size)
    hB h3lt h0lt (by decide) hnd3 hnd0 hSz3
  obtain ⟨hAbv1, hDisj31⟩ := slot_key_disj_data (pid := cfg.incProg) (sz := ReceiptCheckpoint.size)
    hB h3lt h1lt (by decide) hnd3 hnd1 hSz3
  obtain ⟨hTotLe, hMagP, hClP, hCfgP, hTgtP, hEpP, hScP⟩ :=
    hFields hValid2 hValid3 hDisj32 hAbv0 hDisj30 hAbv1 hDisj31
  let c' := commitTx c metas sg sPost
  let poolKey := (metas[2]'h2lt).key
  let chkKey := (metas[3]'h3lt).key
  have hWr2 : metaIsWritable metas poolKey = true := hInfo2.2.2.2.2.2.2.2.2.1.mp (by exact hW2)
  have hWr3 : metaIsWritable metas chkKey = true := hInfo3.2.2.2.2.2.2.2.2.1.mp (by exact hW3)
  have hOff56 : EpochPool.totalScoreOff.toNat = 56 := rfl
  have hFr2 := dirty2_frame (pid := cfg.incProg) (t := sPost) hB h3lt hnd3 (Nat.le_of_eq hSz3.symm) h2lt hnd2
    (Nat.le_of_eq hSz2.symm) fun x hx hNC hNP => hFr x hx hNC fun ⟨h1, h2⟩ => hNP ⟨by omega, by omega⟩
  have hHdr := fun (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false) =>
    acct_hdr_of_mem_agree (pid := cfg.incProg) (sPost := sPost) hB hi hndi fun x hx => hFr2 i hi hndi (Or.inr hx)
  have hClean : ∀ k, k ≠ poolKey → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hnp hnc =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx =>
      hFr2 j hj hndj (Or.inl ⟨⟨fun h => hnc (hkj.symm.trans h.symm), fun h => hnp (hkj.symm.trans h.symm)⟩,
        hkj.symm ▸ hx⟩)
  have hCfgClean := hClean cfg.cfgKey (fun h => absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide))
    (fun h => absurd (hSz3.symm.trans (h ▸ inv.cfgLive.size)) (by decide))
  have hCfgOk := cfgLive_of_same inv.cfgLive hCfgClean.1 hCfgClean.2.1 hCfgClean.2.2
  have hPRecPost : poolRecord c' poolKey = EpochPool.read sPost (AccountView.dataPtr (incSlotOf c metas sg 2)) :=
    poolRecord_eq_read_slot (pid := cfg.incProg) hB h2lt hnd2 hWr2 ((hHdr 2 h2lt hnd2).2.trans hSz2)
  have hPRecPre : poolRecord c poolKey = _ := poolRecord_eq_read_pre (pid := cfg.incProg) (ix := ix) hB h2lt hnd2 hSz2
  have hKRecPost : chkRecord c' chkKey = ReceiptCheckpoint.read sPost (AccountView.dataPtr (incSlotOf c metas sg 3)) :=
    chkRecord_eq_read_slot (pid := cfg.incProg) hB h3lt hnd3 hWr3 ((hHdr 3 h3lt hnd3).2.trans hSz3)
  have hKRecPre : chkRecord c chkKey = _ := chkRecord_eq_read_pre (pid := cfg.incProg) (ix := ix) hB h3lt hnd3 hSz3
  have hPoolOther := pool_other_fields_eq (p := AccountView.dataPtr (incSlotOf c metas sg 2)) hValid2.2
    fun x h1 h2 hNot => hFr x (by have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
                                  omega)
      (not_inSpan_of_spansDisjoint hDisj32 ⟨h1, h2⟩) hNot
  rw [← hPRecPre] at hPMag hPCfg hPTgt hEarly hPreChk hTotLe hEpP hScP hPoolOther
  rw [← hKRecPre] at hPreChk hScP
  rw [← hPRecPost] at hTotLe hScP hPoolOther
  rw [← hKRecPost] at hMagP hClP hCfgP hTgtP hEpP hScP
  have hPoolOwn : (c.acctOrEmpty poolKey).owner = cfg.incProg := hInfo2.2.2.2.2.1.symm.trans (hOwn2.trans hPid)
  have hChkOwn : (c.acctOrEmpty chkKey).owner = cfg.incProg := hInfo3.2.2.2.2.1.symm.trans (hOwn3.trans hPid)
  have hPoolEx' : (c'.accts poolKey).isSome = true :=
    (commitTx_writable_at_slot c metas sg sPost hWr2 h2lt rfl hnd2).symm ▸ rfl
  have hChkEx' : (c'.accts chkKey).isSome = true :=
    (commitTx_writable_at_slot c metas sg sPost hWr3 h3lt rfl hnd3).symm ▸ rfl
  have hPoolEx : (c.accts poolKey).isSome = true := isSome_of_data_sz_pos (hSz2.symm ▸ by decide)
  have hChkEx : (c.accts chkKey).isSome = true := isSome_of_data_sz_pos (hSz3.symm ▸ by decide)
  have hUniqPool' : ∀ k, isLivePoolFor cfg c' k → k = cfg.poolKey := fun k hLk => by
    by_cases hkp : k = poolKey
    · subst hkp
      exact inv.uniquePool poolKey (isLivePoolFor_of_rec hPoolEx hPoolOwn hSz2 hPMag
        (hPoolOther.2.1.symm.trans hLk.2.1) (hPoolOther.2.2.1.symm.trans hLk.2.2.1)
        (hPoolOther.2.2.2.1.symm.trans hLk.2.2.2))
    · have hS := hClean k hkp fun h =>
        absurd ((h ▸ (live_pool_hdr hLk).2).symm.trans ((hHdr 3 h3lt hnd3).2.trans hSz3)) (by decide)
      exact inv.uniquePool k ((isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk)
  by_cases hPoolEq : poolKey = cfg.poolKey
  · rw [hPoolEq] at hPCfg hPTgt hEarly hPreChk hTotLe hEpP hScP hPoolOther
    have hCfgEq : (metas[0]'h0lt).key = cfg.cfgKey :=
      hInfo0.2.2.2.1.symm.trans (hPCfg.symm.trans inv.poolLive.cfgMatch)
    have hTgtEq : (metas[1]'h1lt).key = cfg.targetKey :=
      hInfo1.2.2.2.1.symm.trans (hPTgt.symm.trans inv.poolLive.targetMatch)
    have hCfgRec0 : cfgRecord c cfg.cfgKey =
        IncentiveConfig.read s0 (AccountView.dataPtr (incSlotOf c metas sg 0)) :=
      hCfgEq ▸ (TypedIncDrainFrame.incCfg_pre_read_from_slot hB h0lt hnd0 hSz0).symm
    have hCsNil : cs = [] := inv.noEarlyClaim (by
      unfold cfgClaimOpenSlot
      rw [hCfgRec0, ← inv.poolLive.epochMatch]
      exact hEarly)
    subst hCsNil
    have hPoolLive' : IncPoolLive cfg c' :=
      ⟨hPoolEq ▸ hPoolEx', hPoolEq ▸ (hHdr 2 h2lt hnd2).1.trans hPoolOwn, hPoolEq ▸ (hHdr 2 h2lt hnd2).2.trans hSz2,
        hPoolOther.1.trans inv.poolLive.magic, hPoolOther.2.1.trans inv.poolLive.cfgMatch,
        hPoolOther.2.2.1.trans inv.poolLive.targetMatch, hPoolOther.2.2.2.1.trans inv.poolLive.epochMatch, by
          rw [hPoolOther.2.2.2.2.1, hCfgOk.2.2]
          exact inv.poolLive.capLeTerminal⟩
    have hChkLive' : isLiveChkFor cfg c' chkKey :=
      isLiveChkFor_of_rec hChkEx' ((hHdr 3 h3lt hnd3).1.trans hChkOwn) ((hHdr 3 h3lt hnd3).2.trans hSz3) hMagP
        (hCfgP.trans (hInfo0.2.2.2.1.trans hCfgEq)) (hTgtP.trans (hInfo1.2.2.2.1.trans hTgtEq))
        (hEpP.trans inv.poolLive.epochMatch)
    refine ⟨_, [], op2_samePool_step inv hCfgOk.1 hPoolLive' hUniqPool' hChkLive'
      ((congrArg UInt64.toNat hPoolOther.2.2.2.2.2).trans inv.mintedEq) hClP (fun hNR => ?_) hTotLe hScP
      fun k hnp hnc => hClean k (hPoolEq ▸ hnp) hnc⟩
    obtain ⟨hM, hC, hT, hLe, -⟩ := hPreChk fun h => hNR (Or.inl h)
    have hGe : (poolRecord c cfg.poolKey).epoch.toNat ≤ (chkRecord c chkKey).lastEpoch.toNat :=
      Nat.le_of_not_lt fun h => hNR (Or.inr (UInt64.lt_iff_toNat_lt.mpr h))
    exact isLiveChkFor_of_rec hChkEx hChkOwn hSz3 hM (hC.trans (hInfo0.2.2.2.1.trans hCfgEq))
      (hT.trans (hInfo1.2.2.2.1.trans hTgtEq))
      ((UInt64.toNat_inj.mp (Nat.le_antisymm hLe hGe)).trans inv.poolLive.epochMatch)
  · have hChkNotLive' : ¬ isLiveChkFor cfg c' chkKey := fun hL => by
      obtain ⟨-, -, -, hC', hT', hE'⟩ := chk_hdr_of_live hL
      exact hPoolEq (inv.uniquePool poolKey (isLivePoolFor_of_rec hPoolEx hPoolOwn hSz2 hPMag
        (hPCfg.trans (hCfgP.symm.trans hC')) (hPTgt.trans (hTgtP.symm.trans hT')) (hEpP.symm.trans hE')))
    exact ⟨keys.erase chkKey, cs, op2_otherPool_step inv rfl hPoolEq
      ⟨hSz2, (hHdr 2 h2lt hnd2).2.trans hSz2⟩ hSz3 hCfgOk hUniqPool' hChkNotLive' hClean⟩

end Percolator.Verify.AbstractIncClaimOp2Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp2Pres."
