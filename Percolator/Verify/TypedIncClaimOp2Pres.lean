import Percolator.Verify.TypedIncClaimOp2Step

/-!
# Invariant Preservation for Op 2 (`SubmitReceipt`)

Proves `op2_submitReceipt_preserves_inv` for compiled `handleSubmitReceipt`.
-/

namespace Percolator.Verify.TypedIncClaimOp2Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedIncClaimMath
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp2Bridge Percolator.Verify.TypedIncClaimOp2Aux
open Percolator.Verify.TypedIncClaimOp2Step

theorem op2_submitReceipt_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleSubmitReceipt ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ keys' cs', IncPoolLedgerInv cfg keys' cs' (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  obtain ⟨n, cfgA, ixS, pidPtr, tgtA, poolA, chkA, recA, hp, hC1, hC2, hC3, _, hnGe,
    hMk0, hMk1, hMk2, hMk3, hW2, hW3, hOwn2, hOwn3, hL0, hL1, hL2, hL3, hPMag, hPCfg, hPTgt,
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
  have hHi3 : (incSlotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have hPD3 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 3) (by omega)
  obtain ⟨hFr, hFields⟩ := hPost (by omega) (by omega)
  have hValid2 := slot_spanValid (pid := cfg.incProg) (sz := EpochPool.size) hB h2lt hnd2 hSz2
  have hValid3 := slot_spanValid (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h3lt hnd3 hSz3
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
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have hHdr : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false),
      (c'.acctOrEmpty (metas[i]'hi).key).owner = (c.acctOrEmpty (metas[i]'hi).key).owner ∧
      (c'.acctOrEmpty (metas[i]'hi).key).data.size = (c.acctOrEmpty (metas[i]'hi).key).data.size := fun i hi hndi =>
    acct_hdr_of_mem_agree (pid := cfg.incProg) hB hi hndi fun x hx =>
      hFr x (by
        have hLoI : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg i).toNat :=
          (serializeTx_slot_info c metas sg ix cfg.incProg hB hi hndi).1
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (slot_miss_data (pid := cfg.incProg) (w := 160) hB h3lt hnd3 (by omega) hi hndi (Or.inr hx))
        (fun ⟨h1, h2⟩ => slot_miss_data (pid := cfg.incProg) (w := 104) hB h2lt hnd2 (by omega) hi hndi (Or.inr hx)
          ⟨by omega, by omega⟩)
  have hClean : ∀ k, k ≠ poolKey → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hnp hnc =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
        (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
      have h2j : 2 ≠ j := fun h => by
        subst h
        exact hnp hkj.symm
      have h3j : 3 ≠ j := fun h => by
        subst h
        exact hnc hkj.symm
      exact hFr x (by
        rcases (hkj.symm ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (slot_miss_data (pid := cfg.incProg) (w := 160) hB h3lt hnd3 (by omega) hj hndj (Or.inl ⟨h3j, hkj.symm ▸ hx⟩))
        (fun ⟨h1, h2⟩ => slot_miss_data (pid := cfg.incProg) (w := 104) hB h2lt hnd2 (by omega) hj hndj
          (Or.inl ⟨h2j, hkj.symm ▸ hx⟩) ⟨by omega, by omega⟩)
  have hCfgClean := hClean cfg.cfgKey (fun h => absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide))
    (fun h => absurd (hSz3.symm.trans (h ▸ inv.cfgLive.size)) (by decide))
  have hCfgOk := cfgLive_of_same inv.cfgLive hCfgClean.1 hCfgClean.2.1 hCfgClean.2.2
  have hPRecPost : poolRecord c' poolKey = EpochPool.read sPost (AccountView.dataPtr (incSlotOf c metas sg 2)) :=
    poolRecord_eq_read_slot (pid := cfg.incProg) hB h2lt hnd2 hWr2 ((hHdr 2 h2lt hnd2).2.trans hSz2)
  have hPRecPre : poolRecord c poolKey =
      EpochPool.read (serializeTx c metas sg ix cfg.incProg) (AccountView.dataPtr (incSlotOf c metas sg 2)) :=
    poolRecord_eq_read_pre (pid := cfg.incProg) hB h2lt hnd2 hSz2
  have hKRecPost : chkRecord c' chkKey = ReceiptCheckpoint.read sPost (AccountView.dataPtr (incSlotOf c metas sg 3)) :=
    chkRecord_eq_read_slot (pid := cfg.incProg) hB h3lt hnd3 hWr3 ((hHdr 3 h3lt hnd3).2.trans hSz3)
  have hKRecPre : chkRecord c chkKey =
      ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg) (AccountView.dataPtr (incSlotOf c metas sg 3)) :=
    chkRecord_eq_read_pre (pid := cfg.incProg) hB h3lt hnd3 hSz3
  have hPoolOther := pool_other_fields_eq (p := AccountView.dataPtr (incSlotOf c metas sg 2)) (by omega)
    fun x h1 h2 hNot => hFr x (by have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
                                  omega)
      (fun ⟨ha, hb⟩ => slot_inSpan_disj_body (pid := cfg.incProg) hB h3lt h2lt (by decide) hnd3 hnd2 (by omega)
        (Or.inr ⟨by omega, by omega⟩) (show inSpan (AccountView.dataPtr (incSlotOf c metas sg 3))
          ReceiptCheckpoint.size x from ⟨ha, hb⟩))
      (by omega)
  have hPoolOwn : (c.acctOrEmpty poolKey).owner = cfg.incProg := hInfo2.2.2.2.2.1.symm.trans (hOwn2.trans hPid)
  have hChkOwn : (c.acctOrEmpty chkKey).owner = cfg.incProg := hInfo3.2.2.2.2.1.symm.trans (hOwn3.trans hPid)
  have hPoolEx' : (c'.accts poolKey).isSome = true := by
    rw [commitTx_writable_at_slot c metas sg sPost hWr2 h2lt rfl hnd2]
    rfl
  have hChkEx' : (c'.accts chkKey).isSome = true := by
    rw [commitTx_writable_at_slot c metas sg sPost hWr3 h3lt rfl hnd3]
    rfl
  have hPoolEx : (c.accts poolKey).isSome = true := isSome_of_data_sz_pos (hSz2.symm ▸ by decide)
  have hChkEx : (c.accts chkKey).isSome = true := isSome_of_data_sz_pos (hSz3.symm ▸ by decide)
  have hUniqPool' : ∀ k, isLivePoolFor cfg c' k → k = cfg.poolKey := fun k hLk => by
    by_cases hkp : k = poolKey
    · subst hkp
      obtain ⟨⟨a', ha', -, -, hm'⟩, hc', ht', he'⟩ := hLk
      have hEqRec : poolRecord c' poolKey = EpochPool.readBytes a'.data := by
        unfold poolRecord
        simp [Chain.acctOrEmpty, ha']
      exact inv.uniquePool poolKey (isLivePoolFor_of_rec hPoolEx hPoolOwn hSz2
        (by rw [hPRecPre, ← hPoolOther.1, ← hPRecPost, hEqRec]
            exact hm')
        (by rw [hPRecPre, ← hPoolOther.2.1, ← hPRecPost]
            exact hc')
        (by rw [hPRecPre, ← hPoolOther.2.2.1, ← hPRecPost]
            exact ht')
        (by rw [hPRecPre, ← hPoolOther.2.2.2.1, ← hPRecPost]
            exact he'))
    · have hkc : k ≠ chkKey := fun h => by
        obtain ⟨a, ha, -, hSzA, -⟩ := hLk.1
        have h160 : (c'.acctOrEmpty chkKey).data.size = 160 := (hHdr 3 h3lt hnd3).2.trans hSz3
        have h104 : (c'.acctOrEmpty chkKey).data.size = EpochPool.size.toNat := by
          have ha' : c'.accts chkKey = some a := h ▸ ha
          simpa [Chain.acctOrEmpty, ha'] using hSzA
        have hE : EpochPool.size.toNat = 104 := rfl
        omega
      have hS := hClean k hkp hkc
      exact inv.uniquePool k ((isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk)
  by_cases hPoolEq : poolKey = cfg.poolKey
  · have hCfgEq : (metas[0]'h0lt).key = cfg.cfgKey :=
      ((by rw [hPRecPre, hPCfg, hInfo0.2.2.2.1] : (poolRecord c poolKey).cfg = (metas[0]'h0lt).key).symm).trans
        (hPoolEq ▸ inv.poolLive.cfgMatch)
    have hTgtEq : (metas[1]'h1lt).key = cfg.targetKey :=
      ((by rw [hPRecPre, hPTgt, hInfo1.2.2.2.1] : (poolRecord c poolKey).target = (metas[1]'h1lt).key).symm).trans
        (hPoolEq ▸ inv.poolLive.targetMatch)
    have hEpEq : (poolRecord c poolKey).epoch = cfg.epoch := hPoolEq ▸ inv.poolLive.epochMatch
    have hCfgRec0 : cfgRecord c cfg.cfgKey =
        IncentiveConfig.read s0 (AccountView.dataPtr (incSlotOf c metas sg 0)) := by
      rw [← hCfgEq]
      unfold cfgRecord
      let codec : TypedStructCodec IncentiveConfig := svm_codec IncentiveConfig
      exact codec.readBytes_eq (slot_spanValid (pid := cfg.incProg) (sz := IncentiveConfig.size) hB h0lt hnd0 hSz0)
        fun idx hidx =>
        (hInfo0.2.2.2.2.2.2.2.2.2 idx (by rw [hSz0]
                                          exact hidx)).symm
    have hCsNil : cs = [] := inv.noEarlyClaim (by
      unfold cfgClaimOpenSlot
      rw [hCfgRec0, ← hEpEq, hPRecPre]
      exact hEarly)
    subst hCsNil
    have hPoolLive' : IncPoolLive cfg c' := by
      refine ⟨hPoolEq ▸ hPoolEx', hPoolEq ▸ (hHdr 2 h2lt hnd2).1.trans hPoolOwn,
        hPoolEq ▸ (hHdr 2 h2lt hnd2).2.trans hSz2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hPoolEq, hPRecPost, hPoolOther.1, ← hPRecPre, hPoolEq]
        exact inv.poolLive.magic
      · rw [← hPoolEq, hPRecPost, hPoolOther.2.1, ← hPRecPre, hPoolEq]
        exact inv.poolLive.cfgMatch
      · rw [← hPoolEq, hPRecPost, hPoolOther.2.2.1, ← hPRecPre, hPoolEq]
        exact inv.poolLive.targetMatch
      · rw [← hPoolEq, hPRecPost, hPoolOther.2.2.2.1, ← hPRecPre, hPoolEq]
        exact inv.poolLive.epochMatch
      · rw [← hPoolEq, hPRecPost, hPoolOther.2.2.2.2.1, ← hPRecPre, hPoolEq, hCfgOk.2.2]
        exact inv.poolLive.capLeTerminal
    have hChkLive' : isLiveChkFor cfg c' chkKey :=
      isLiveChkFor_of_rec hChkEx' ((hHdr 3 h3lt hnd3).1.trans hChkOwn) ((hHdr 3 h3lt hnd3).2.trans hSz3)
        ((congrArg ReceiptCheckpoint.magic hKRecPost).trans hMagP)
        ((congrArg ReceiptCheckpoint.cfg hKRecPost).trans (hCfgP.trans (hInfo0.2.2.2.1.trans hCfgEq)))
        ((congrArg ReceiptCheckpoint.target hKRecPost).trans (hTgtP.trans (hInfo1.2.2.2.1.trans hTgtEq)))
        ((congrArg ReceiptCheckpoint.lastEpoch hKRecPost).trans
          (hEpP.trans ((congrArg EpochPool.epoch hPRecPre).symm.trans hEpEq)))
    have hLiveIffRoll : isLiveChkFor cfg c chkKey ↔
        ¬ ((ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 3))).magic = 0 ∨
           (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 3))).lastEpoch <
             (EpochPool.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 2))).epoch) := by
      constructor
      · intro ⟨a0, ha0, _, _, hM0, _, _, hE0⟩ hBad
        have hEq0 : chkRecord c chkKey = ReceiptCheckpoint.readBytes a0.data := by
          unfold chkRecord
          simp [Chain.acctOrEmpty, ha0]
        rcases hBad with h0 | hLt
        · exact (show INC_CHK_MAGIC ≠ 0 by decide) (hM0.symm.trans (by
            rw [← hEq0, hKRecPre]
            exact h0))
        · rw [← hKRecPre, ← hPRecPre, hEq0, hE0, hEpEq] at hLt
          exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hLt)
      · intro hNotRoll
        obtain ⟨hM, hC, hT, hLe, -⟩ := hPreChk (fun h => hNotRoll (Or.inl h))
        have hEqE : (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 3))).lastEpoch =
            (EpochPool.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 2))).epoch :=
          UInt64.toNat_inj.mp (by
            have hGe : (EpochPool.read (serializeTx c metas sg ix cfg.incProg)
                  (AccountView.dataPtr (incSlotOf c metas sg 2))).epoch.toNat ≤
                (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
                  (AccountView.dataPtr (incSlotOf c metas sg 3))).lastEpoch.toNat :=
              Classical.byContradiction fun h => hNotRoll (Or.inr (UInt64.lt_iff_toNat_lt.mpr (by omega)))
            omega)
        exact isLiveChkFor_of_rec hChkEx hChkOwn hSz3
          ((congrArg ReceiptCheckpoint.magic hKRecPre).trans hM)
          ((congrArg ReceiptCheckpoint.cfg hKRecPre).trans (hC.trans (hInfo0.2.2.2.1.trans hCfgEq)))
          ((congrArg ReceiptCheckpoint.target hKRecPre).trans (hT.trans (hInfo1.2.2.2.1.trans hTgtEq)))
          ((congrArg ReceiptCheckpoint.lastEpoch hKRecPre).trans
            (hEqE.trans ((congrArg EpochPool.epoch hPRecPre).symm.trans hEpEq)))
    obtain ⟨keys', hInv'⟩ := op2_samePool_step inv hCfgOk hPoolLive' hUniqPool' hChkLive'
      (by rw [← hPoolEq, hPRecPre, hPRecPost]
          exact hTotLe)
      (by rw [← hPoolEq, hPRecPost, hPoolOther.2.2.2.2.2, ← hPRecPre, hPoolEq]
          exact inv.mintedEq)
      ((congrArg ReceiptCheckpoint.hasClaimed hKRecPost).trans hClP)
      (fun hL => by
        have hNR := hLiveIffRoll.mp hL
        rw [hKRecPost, hScP, ← hPoolEq, hPRecPost, hPRecPre, hKRecPre]
        simp only [hNR, ↓reduceIte])
      (fun hL => by
        have hR : (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 3))).magic = 0 ∨
            (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
              (AccountView.dataPtr (incSlotOf c metas sg 3))).lastEpoch <
              (EpochPool.read (serializeTx c metas sg ix cfg.incProg)
                (AccountView.dataPtr (incSlotOf c metas sg 2))).epoch :=
          Classical.byContradiction fun hN => hL (hLiveIffRoll.mpr hN)
        rw [hKRecPost, hScP, ← hPoolEq, hPRecPost, hPRecPre]
        simp only [hR, ↓reduceIte, Nat.zero_add])
      (fun ⟨a0, ha0, _, _, hM0, _, _, hE0⟩ => by
        have hEq0 : chkRecord c chkKey = ReceiptCheckpoint.readBytes a0.data := by
          unfold chkRecord
          simp [Chain.acctOrEmpty, ha0]
        have hNz : (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
            (AccountView.dataPtr (incSlotOf c metas sg 3))).magic ≠ 0 := by
          rw [← hKRecPre, hEq0, hM0]
          decide
        rw [hKRecPre]
        exact (hPreChk hNz).2.2.2.2 (by rw [← hKRecPre, ← hPRecPre, hEq0, hE0, hEpEq]))
      (fun k hnp hnc => hClean k (hPoolEq ▸ hnp) hnc)
    exact ⟨keys', [], hInv'⟩
  · have hChkNotLive' : ¬ isLiveChkFor cfg c' chkKey := fun ⟨a', ha', _, _, _, hC', hT', hE'⟩ => by
      have hEqR : chkRecord c' chkKey = ReceiptCheckpoint.readBytes a'.data := by
        unfold chkRecord
        simp [Chain.acctOrEmpty, ha']
      exact hPoolEq (inv.uniquePool poolKey (isLivePoolFor_of_rec hPoolEx hPoolOwn hSz2
        ((congrArg EpochPool.magic hPRecPre).trans hPMag)
        ((congrArg EpochPool.cfg hPRecPre).trans (hPCfg.trans (hCfgP.symm.trans
          ((congrArg ReceiptCheckpoint.cfg hKRecPost).symm.trans ((congrArg ReceiptCheckpoint.cfg hEqR).trans hC')))))
        (by rw [hPRecPre, hPTgt, ← hTgtP, ← hKRecPost, hEqR, hT'])
        ((congrArg EpochPool.epoch hPRecPre).trans (hEpP.symm.trans
          ((congrArg ReceiptCheckpoint.lastEpoch hKRecPost).symm.trans
            ((congrArg ReceiptCheckpoint.lastEpoch hEqR).trans hE'))))))
    exact ⟨keys.erase chkKey, cs, op2_otherPool_step inv rfl hPoolEq
      ⟨hSz2, (hHdr 2 h2lt hnd2).2.trans hSz2⟩ hSz3 hCfgOk hUniqPool' hChkNotLive' hClean⟩

end Percolator.Verify.TypedIncClaimOp2Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp2Pres."
