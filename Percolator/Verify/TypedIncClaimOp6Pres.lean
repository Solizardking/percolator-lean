import Percolator.Verify.TypedIncClaimOp7Pres

/-!
# Invariant Preservation for Op 6 (`CloseReceiptCheckpoint`)

Proves `op6_closeCheckpoint_preserves_inv`: any successful compiled execution of
`handleCloseReceiptCheckpoint` overwrites `chk` (slot 1, 160B, writable) with `DEAD_MAGIC`
and mutates only lamports of `chk` and `owner`/`dest`, so removing `chk.key` from `keys`
preserves `IncPoolLedgerInv cfg (keys.erase chkKey) cs`.
-/

namespace Percolator.Verify.TypedIncClaimOp6Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedIncClaimMath
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp7Pres

private theorem closeChk_write_frame {s sPost : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseReceiptCheckpoint ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr chkA ownA dstA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok ownA s ∧
      AccountView.nextCursor ownA s = .ok dstA s ∧
      n ≥ 4 ∧ s.mem chkA = ABI.nonDupMarker ∧ s.mem ownA = ABI.nonDupMarker ∧
      s.readU8 (chkA + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (chkA + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      ∀ (_hChkHi : chkA.toNat + 88 + 160 < 2 ^ 64),
        (((ACC_MEM_LO.toNat ≤ dstA.toNat →
          ¬ ((AccountView.dataPtr chkA).toNat ≤ dstA.toNat ∧ dstA.toNat < (AccountView.dataPtr chkA).toNat + 160) →
          s.mem dstA = ABI.nonDupMarker) ∧
         ∀ (_hDstHi : dstA.toNat + 88 < 2 ^ 64),
          (chkA.toNat + 88 + 4 ≤ dstA.toNat ∨ dstA.toNat + 88 ≤ chkA.toNat →
            sPost.readU32 (AccountView.dataPtr chkA) = DEAD_MAGIC) ∧
          ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ ((AccountView.dataPtr chkA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr chkA).toNat + 160) →
            ¬ (chkA.toNat + 72 ≤ x.toNat ∧ x.toNat < chkA.toNat + 80) →
            ¬ (dstA.toNat + 72 ≤ x.toNat ∧ x.toNat < dstA.toNat + 80) →
            sPost.mem x = s.mem x) ∨
        (∀ (_hOwnHi : ownA.toNat + 88 < 2 ^ 64),
          (chkA.toNat + 88 + 4 ≤ ownA.toNat ∨ ownA.toNat + 88 ≤ chkA.toNat →
            sPost.readU32 (AccountView.dataPtr chkA) = DEAD_MAGIC) ∧
          ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ ((AccountView.dataPtr chkA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr chkA).toNat + 160) →
            ¬ (chkA.toNat + 72 ≤ x.toNat ∧ x.toNat < chkA.toNat + 80) →
            ¬ (ownA.toNat + 72 ≤ x.toNat ∧ x.toNat < ownA.toNat + 80) →
            sPost.mem x = s.mem x)) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleCloseReceiptCheckpoint resolveDrainDest claimOpenSlot
    GovernanceModule.checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  all_goals
    obtain ⟨hMkT, hDr⟩ := drainClosed_frame (Nat.le_trans hframe.spLe hHi) hOk
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, hparse, hcursor, hcursor_1, hcursor_2,
      hreq, hreq_5, hreq_9, hreq_10, hreq_7, fun hChkHi => ?_⟩
    have hPD : (AccountView.dataPtr chk).toNat = chk.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hPre : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ ((AccountView.dataPtr chk).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr chk).toNat + 160) →
        _ = s.mem x := fun x hx hNC => hframe.mem x fun bad => by
      rcases bad with low | (w | w)
      · omega
      all_goals exact wspan_sub0 (sz := 160) (by omega) (by decide) hNC w
  · exact Or.inl ⟨fun hLoD hNotC => (hPre dest hLoD hNotC).symm.trans hMkT, fun hDstHi =>
      ⟨fun hDisj => drainClosed_dead hOk (by omega) hDstHi hDisj, fun x hx hNC hLC hLD =>
        (hDr (by omega) hDstHi x hx (fun ⟨h1, h2⟩ => hNC ⟨h1, by omega⟩) hLC hLD).trans (hPre x hx hNC)⟩⟩
  · exact Or.inr fun hOwnHi => ⟨fun hDisj => drainClosed_dead hOk (by omega) hOwnHi hDisj, fun x hx hNC hLC hLO =>
      (hDr (by omega) hOwnHi x hx (fun ⟨h1, h2⟩ => hNC ⟨h1, by omega⟩) hLC hLO).trans (hPre x hx hNC)⟩
  · exact Or.inl ⟨fun hLoD hNotC => (hPre dest hLoD hNotC).symm.trans hMkT, fun hDstHi =>
      ⟨fun hDisj => drainClosed_dead hOk (by omega) hDstHi hDisj, fun x hx hNC hLC hLD =>
        (hDr (by omega) hDstHi x hx (fun ⟨h1, h2⟩ => hNC ⟨h1, by omega⟩) hLC hLD).trans (hPre x hx hNC)⟩⟩
  · exact Or.inr fun hOwnHi => ⟨fun hDisj => drainClosed_dead hOk (by omega) hOwnHi hDisj, fun x hx hNC hLC hLO =>
      (hDr (by omega) hOwnHi x hx (fun ⟨h1, h2⟩ => hNC ⟨h1, by omega⟩) hLC hLO).trans (hPre x hx hNC)⟩

theorem op6_closeCheckpoint_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ keys', IncPoolLedgerInv cfg keys' cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 41 ≤ s0.stackSp.toNat := show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, chkA, ownA, dstA, hp, hC1, hC2, hC3, hnGe, hMk1, hMk2, hW1, hL1, hRes⟩ :=
    closeChk_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen4 : 4 ≤ metas.length := by
    have h4 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h4
    exact h4
  have ⟨h0lt, h1lt, h2lt, h3lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length :=
    ⟨by omega, by omega, by omega, by omega⟩
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  have ha1 : chkA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt (ha0' ▸ hC1)
  have ha2 : ownA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt (ha1 ▸ hC2)
  have ha3 : dstA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt (ha2 ▸ hC3)
  subst ha0' ha1 ha2 ha3
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 160 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h1lt hnd1 hL1
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD1 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 1) (by omega)
  have hBranch := hRes (by omega)
  have h2Ge : (AccountView.dataPtr (incSlotOf c metas sg 1)).toNat + 160 ≤ (incSlotOf c metas sg 2).toNat := by
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
    have hL := txAccSpecs_length c metas sg
    have hB1 := hv.accPtr_toNat (k := 1) (by omega)
    have hB2 := hv.accPtr_toNat (k := 2) (by omega)
    have hMo12 := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := 1) (j := 2) (by omega) (by omega)
    unfold AccountView.nextCursor at hC2
    simp only [bind, SolanaM.bind, pure, SolanaM.pure, rawLoadU8, rawLoadU64, SvmState.readU8,
      hMk1, beq_self_eq_true, ↓reduceIte, hL1, SvmStep.ok.injEq] at hC2
    have hStride : ((ReceiptCheckpoint.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10496 := by decide
    have hLe12 : (incSlotOf c metas sg 1).toNat ≤ (incSlotOf c metas sg 2).toNat := by
      unfold incSlotOf
      rw [hB1, hB2]
      omega
    have hEq2 := congrArg UInt64.toNat hC2.1.symm
    rw [UInt64.toNat_add, hStride] at hEq2
    omega
  have hDeadAndFrame :
      sPost.readU32 (AccountView.dataPtr (incSlotOf c metas sg 1)) = DEAD_MAGIC ∧
      (((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).owner =
          (c.acctOrEmpty (metas[1]'h1lt).key).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size =
          (c.acctOrEmpty (metas[1]'h1lt).key).data.size) ∧
      ∀ k, k ≠ (metas[1]'h1lt).key →
        ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have hBodyFrom : ∀ (t : Nat) (ht : t < metas.length)
        (hndt : ((txAccSpecs c metas sg)[t]'((txAccSpecs_length c metas sg).symm ▸ ht)).isDup = false),
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ ((AccountView.dataPtr (incSlotOf c metas sg 1)).toNat ≤ x.toNat ∧
              x.toNat < (AccountView.dataPtr (incSlotOf c metas sg 1)).toNat + 160) →
          ¬ ((incSlotOf c metas sg 1).toNat + 72 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg 1).toNat + 80) →
          ¬ ((incSlotOf c metas sg t).toNat + 72 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg t).toNat + 80) →
          sPost.mem x = s0.mem x) →
        (((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).owner =
            (c.acctOrEmpty (metas[1]'h1lt).key).owner ∧
          ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size =
            (c.acctOrEmpty (metas[1]'h1lt).key).data.size) ∧
        ∀ k, k ≠ (metas[1]'h1lt).key →
          ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
          ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
      intro t ht hndt hFr
      refine ⟨acct_hdr_of_mem_agree (pid := cfg.incProg) hB h1lt hnd1 fun x hx =>
        hFr x (by
          have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
          all_goals omega)
          (slot_miss_data (pid := cfg.incProg) hB h1lt hnd1 (by omega) h1lt hnd1 (Or.inr hx))
          (slot_miss_lamports (pid := cfg.incProg) hB h1lt hnd1 h1lt hnd1 (Or.inr hx))
          (slot_miss_lamports (pid := cfg.incProg) hB ht hndt h1lt hnd1 (Or.inr hx)),
        fun k hne => acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
          have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
            (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
          have h1j : 1 ≠ j := fun h => by
            subst h
            exact hne hkj.symm
          exact hFr x (by
            rcases (hkj.symm ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩
            all_goals omega)
            (slot_miss_data (pid := cfg.incProg) hB h1lt hnd1 (by omega) hj hndj (Or.inl ⟨h1j, hkj.symm ▸ hx⟩))
            (slot_miss_lamports (pid := cfg.incProg) hB h1lt hnd1 hj hndj (Or.inl (hkj.symm ▸ hx)))
            (slot_miss_lamports (pid := cfg.incProg) hB ht hndt hj hndj (Or.inl (hkj.symm ▸ hx)))⟩
    rcases hBranch with ⟨hMk3F, hFr3⟩ | hFr2
    · have h3Ge : (incSlotOf c metas sg 2).toNat ≤ (incSlotOf c metas sg 3).toNat := by
        have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
        have hL := txAccSpecs_length c metas sg
        have hB2 := hv.accPtr_toNat (k := 2) (by omega)
        have hB3 := hv.accPtr_toNat (k := 3) (by omega)
        have hMo23 := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := 2) (j := 3) (by omega) (by omega)
        unfold incSlotOf
        rw [hB2, hB3]
        omega
      have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
      have hnd3 := nonDup_of_mem_marker hB h3lt (hMk3F (by omega) (by omega))
      have hHi3 : (incSlotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        (serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3).2.1
      obtain ⟨hD3, hF3⟩ := hFr3 (by omega)
      exact ⟨hD3 (Or.inl (by omega)), hBodyFrom 3 h3lt hnd3 hF3⟩
    · obtain ⟨hD2, hF2⟩ := hFr2 (by omega)
      exact ⟨hD2 (Or.inl (by omega)), hBodyFrom 2 h2lt hnd2 hF2⟩
  obtain ⟨hDead, hHdr1, hClean⟩ := hDeadAndFrame
  let c' := commitTx c metas sg sPost
  let chkKey := (metas[1]'h1lt).key
  have hCfgNe : cfg.cfgKey ≠ chkKey := fun h => absurd (hSz1.symm.trans (h ▸ inv.cfgLive.size)) (by decide)
  have hPoolNe : cfg.poolKey ≠ chkKey := fun h => absurd (hSz1.symm.trans (h ▸ inv.poolLive.size)) (by decide)
  have hCfgS := hClean cfg.cfgKey hCfgNe
  have hPoolS := hClean cfg.poolKey hPoolNe
  have hCfgOk := cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2
  have hChkDead : ¬ isLiveChkFor cfg c' chkKey := by
    intro hLive
    have hWr : metaIsWritable metas chkKey = true := hInfo1.2.2.2.2.2.2.2.2.1.mp hW1
    have hCommit := commitTx_writable_at_slot c metas sg sPost hWr h1lt rfl hnd1
    have hSzPost : (c'.acctOrEmpty chkKey).data.size = 160 := hHdr1.2.trans hSz1
    have hMag : (chkRecord c' chkKey).magic = DEAD_MAGIC := by
      have hB : ∀ j, j < 4 → byteArrayRead (c'.acctOrEmpty chkKey).data j =
          sPost.mem (AccountView.dataPtr (incSlotOf c metas sg 1) + UInt64.ofNat j) := fun j hj => by
        have hPS := hSzPost
        simp only [c', Chain.acctOrEmpty, hCommit] at hPS ⊢
        rw [readChainAcctFromSlot_size] at hPS
        have hPS' : (sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset)).toNat = 160 := hPS
        exact readChainAcctFromSlot_byte sPost chkKey (incSlotOf c metas sg 1)
          (c.acctOrEmpty chkKey).executable j (by omega)
      have h0 : byteArrayRead (c'.acctOrEmpty chkKey).data 0 =
          sPost.mem (AccountView.dataPtr (incSlotOf c metas sg 1)) := by
        simpa [u64_add_0] using hB 0 (by decide)
      have h1 := hB 1 (by decide)
      have h2 := hB 2 (by decide)
      have h3 := hB 3 (by decide)
      dsimp only [chkRecord, ReceiptCheckpoint.readBytes]
      unfold byteArrayReadU32
      have hOff0 : ReceiptCheckpoint.magicOff.toNat = 0 := rfl
      rw [hOff0, h0, h1, h2, h3]
      exact hDead
    obtain ⟨a, ha, -, -, hLiveMag, -, -, -⟩ := hLive
    have hEqM : (chkRecord c' chkKey).magic = INC_CHK_MAGIC := by
      unfold chkRecord
      simpa [Chain.acctOrEmpty, ha] using hLiveMag
    exact (show INC_CHK_MAGIC ≠ DEAD_MAGIC by decide) (hEqM.symm.trans hMag)
  have hPoolEq : poolRecord c' cfg.poolKey = poolRecord c cfg.poolKey := by
    unfold poolRecord
    rw [hPoolS.2.2]
  have hUnclEq : ∀ k, k ∈ keys.erase chkKey → unclaimedScoreOf c' k = unclaimedScoreOf c k := fun k hk => by
    unfold unclaimedScoreOf chkRecord
    rw [(hClean k ((mem_erase_iff_of_nodup inv.chks.nodup).mp hk).2).2.2]
  have hClaimedEq : ∀ k, k ∈ keys.erase chkKey → claimedScoreOf c' k = claimedScoreOf c k := fun k hk => by
    unfold claimedScoreOf chkRecord
    rw [(hClean k ((mem_erase_iff_of_nodup inv.chks.nodup).mp hk).2).2.2]
  have hEraseLe : ∀ f : Pubkey → Nat, ((keys.erase chkKey).map f).sum ≤ (keys.map f).sum := fun f => by
    by_cases hMem : chkKey ∈ keys
    · have := sumMap_erase_add (f := f) inv.chks.nodup hMem
      omega
    · rw [List.erase_of_not_mem hMem]
      exact Nat.le_refl _
  have hUnclLe : unclaimedScoreSum c' (keys.erase chkKey) ≤ unclaimedScoreSum c keys := by
    unfold unclaimedScoreSum
    rw [sumMap_congr hUnclEq]
    exact hEraseLe (unclaimedScoreOf c)
  have hClaimedLe : liveClaimedScoreSum c' (keys.erase chkKey) ≤ liveClaimedScoreSum c keys := by
    unfold liveClaimedScoreSum
    rw [sumMap_congr hClaimedEq]
    exact hEraseLe (claimedScoreOf c)
  refine ⟨keys.erase chkKey,
    { cfgLive := hCfgOk.1,
      poolLive := ⟨hPoolS.1 inv.poolLive.exists_, hPoolS.2.1.trans inv.poolLive.ownerProg,
        (congrArg ByteArray.size hPoolS.2.2).trans inv.poolLive.size, hPoolEq ▸ inv.poolLive.magic,
        hPoolEq ▸ inv.poolLive.cfgMatch, hPoolEq ▸ inv.poolLive.targetMatch,
        hPoolEq ▸ inv.poolLive.epochMatch, hPoolEq ▸ hCfgOk.2.2 ▸ inv.poolLive.capLeTerminal⟩,
      uniquePool := fun k hLk => by
        have hne : k ≠ chkKey := fun h => by
          obtain ⟨a, ha, -, hSzA, -⟩ := hLk.1
          have h160 : (c'.acctOrEmpty chkKey).data.size = 160 := hHdr1.2.trans hSz1
          have h104 : (c'.acctOrEmpty chkKey).data.size = EpochPool.size.toNat := by
            have ha' : c'.accts chkKey = some a := h ▸ ha
            simpa [Chain.acctOrEmpty, ha'] using hSzA
          have hE : EpochPool.size.toNat = 104 := rfl
          omega
        have hS := hClean k hne
        exact inv.uniquePool k ((isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk),
      chks :=
        { nodup := nodup_erase inv.chks.nodup chkKey,
          sound := fun k hk => by
            obtain ⟨hMem, hne⟩ := (mem_erase_iff_of_nodup inv.chks.nodup).mp hk
            have hS := hClean k hne
            exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k hMem),
          complete := fun k hLk => by
            have hne : k ≠ chkKey := fun h => hChkDead (h ▸ hLk)
            have hS := hClean k hne
            exact (mem_erase_iff_of_nodup inv.chks.nodup).mpr
              ⟨inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk), hne⟩ },
      noEarlyClaim := fun hLt => inv.noEarlyClaim (hCfgOk.2.1 ▸ hLt),
      scoreSumBound := by
        have h2 := inv.scoreSumBound
        change unclaimedScoreSum c' (keys.erase chkKey) + cs.sum ≤ (poolRecord c' cfg.poolKey).totalScore.toNat
        rw [hPoolEq]
        omega,
      liveClaimedLe := Nat.le_trans hClaimedLe inv.liveClaimedLe,
      mintedEq := hPoolEq ▸ inv.mintedEq }⟩

end Percolator.Verify.TypedIncClaimOp6Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp6Pres."
