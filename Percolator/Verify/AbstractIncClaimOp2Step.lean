import Percolator.Verify.AbstractIncClaimOp2Aux

/-!
# Chain-Level Invariant Step Lemmas for Op 2 (`SubmitReceipt`)

Provides `chk_hdr_of_live`, `live_pool_hdr`, `op2_samePool_step`, and
`op2_otherPool_step` for cleanly splitting same-pool and cross-pool receipt submissions.
-/

namespace Percolator.Verify.AbstractIncClaimOp2Step

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.AbstractIncClaimMath Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractIncClaimOp5Pres Percolator.Verify.AbstractIncClaimOp4Aux
open Percolator.Verify.AbstractIncClaimCfgFrame Percolator.Verify.AbstractIncClaimOp2Bridge
open Percolator.Verify.AbstractIncClaimOp2Aux

/-- Header and record facts of a live checkpoint (inverse of `isLiveChkFor_of_rec`). -/
theorem chk_hdr_of_live {cfg : IncPoolCfg} {c : Chain} {k : Pubkey} (h : isLiveChkFor cfg c k) :
    (c.acctOrEmpty k).owner = cfg.incProg ∧ (c.acctOrEmpty k).data.size = 160 ∧
    (chkRecord c k).magic = INC_CHK_MAGIC ∧ (chkRecord c k).cfg = cfg.cfgKey ∧
    (chkRecord c k).target = cfg.targetKey ∧ (chkRecord c k).lastEpoch = cfg.epoch := by
  obtain ⟨a, ha, hRec⟩ := h
  have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  unfold chkRecord
  rw [hEq]
  exact hRec

/-- Header facts of a live pool. -/
theorem live_pool_hdr {cfg : IncPoolCfg} {c : Chain} {k : Pubkey} (h : isLivePoolFor cfg c k) :
    (c.acctOrEmpty k).owner = cfg.incProg ∧ (c.acctOrEmpty k).data.size = 104 := by
  obtain ⟨⟨a, ha, hOwn, hSz, -⟩, -⟩ := h
  have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  rw [hEq]
  exact ⟨hOwn, hSz⟩

/-- A live checkpoint (160 bytes) is never a 104-byte account. -/
theorem chk_ne_of_size {cfg : IncPoolCfg} {c : Chain} {k p : Pubkey} (hL : isLiveChkFor cfg c k)
    (hSz : (c.acctOrEmpty p).data.size = 104) : k ≠ p := fun h =>
  absurd ((h ▸ (chk_hdr_of_live hL).2.1).symm.trans hSz) (by decide)

/-- A step that writes only inside the data prefixes of two non-duplicate slots `m`, `n` leaves the
    header of every slot and the whole body of every other slot untouched. -/
theorem dirty2_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} (hB : AgaveTxBounds c metas sg ix) {m n wm wn : Nat} (hm : m < metas.length)
    (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false)
    (hwm : wm ≤ (c.acctOrEmpty (metas[m]'hm).key).data.size) (hn : n < metas.length)
    (hndn : ((txAccSpecs c metas sg)[n]'((txAccSpecs_length c metas sg).symm ▸ hn)).isDup = false)
    (hwn : wn ≤ (c.acctOrEmpty (metas[n]'hn).key).data.size)
    (hFr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr (incSlotOf c metas sg m)).toNat ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (incSlotOf c metas sg m)).toNat + wm) →
      ¬ ((AccountView.dataPtr (incSlotOf c metas sg n)).toNat ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (incSlotOf c metas sg n)).toNat + wn) →
      t.mem x = (serializeTx c metas sg ix pid).mem x) (j : Nat) (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false) {x : Ptr}
    (hCase : (((metas[m]'hm).key ≠ (metas[j]'hj).key ∧ (metas[n]'hn).key ≠ (metas[j]'hj).key) ∧
        SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) ∨
      (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
       ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88))) :
    t.mem x = (serializeTx c metas sg ix pid).mem x := by
  have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
    (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
  refine hFr x ?_
    (slot_miss_data (pid := pid) hB hm hndm hwm hj hndj
      (hCase.imp_left fun h => ⟨fun e => h.1.1 (by simp only [e]), h.2⟩))
    (slot_miss_data (pid := pid) hB hn hndn hwn hj hndj
      (hCase.imp_left fun h => ⟨fun e => h.1.2 (by simp only [e]), h.2⟩))
  rcases hCase with ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  all_goals omega

private theorem sum_erase_le {keys : List Pubkey} (hnd : keys.Nodup) (k : Pubkey) (f : Pubkey → Nat) :
    ((keys.erase k).map f).sum ≤ (keys.map f).sum := by
  by_cases hMem : k ∈ keys
  · exact Nat.le.intro (sumMap_erase_add hnd hMem)
  · exact Nat.le_of_eq (by rw [List.erase_of_not_mem hMem])

/-- Checkpoints other than `chkKey` survive a step that leaves every account other than `chkKey` and a
    104-byte account `P` untouched: the erased enumeration stays sound and complete with the same scores. -/
private theorem erase_frame {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat} {c c' : Chain}
    {P chkKey : Pubkey} (inv : IncPoolLedgerInv cfg keys cs c)
    (hPSz : (c.acctOrEmpty P).data.size = 104 ∧ (c'.acctOrEmpty P).data.size = 104)
    (hClean : ∀ k, k ≠ P → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    (keys.erase chkKey).Nodup ∧ (∀ k ∈ keys.erase chkKey, isLiveChkFor cfg c' k) ∧
    (∀ k, isLiveChkFor cfg c' k → k ≠ chkKey → k ∈ keys.erase chkKey) ∧
    unclaimedScoreSum c' (keys.erase chkKey) = unclaimedScoreSum c (keys.erase chkKey) ∧
    liveClaimedScoreSum c' (keys.erase chkKey) ≤ liveClaimedScoreSum c keys := by
  have hIff := @mem_erase_iff_of_nodup keys inv.chks.nodup chkKey
  have hC := fun k (hk : k ∈ keys.erase chkKey) =>
    hClean k (chk_ne_of_size (inv.chks.sound k (hIff.mp hk).1) hPSz.1) (hIff.mp hk).2
  have hR : ∀ k ∈ keys.erase chkKey, chkRecord c' k = chkRecord c k := fun k hk =>
    congrArg ReceiptCheckpoint.readBytes (hC k hk).2.2
  refine ⟨nodup_erase inv.chks.nodup chkKey, fun k hk => ?_, fun k hLk hkc => ?_, ?_, ?_⟩
  · have hS := hC k hk
    exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k (hIff.mp hk).1)
  · have hS := hClean k (chk_ne_of_size hLk hPSz.2) hkc
    exact hIff.mpr ⟨inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk), hkc⟩
  · unfold unclaimedScoreSum
    exact sumMap_congr fun k hk => by simp only [unclaimedScoreOf, hR k hk]
  · unfold liveClaimedScoreSum
    rw [sumMap_congr (g := claimedScoreOf c') (f := claimedScoreOf c) fun k hk => by
      simp only [claimedScoreOf, hR k hk]]
    exact sum_erase_le inv.chks.nodup chkKey _

theorem op2_samePool_step {cfg : IncPoolCfg} {keys : List Pubkey} {c c' : Chain}
    {chkKey : Pubkey} (inv : IncPoolLedgerInv cfg keys [] c) (hCfgLive' : IncCfgLive cfg c')
    (hPoolLive' : IncPoolLive cfg c') (hUniqPool' : ∀ k, isLivePoolFor cfg c' k → k = cfg.poolKey)
    (hChkLive' : isLiveChkFor cfg c' chkKey)
    (hMinted0 : (poolRecord c' cfg.poolKey).totalMinted.toNat = 0)
    (hClPost0 : (chkRecord c' chkKey).hasClaimed = 0)
    {R : Prop} [Decidable R] (hLivePre : ¬ R → isLiveChkFor cfg c chkKey)
    (hTotLe : (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c' cfg.poolKey).totalScore.toNat)
    (hScore : (chkRecord c' chkKey).epochScore.toNat = (if R then 0 else (chkRecord c chkKey).epochScore.toNat) +
      ((poolRecord c' cfg.poolKey).totalScore.toNat - (poolRecord c cfg.poolKey).totalScore.toNat))
    (hOtherClean : ∀ k, k ≠ cfg.poolKey → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg (chkKey :: keys.erase chkKey) [] c' := by
  obtain ⟨hNd, hSound, hCompl, hUnclEq, hClLe⟩ :=
    erase_frame (chkKey := chkKey) inv ⟨inv.poolLive.size, hPoolLive'.size⟩ hOtherClean
  have hCl0 := inv.liveClaimedLe
  have hBnd := inv.scoreSumBound
  unfold unclaimedScoreSum at hBnd hUnclEq
  unfold liveClaimedScoreSum at hCl0 hClLe
  have hU' : unclaimedScoreOf c' chkKey = (chkRecord c' chkKey).epochScore.toNat := by
    simp only [unclaimedScoreOf, hClPost0, ↓reduceIte]
  have hC' : claimedScoreOf c' chkKey = 0 := by simp only [claimedScoreOf, hClPost0, ↓reduceIte]
  have hSplit : unclaimedScoreOf c' chkKey + ((keys.erase chkKey).map (unclaimedScoreOf c)).sum +
      (poolRecord c cfg.poolKey).totalScore.toNat ≤
      (keys.map (unclaimedScoreOf c)).sum + (poolRecord c' cfg.poolKey).totalScore.toNat := by
    by_cases hMem : chkKey ∈ keys
    · have hU := sumMap_erase_add (f := unclaimedScoreOf c) inv.chks.nodup hMem
      have hC := le_sumMap_of_mem (f := claimedScoreOf c) hMem
      have hSc : unclaimedScoreOf c chkKey + claimedScoreOf c chkKey = (chkRecord c chkKey).epochScore.toNat := by
        by_cases h : (chkRecord c chkKey).hasClaimed = 0
        all_goals simp [unclaimedScoreOf, claimedScoreOf, h]
      simp only [List.sum_nil] at hCl0
      split at hScore
      all_goals omega
    · have hR := Classical.byContradiction fun hN => hMem (inv.chks.complete chkKey (hLivePre hN))
      simp only [hR, ↓reduceIte] at hScore
      rw [List.erase_of_not_mem hMem]
      omega
  exact
    { cfgLive := hCfgLive', poolLive := hPoolLive', uniquePool := hUniqPool',
      chks :=
        { nodup := List.nodup_cons.mpr ⟨fun h => ((mem_erase_iff_of_nodup inv.chks.nodup).mp h).2 rfl, hNd⟩,
          sound := fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hkm
            · exact hChkLive'
            · exact hSound k hkm,
          complete := fun k hLk => by
            by_cases hkc : k = chkKey
            · exact List.mem_cons.mpr (Or.inl hkc)
            · exact List.mem_cons_of_mem _ (hCompl k hLk hkc) },
      noEarlyClaim := fun _ => rfl,
      scoreSumBound := by
        unfold unclaimedScoreSum
        simp only [List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero] at hBnd ⊢
        omega,
      liveClaimedLe := by
        unfold liveClaimedScoreSum
        simp only [List.map_cons, List.sum_cons, List.sum_nil, hC'] at hCl0 ⊢
        omega,
      mintedEq := hMinted0 }

theorem op2_otherPool_step {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} {poolKey chkKey : Pubkey} (inv : IncPoolLedgerInv cfg keys cs c)
    (hSlot : c'.slot = c.slot) (hPoolNe : poolKey ≠ cfg.poolKey)
    (hPoolSz : (c.acctOrEmpty poolKey).data.size = 104 ∧ (c'.acctOrEmpty poolKey).data.size = 104)
    (hChkSz : (c.acctOrEmpty chkKey).data.size = 160)
    (hCfgOk : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (hUniqPool' : ∀ k, isLivePoolFor cfg c' k → k = cfg.poolKey)
    (hChkNotLive' : ¬ isLiveChkFor cfg c' chkKey)
    (hClean : ∀ k, k ≠ poolKey → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg (keys.erase chkKey) cs c' := by
  have hPoolClean := hClean cfg.poolKey (Ne.symm hPoolNe)
    (fun h => absurd (hChkSz.symm.trans (h ▸ inv.poolLive.size)) (by decide))
  have hPoolEqR : poolRecord c' cfg.poolKey = poolRecord c cfg.poolKey :=
    congrArg EpochPool.readBytes hPoolClean.2.2
  obtain ⟨hNd, hSound, hCompl, hUnclEq, hClLe⟩ := erase_frame (chkKey := chkKey) inv hPoolSz hClean
  have hUnclLe := sum_erase_le inv.chks.nodup chkKey (unclaimedScoreOf c)
  exact
    { cfgLive := hCfgOk.1,
      poolLive := ⟨hPoolClean.1 inv.poolLive.exists_, hPoolClean.2.1.trans inv.poolLive.ownerProg,
        (congrArg ByteArray.size hPoolClean.2.2).trans inv.poolLive.size, hPoolEqR ▸ inv.poolLive.magic,
        hPoolEqR ▸ inv.poolLive.cfgMatch, hPoolEqR ▸ inv.poolLive.targetMatch,
        hPoolEqR ▸ inv.poolLive.epochMatch, hPoolEqR ▸ hCfgOk.2.2 ▸ inv.poolLive.capLeTerminal⟩,
      uniquePool := hUniqPool',
      chks := ⟨hNd, hSound, fun k hLk => hCompl k hLk fun h => hChkNotLive' (h ▸ hLk)⟩,
      noEarlyClaim := fun hLt => inv.noEarlyClaim (hSlot ▸ hCfgOk.2.1 ▸ hLt),
      scoreSumBound := by
        have hBnd := inv.scoreSumBound
        unfold unclaimedScoreSum at hBnd hUnclEq ⊢
        rw [hPoolEqR]
        omega,
      liveClaimedLe := Nat.le_trans hClLe inv.liveClaimedLe,
      mintedEq := hPoolEqR ▸ inv.mintedEq }

end Percolator.Verify.AbstractIncClaimOp2Step

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp2Step."
