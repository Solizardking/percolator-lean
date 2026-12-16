import Percolator.Verify.AbstractIncClaimOp3Aux
import Percolator.Verify.AbstractIncClaimOp2Step

/-!
# Chain-Level Invariant Step Lemmas for Op 3 (`ClaimEpoch`)

Provides `acct_hdr_all`, `live_chk_hdr`, `op3_samePool_step`, and `op3_otherPool_step`.
-/

namespace Percolator.Verify.AbstractIncClaimOp3Step

open LeanSVM LeanSVM.Verify
open Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimMath Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.AbstractIncClaimOp5Pres
open Percolator.Verify.AbstractIncClaimOp2Bridge Percolator.Verify.AbstractIncClaimOp2Step

theorem acct_hdr_all {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} (_hB : AgaveTxBounds c metas sg ix)
    (hHdr : ∀ (j : Nat) (hj : j < metas.length)
      (_hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false),
      ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).owner = (c.acctOrEmpty (metas[j]'hj).key).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data.size =
        (c.acctOrEmpty (metas[j]'hj).key).data.size) (k : Pubkey) :
    ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((commitTx c metas sg sPost).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
  by_cases hWr : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hndj, _⟩ := commitTx_writable_slot c metas sg sPost hWr
    rw [← hkj]
    exact hHdr j hj hndj
  · have hEq := commitTx_not_writable_eq c metas sg sPost (Bool.eq_false_iff.mpr hWr)
    simp [Chain.acctOrEmpty, hEq]

/-- Header and record facts of a live checkpoint (inverse of `isLiveChkFor_of_rec`). -/
theorem live_chk_hdr {cfg : IncPoolCfg} {c : Chain} {k : Pubkey} (h : isLiveChkFor cfg c k) :
    (c.acctOrEmpty k).owner = cfg.incProg ∧ (c.acctOrEmpty k).data.size = 160 ∧
    (chkRecord c k).magic = INC_CHK_MAGIC ∧ (chkRecord c k).cfg = cfg.cfgKey ∧
    (chkRecord c k).target = cfg.targetKey ∧ (chkRecord c k).lastEpoch = cfg.epoch :=
  chk_hdr_of_live h

/-- Liveness transfers across the step for every key other than the two written records. -/
private theorem clean_live {cfg : IncPoolCfg} {c c' : Chain} {pk ck k : Pubkey}
    (hOwnPres : ∀ k, (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hCleanInc : ∀ k, k ≠ pk → k ≠ ck → (c.acctOrEmpty k).owner = cfg.incProg →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) (hkp : k ≠ pk) (hkc : k ≠ ck) :
    (isLivePoolFor cfg c' k → isLivePoolFor cfg c k) ∧ (isLiveChkFor cfg c' k → isLiveChkFor cfg c k) ∧
    (isLiveChkFor cfg c k → isLiveChkFor cfg c' k ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hS := hCleanInc k hkp hkc ((hOwnPres k).symm.trans (live_pool_hdr h).1)
    exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp h
  · have hS := hCleanInc k hkp hkc ((hOwnPres k).symm.trans (live_chk_hdr h).1)
    exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp h
  · have hS := hCleanInc k hkp hkc (live_chk_hdr h).1
    exact ⟨(isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr h, hS.2.2⟩

theorem op3_samePool_step {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} {chkKey : Pubkey} {payout : UInt64} (inv : IncPoolLedgerInv cfg keys cs c)
    (hSlot : c'.slot = c.slot) (hOpen : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hCfgOk : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (hPoolEx' : (c'.accts cfg.poolKey).isSome = true) (hChkEx' : (c'.accts chkKey).isSome = true)
    (hPoolOwn' : (c'.acctOrEmpty cfg.poolKey).owner = cfg.incProg)
    (hPoolSz' : (c'.acctOrEmpty cfg.poolKey).data.size = 104)
    (hChkOwn' : (c'.acctOrEmpty chkKey).owner = cfg.incProg)
    (hChkSz' : (c'.acctOrEmpty chkKey).data.size = 160)
    (hPoolRec' : poolRecord c' cfg.poolKey =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout })
    (hChkRec' : chkRecord c' chkKey = { chkRecord c chkKey with hasClaimed := 1 })
    (hChkLivePre : isLiveChkFor cfg c chkKey) (hUnclPre : (chkRecord c chkKey).hasClaimed = 0)
    (hPayNat : payout.toNat =
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    (hAddFit : (poolRecord c cfg.poolKey).totalMinted.toNat + payout.toNat < 2 ^ 64)
    (hOwnPres : ∀ k, (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hCleanInc : ∀ k, k ≠ cfg.poolKey → k ≠ chkKey → (c.acctOrEmpty k).owner = cfg.incProg →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg keys ((chkRecord c chkKey).epochScore.toNat :: cs) c' := by
  have hMem : chkKey ∈ keys := inv.chks.complete chkKey hChkLivePre
  have hClean := fun k => clean_live (k := k) hOwnPres hCleanInc
  have hChkNePool : ∀ k, isLiveChkFor cfg c k → k ≠ cfg.poolKey := fun k hLk =>
    chk_ne_of_size hLk inv.poolLive.size
  have hChkLive' : isLiveChkFor cfg c' chkKey := by
    obtain ⟨-, -, hM0, hC0, hT0, hE0⟩ := live_chk_hdr hChkLivePre
    exact isLiveChkFor_of_rec hChkEx' hChkOwn' hChkSz' (hChkRec' ▸ hM0) (hChkRec' ▸ hC0) (hChkRec' ▸ hT0)
      (hChkRec' ▸ hE0)
  have hData : ∀ x ∈ keys, x ≠ chkKey → chkRecord c' x = chkRecord c x := fun x hx hne =>
    congrArg ReceiptCheckpoint.readBytes
      ((hClean x (hChkNePool x (inv.chks.sound x hx)) hne).2.2 (inv.chks.sound x hx)).2
  have hUnclRep := sumMap_replace (f := unclaimedScoreOf c) (g := unclaimedScoreOf c') inv.chks.nodup hMem
    fun x hx hne => by simp only [unclaimedScoreOf, hData x hx hne]
  have hClRep := sumMap_replace (f := claimedScoreOf c) (g := claimedScoreOf c') inv.chks.nodup hMem
    fun x hx hne => by simp only [claimedScoreOf, hData x hx hne]
  have hU0 : unclaimedScoreOf c chkKey = (chkRecord c chkKey).epochScore.toNat := by
    simp [unclaimedScoreOf, hUnclPre]
  have hU1 : unclaimedScoreOf c' chkKey = 0 := by simp [unclaimedScoreOf, hChkRec']
  have hC1 : claimedScoreOf c' chkKey = (chkRecord c chkKey).epochScore.toNat := by
    simp [claimedScoreOf, hChkRec']
  exact
    { cfgLive := hCfgOk.1,
      poolLive := ⟨hPoolEx', hPoolOwn', hPoolSz', hPoolRec' ▸ inv.poolLive.magic, hPoolRec' ▸ inv.poolLive.cfgMatch,
        hPoolRec' ▸ inv.poolLive.targetMatch, hPoolRec' ▸ inv.poolLive.epochMatch,
        hPoolRec' ▸ hCfgOk.2.2 ▸ inv.poolLive.capLeTerminal⟩,
      uniquePool := fun k hLk => by
        by_cases hkp : k = cfg.poolKey
        · exact hkp
        · have hkc : k ≠ chkKey := fun h => absurd ((h ▸ (live_pool_hdr hLk).2).symm.trans hChkSz') (by decide)
          exact inv.uniquePool k ((hClean k hkp hkc).1 hLk),
      chks :=
        { nodup := inv.chks.nodup,
          sound := fun k hk => by
            by_cases hkc : k = chkKey
            · exact hkc ▸ hChkLive'
            · exact ((hClean k (hChkNePool k (inv.chks.sound k hk)) hkc).2.2 (inv.chks.sound k hk)).1,
          complete := fun k hLk => by
            by_cases hkc : k = chkKey
            · exact hkc ▸ hMem
            · exact inv.chks.complete k ((hClean k (chk_ne_of_size hLk hPoolSz') hkc).2.1 hLk) },
      noEarlyClaim := fun hLt => by
        rw [hSlot, hCfgOk.2.1] at hLt
        omega,
      scoreSumBound := by
        have hBnd := inv.scoreSumBound
        unfold unclaimedScoreSum at hBnd ⊢
        simp only [List.sum_cons]
        rw [hPoolRec']
        dsimp only
        omega,
      liveClaimedLe := by
        have hCL := inv.liveClaimedLe
        unfold liveClaimedScoreSum at hCL ⊢
        simp only [List.sum_cons]
        omega,
      mintedEq := by
        rw [hPoolRec', u64_add_toNat_noWrap hAddFit, inv.mintedEq, hPayNat]
        simp only [claimedPayoutSum, List.map_cons, List.sum_cons]
        omega }

theorem op3_otherPool_step {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} {poolKey chkKey : Pubkey} {payout : UInt64} (inv : IncPoolLedgerInv cfg keys cs c)
    (hSlot : c'.slot = c.slot) (hPoolNe : poolKey ≠ cfg.poolKey)
    (hPoolOwn : (c.acctOrEmpty poolKey).owner = cfg.incProg)
    (hPoolSz : (c.acctOrEmpty poolKey).data.size = 104 ∧ (c'.acctOrEmpty poolKey).data.size = 104)
    (hChkSz : (c.acctOrEmpty chkKey).data.size = 160 ∧ (c'.acctOrEmpty chkKey).data.size = 160)
    (hPMag : (poolRecord c poolKey).magic = INC_POOL_MAGIC)
    (hPoolRec' : poolRecord c' poolKey =
      { poolRecord c poolKey with totalMinted := (poolRecord c poolKey).totalMinted + payout })
    (hChkNotLive : ¬ isLiveChkFor cfg c chkKey ∧ ¬ isLiveChkFor cfg c' chkKey)
    (hCfgOk : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (hOwnPres : ∀ k, (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hCleanInc : ∀ k, k ≠ poolKey → k ≠ chkKey → (c.acctOrEmpty k).owner = cfg.incProg →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg keys cs c' := by
  have hClean := fun k => clean_live (k := k) hOwnPres hCleanInc
  have hPoolClean := hCleanInc cfg.poolKey (Ne.symm hPoolNe)
    (fun h => absurd (hChkSz.1.symm.trans (h ▸ inv.poolLive.size)) (by decide)) inv.poolLive.ownerProg
  refine inv_of_unchanged_incProg inv (Nat.le_of_eq (congrArg UInt64.toNat hSlot.symm)) hCfgOk
    ⟨hPoolClean.1 inv.poolLive.exists_, hPoolClean.2.1, hPoolClean.2.2⟩ (fun k hLk => ?_)
    (fun k => ⟨fun hLk => ?_, fun hLk => ?_⟩) (fun k hk => ?_)
  · by_cases hkp : k = poolKey
    · rw [hkp] at hLk ⊢
      exact isLivePoolFor_of_rec (isSome_of_data_sz_pos (by omega)) hPoolOwn hPoolSz.1 hPMag
        ((congrArg EpochPool.cfg hPoolRec').symm.trans hLk.2.1)
        ((congrArg EpochPool.target hPoolRec').symm.trans hLk.2.2.1)
        ((congrArg EpochPool.epoch hPoolRec').symm.trans hLk.2.2.2)
    · have hkc : k ≠ chkKey := fun h => absurd ((h ▸ (live_pool_hdr hLk).2).symm.trans hChkSz.2) (by decide)
      exact (hClean k hkp hkc).1 hLk
  · exact (hClean k (chk_ne_of_size hLk hPoolSz.2) fun h => hChkNotLive.2 (h ▸ hLk)).2.1 hLk
  · exact ((hClean k (chk_ne_of_size hLk hPoolSz.1) fun h => hChkNotLive.1 (h ▸ hLk)).2.2 hLk).1
  · have hLk := inv.chks.sound k hk
    exact ((hClean k (chk_ne_of_size hLk hPoolSz.1) fun h => hChkNotLive.1 (h ▸ hLk)).2.2 hLk).2

end Percolator.Verify.AbstractIncClaimOp3Step

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp3Step."
