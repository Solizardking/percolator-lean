import Percolator.Verify.TypedIncClaimOp3Aux

/-!
# Chain-Level Invariant Step Lemmas for Op 3 (`ClaimEpoch`)

Provides `acct_hdr_all`, `op3_samePool_step`, and `op3_otherPool_step`.
-/

namespace Percolator.Verify.TypedIncClaimOp3Step

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame Percolator.Verify.TypedIncClaimOp2Bridge
open Percolator.Verify.TypedIncClaimCpiBack Percolator.Verify.TypedIncClaimOp3Aux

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
  have hChkNePool : ∀ k, isLiveChkFor cfg c k → k ≠ cfg.poolKey := fun k hLk h => by
    obtain ⟨a, ha, -, hSzA, -⟩ := hLk
    have h104 : (c.acctOrEmpty cfg.poolKey).data.size = 104 := inv.poolLive.size
    have h160 : (c.acctOrEmpty cfg.poolKey).data.size = ReceiptCheckpoint.size.toNat := by
      have ha' : c.accts cfg.poolKey = some a := h ▸ ha
      simpa [Chain.acctOrEmpty, ha'] using hSzA
    have : ReceiptCheckpoint.size.toNat = 160 := rfl
    omega
  have hPoolLive' : IncPoolLive cfg c' :=
    ⟨hPoolEx', hPoolOwn', hPoolSz',
      by rw [hPoolRec']
         exact inv.poolLive.magic,
      by rw [hPoolRec']
         exact inv.poolLive.cfgMatch,
      by rw [hPoolRec']
         exact inv.poolLive.targetMatch,
      by rw [hPoolRec']
         exact inv.poolLive.epochMatch,
      by rw [hPoolRec', hCfgOk.2.2]
         exact inv.poolLive.capLeTerminal⟩
  have hChkLive' : isLiveChkFor cfg c' chkKey := by
    obtain ⟨a0, ha0, -, -, hM0, hC0, hT0, hE0⟩ := hChkLivePre
    have hEq0 : chkRecord c chkKey = ReceiptCheckpoint.readBytes a0.data := by
      unfold chkRecord
      simp [Chain.acctOrEmpty, ha0]
    exact isLiveChkFor_of_rec hChkEx' hChkOwn' hChkSz'
      (by rw [hChkRec', hEq0]
          exact hM0)
      (by rw [hChkRec', hEq0]
          exact hC0)
      (by rw [hChkRec', hEq0]
          exact hT0)
      (by rw [hChkRec', hEq0]
          exact hE0)
  have hOwnOfChk : ∀ k, isLiveChkFor cfg c k → (c.acctOrEmpty k).owner = cfg.incProg := fun k ⟨a, ha, ho, _⟩ => by
    simpa [Chain.acctOrEmpty, ha] using ho
  have hUnclRep := sumMap_replace (f := unclaimedScoreOf c) (g := unclaimedScoreOf c') inv.chks.nodup hMem
    fun x hx hne => by
      have hS := hCleanInc x (hChkNePool x (inv.chks.sound x hx)) hne (hOwnOfChk x (inv.chks.sound x hx))
      unfold unclaimedScoreOf chkRecord
      rw [hS.2.2]
  have hClRep := sumMap_replace (f := claimedScoreOf c) (g := claimedScoreOf c') inv.chks.nodup hMem
    fun x hx hne => by
      have hS := hCleanInc x (hChkNePool x (inv.chks.sound x hx)) hne (hOwnOfChk x (inv.chks.sound x hx))
      unfold claimedScoreOf chkRecord
      rw [hS.2.2]
  have hU0 : unclaimedScoreOf c chkKey = (chkRecord c chkKey).epochScore.toNat := by
    unfold unclaimedScoreOf
    simp [hUnclPre]
  have hU1 : unclaimedScoreOf c' chkKey = 0 := by
    unfold unclaimedScoreOf
    rw [hChkRec']
    simp
  have hC0 : claimedScoreOf c chkKey = 0 := by
    unfold claimedScoreOf
    simp [hUnclPre]
  have hC1 : claimedScoreOf c' chkKey = (chkRecord c chkKey).epochScore.toNat := by
    unfold claimedScoreOf
    rw [hChkRec']
    simp
  exact
    { cfgLive := hCfgOk.1,
      poolLive := hPoolLive',
      uniquePool := fun k hLk => by
        by_cases hkp : k = cfg.poolKey
        · exact hkp
        · have hkc : k ≠ chkKey := fun h => by
            obtain ⟨a, ha, -, hSzA, -⟩ := hLk.1
            have h104 : (c'.acctOrEmpty chkKey).data.size = EpochPool.size.toNat := by
              have ha' : c'.accts chkKey = some a := h ▸ ha
              simpa [Chain.acctOrEmpty, ha'] using hSzA
            have : EpochPool.size.toNat = 104 := rfl
            omega
          have hOwnK : (c.acctOrEmpty k).owner = cfg.incProg := by
            obtain ⟨a, ha, hOwnA, -⟩ := hLk.1
            exact (hOwnPres k).symm.trans (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
          have hS := hCleanInc k hkp hkc hOwnK
          exact inv.uniquePool k ((isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk),
      chks :=
        { nodup := inv.chks.nodup,
          sound := fun k hk => by
            by_cases hkc : k = chkKey
            · exact hkc ▸ hChkLive'
            · have hS := hCleanInc k (hChkNePool k (inv.chks.sound k hk)) hkc (hOwnOfChk k (inv.chks.sound k hk))
              exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k hk),
          complete := fun k hLk => by
            by_cases hkc : k = chkKey
            · exact hkc ▸ hMem
            · have hkp : k ≠ cfg.poolKey := fun h => by
                obtain ⟨a, ha, -, hSzA, -⟩ := hLk
                have h160 : (c'.acctOrEmpty cfg.poolKey).data.size = ReceiptCheckpoint.size.toNat := by
                  have ha' : c'.accts cfg.poolKey = some a := h ▸ ha
                  simpa [Chain.acctOrEmpty, ha'] using hSzA
                have : ReceiptCheckpoint.size.toNat = 160 := rfl
                omega
              have hOwnK : (c.acctOrEmpty k).owner = cfg.incProg := by
                obtain ⟨a, ha, hOwnA, -⟩ := hLk
                exact (hOwnPres k).symm.trans (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
              have hS := hCleanInc k hkp hkc hOwnK
              exact inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk) },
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
        rw [hPoolRec']
        dsimp only
        rw [u64_add_toNat_noWrap hAddFit, inv.mintedEq, hPayNat]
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
  have hPoolClean := hCleanInc cfg.poolKey (Ne.symm hPoolNe)
    (fun h => absurd (hChkSz.1.symm.trans (h ▸ inv.poolLive.size)) (by decide)) inv.poolLive.ownerProg
  have hPoolEqR : poolRecord c' cfg.poolKey = poolRecord c cfg.poolKey := by
    unfold poolRecord
    rw [hPoolClean.2.2]
  have hKeyClean : ∀ k, k ∈ keys →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hk => by
    have hLk := inv.chks.sound k hk
    have hnc : k ≠ chkKey := fun h => hChkNotLive.1 (h ▸ hLk)
    have hnp : k ≠ poolKey := fun h => by
      obtain ⟨a, ha, -, hSzA, -⟩ := hLk
      have h160 : (c.acctOrEmpty poolKey).data.size = ReceiptCheckpoint.size.toNat := by
        have ha' : c.accts poolKey = some a := h ▸ ha
        simpa [Chain.acctOrEmpty, ha'] using hSzA
      have : ReceiptCheckpoint.size.toNat = 160 := rfl
      omega
    obtain ⟨a, ha, hOwnA, -⟩ := hLk
    exact hCleanInc k hnp hnc (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
  exact
    { cfgLive := hCfgOk.1,
      poolLive := ⟨hPoolClean.1 inv.poolLive.exists_, hPoolClean.2.1.trans inv.poolLive.ownerProg,
        (congrArg ByteArray.size hPoolClean.2.2).trans inv.poolLive.size, hPoolEqR ▸ inv.poolLive.magic,
        hPoolEqR ▸ inv.poolLive.cfgMatch, hPoolEqR ▸ inv.poolLive.targetMatch,
        hPoolEqR ▸ inv.poolLive.epochMatch, hPoolEqR ▸ hCfgOk.2.2 ▸ inv.poolLive.capLeTerminal⟩,
      uniquePool := fun k hLk => by
        by_cases hkp : k = poolKey
        · rw [hkp] at hLk ⊢
          obtain ⟨⟨-, -, -, -, -⟩, hc', ht', he'⟩ := hLk
          exact inv.uniquePool poolKey (isLivePoolFor_of_rec (isSome_of_data_sz_pos (by omega)) hPoolOwn hPoolSz.1
            hPMag (by rw [hPoolRec'] at hc'
                      exact hc')
            (by rw [hPoolRec'] at ht'
                exact ht')
            (by rw [hPoolRec'] at he'
                exact he'))
        · have hkc : k ≠ chkKey := fun h => by
            obtain ⟨a, ha, -, hSzA, -⟩ := hLk.1
            have h104 : (c'.acctOrEmpty chkKey).data.size = EpochPool.size.toNat := by
              have ha' : c'.accts chkKey = some a := h ▸ ha
              simpa [Chain.acctOrEmpty, ha'] using hSzA
            have : EpochPool.size.toNat = 104 := rfl
            omega
          obtain ⟨a, ha, hOwnA, -⟩ := hLk.1
          have hOwnK : (c.acctOrEmpty k).owner = cfg.incProg :=
            (hOwnPres k).symm.trans (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
          have hS := hCleanInc k hkp hkc hOwnK
          exact inv.uniquePool k ((isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk),
      chks :=
        { nodup := inv.chks.nodup,
          sound := fun k hk => by
            have hS := hKeyClean k hk
            exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k hk),
          complete := fun k hLk => by
            have hnc : k ≠ chkKey := fun h => hChkNotLive.2 (h ▸ hLk)
            have hnp : k ≠ poolKey := fun h => by
              obtain ⟨a, ha, -, hSzA, -⟩ := hLk
              have h160 : (c'.acctOrEmpty poolKey).data.size = ReceiptCheckpoint.size.toNat := by
                have ha' : c'.accts poolKey = some a := h ▸ ha
                simpa [Chain.acctOrEmpty, ha'] using hSzA
              have : ReceiptCheckpoint.size.toNat = 160 := rfl
              omega
            have ⟨a, ha, hOwnA, _⟩ := hLk
            have hOwnK : (c.acctOrEmpty k).owner = cfg.incProg :=
              (hOwnPres k).symm.trans (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
            have hS := hCleanInc k hnp hnc hOwnK
            exact inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk) },
      noEarlyClaim := fun hLt => inv.noEarlyClaim (hSlot ▸ hCfgOk.2.1 ▸ hLt),
      scoreSumBound := by
        have hBnd := inv.scoreSumBound
        rw [hPoolEqR]
        have hEq : unclaimedScoreSum c' keys = unclaimedScoreSum c keys := sumMap_congr fun k hk => by
          unfold unclaimedScoreOf chkRecord
          rw [(hKeyClean k hk).2.2]
        omega,
      liveClaimedLe := by
        have hEq : liveClaimedScoreSum c' keys = liveClaimedScoreSum c keys := sumMap_congr fun k hk => by
          unfold claimedScoreOf chkRecord
          rw [(hKeyClean k hk).2.2]
        rw [hEq]
        exact inv.liveClaimedLe,
      mintedEq := hPoolEqR ▸ inv.mintedEq }

end Percolator.Verify.TypedIncClaimOp3Step

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp3Step."
