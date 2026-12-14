import Percolator.Verify.TypedIncClaimOp2Aux

/-!
# Chain-Level Invariant Step Lemmas for Op 2 (`SubmitReceipt`)

Provides `pool_other_fields_eq`, `slot_key_disj_data`, `op2_samePool_step`, and
`op2_otherPool_step` for cleanly splitting same-pool and cross-pool receipt submissions.
-/

namespace Percolator.Verify.TypedIncClaimOp2Step

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame Percolator.Verify.TypedIncClaimOp2Bridge
open Percolator.Verify.TypedIncClaimOp2Aux

theorem op2_samePool_step {cfg : IncPoolCfg} {keys : List Pubkey} {c c' : Chain}
    {chkKey : Pubkey} (inv : IncPoolLedgerInv cfg keys [] c)
    (hCfgOk : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (hPoolLive' : IncPoolLive cfg c') (hUniqPool' : ∀ k, isLivePoolFor cfg c' k → k = cfg.poolKey)
    (hChkLive' : isLiveChkFor cfg c' chkKey)
    (hTotLe : (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c' cfg.poolKey).totalScore.toNat)
    (hMinted0 : (poolRecord c' cfg.poolKey).totalMinted.toNat = 0)
    (hClPost0 : (chkRecord c' chkKey).hasClaimed = 0)
    (hScoreOld : isLiveChkFor cfg c chkKey → (chkRecord c' chkKey).epochScore.toNat =
      (chkRecord c chkKey).epochScore.toNat +
      ((poolRecord c' cfg.poolKey).totalScore.toNat - (poolRecord c cfg.poolKey).totalScore.toNat))
    (hScoreNew : ¬ isLiveChkFor cfg c chkKey → (chkRecord c' chkKey).epochScore.toNat =
      (poolRecord c' cfg.poolKey).totalScore.toNat - (poolRecord c cfg.poolKey).totalScore.toNat)
    (hUnclPre : isLiveChkFor cfg c chkKey → (chkRecord c chkKey).hasClaimed = 0)
    (hOtherClean : ∀ k, k ≠ cfg.poolKey → k ≠ chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    ∃ keys', IncPoolLedgerInv cfg keys' [] c' := by
  have hClaimedZero : ∀ k, k ∈ keys → claimedScoreOf c k = 0 := fun k hk => by
    have hLe := le_sumMap_of_mem (f := claimedScoreOf c) hk
    have h0 := inv.liveClaimedLe
    unfold liveClaimedScoreSum at h0
    simp only [List.sum_nil] at h0
    omega
  have hChkNePool : ∀ k, isLiveChkFor cfg c k → k ≠ cfg.poolKey := fun k hLk h => by
    obtain ⟨a, ha, -, hSzA, -⟩ := hLk
    have h104 : (c.acctOrEmpty cfg.poolKey).data.size = 104 := inv.poolLive.size
    have h160 : (c.acctOrEmpty cfg.poolKey).data.size = ReceiptCheckpoint.size.toNat := by
      have ha' : c.accts cfg.poolKey = some a := h ▸ ha
      simpa [Chain.acctOrEmpty, ha'] using hSzA
    have hR : ReceiptCheckpoint.size.toNat = 160 := rfl
    omega
  have hChkNePool' : ∀ k, isLiveChkFor cfg c' k → k ≠ cfg.poolKey := fun k hLk h => by
    obtain ⟨a, ha, -, hSzA, -⟩ := hLk
    have h104 : (c'.acctOrEmpty cfg.poolKey).data.size = 104 := hPoolLive'.size
    have h160 : (c'.acctOrEmpty cfg.poolKey).data.size = ReceiptCheckpoint.size.toNat := by
      have ha' : c'.accts cfg.poolKey = some a := h ▸ ha
      simpa [Chain.acctOrEmpty, ha'] using hSzA
    have hR : ReceiptCheckpoint.size.toNat = 160 := rfl
    omega
  by_cases hMem : chkKey ∈ keys
  · have hLivePre := inv.chks.sound chkKey hMem
    have hUncl0 := hUnclPre hLivePre
    have hScEq : unclaimedScoreOf c' chkKey = unclaimedScoreOf c chkKey +
        ((poolRecord c' cfg.poolKey).totalScore.toNat - (poolRecord c cfg.poolKey).totalScore.toNat) := by
      unfold unclaimedScoreOf
      simp only [hClPost0, hUncl0, ↓reduceIte]
      exact hScoreOld hLivePre
    have hRep := sumMap_replace (f := unclaimedScoreOf c) (g := unclaimedScoreOf c') inv.chks.nodup hMem
      fun x hx hne => by
        unfold unclaimedScoreOf chkRecord
        rw [(hOtherClean x (hChkNePool x (inv.chks.sound x hx)) hne).2.2]
    have hClSum0 : liveClaimedScoreSum c' keys = 0 := by
      unfold liveClaimedScoreSum
      have hCong := sumMap_congr (keys := keys) (g := claimedScoreOf c') (f := fun _ => 0) fun x hx => by
        by_cases hxC : x = chkKey
        · subst hxC
          unfold claimedScoreOf
          simp only [hClPost0, ↓reduceIte]
        · have hEqC : claimedScoreOf c' x = claimedScoreOf c x := by
            unfold claimedScoreOf chkRecord
            rw [(hOtherClean x (hChkNePool x (inv.chks.sound x hx)) hxC).2.2]
          exact hEqC.trans (hClaimedZero x hx)
      rw [hCong]
      exact Nat.eq_zero_of_le_zero (by
        have : ∀ l : List Pubkey, (l.map fun _ => (0 : Nat)).sum = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        rw [this]
        exact Nat.le_refl _)
    refine ⟨keys,
      { cfgLive := hCfgOk.1, poolLive := hPoolLive', uniquePool := hUniqPool',
        chks :=
          { nodup := inv.chks.nodup,
            sound := fun k hk => by
              by_cases hkc : k = chkKey
              · exact hkc ▸ hChkLive'
              · have hS := hOtherClean k (hChkNePool k (inv.chks.sound k hk)) hkc
                exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k hk),
            complete := fun k hLk => by
              by_cases hkc : k = chkKey
              · exact hkc ▸ hMem
              · have hS := hOtherClean k (hChkNePool' k hLk) hkc
                exact inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk) },
        noEarlyClaim := fun _ => rfl,
        scoreSumBound := by
          have hBnd := inv.scoreSumBound
          unfold unclaimedScoreSum at hBnd ⊢
          simp at hBnd ⊢
          omega,
        liveClaimedLe := by
          rw [hClSum0]
          exact Nat.le_refl _,
        mintedEq := hMinted0 }⟩
  · have hNotLivePre : ¬ isLiveChkFor cfg c chkKey := fun h => hMem (inv.chks.complete chkKey h)
    have hScNew : unclaimedScoreOf c' chkKey =
        (poolRecord c' cfg.poolKey).totalScore.toNat - (poolRecord c cfg.poolKey).totalScore.toNat := by
      unfold unclaimedScoreOf
      simp only [hClPost0, ↓reduceIte]
      exact hScoreNew hNotLivePre
    have hRestEq : unclaimedScoreSum c' keys = unclaimedScoreSum c keys := by
      unfold unclaimedScoreSum
      exact sumMap_congr fun x hx => by
        have hne : x ≠ chkKey := fun h => hMem (h ▸ hx)
        unfold unclaimedScoreOf chkRecord
        rw [(hOtherClean x (hChkNePool x (inv.chks.sound x hx)) hne).2.2]
    have hClSum0 : liveClaimedScoreSum c' (chkKey :: keys) = 0 := by
      unfold liveClaimedScoreSum
      simp only [List.map_cons, List.sum_cons]
      have hC0 : claimedScoreOf c' chkKey = 0 := by
        unfold claimedScoreOf
        simp only [hClPost0, ↓reduceIte]
      have hCong := sumMap_congr (keys := keys) (g := claimedScoreOf c') (f := fun _ => 0) fun x hx => by
        have hne : x ≠ chkKey := fun h => hMem (h ▸ hx)
        have hEqC : claimedScoreOf c' x = claimedScoreOf c x := by
          unfold claimedScoreOf chkRecord
          rw [(hOtherClean x (hChkNePool x (inv.chks.sound x hx)) hne).2.2]
        exact hEqC.trans (hClaimedZero x hx)
      rw [hC0, Nat.zero_add, hCong]
      have : ∀ l : List Pubkey, (l.map fun _ => (0 : Nat)).sum = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      exact this keys
    refine ⟨chkKey :: keys,
      { cfgLive := hCfgOk.1, poolLive := hPoolLive', uniquePool := hUniqPool',
        chks :=
          { nodup := List.nodup_cons.mpr ⟨hMem, inv.chks.nodup⟩,
            sound := fun k hk => by
              rcases List.mem_cons.mp hk with rfl | hkm
              · exact hChkLive'
              · have hne : k ≠ chkKey := fun h => hMem (h ▸ hkm)
                have hS := hOtherClean k (hChkNePool k (inv.chks.sound k hkm)) hne
                exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr (inv.chks.sound k hkm),
            complete := fun k hLk => by
              by_cases hkc : k = chkKey
              · exact List.mem_cons.mpr (Or.inl hkc)
              · have hS := hOtherClean k (hChkNePool' k hLk) hkc
                exact List.mem_cons.mpr (Or.inr (inv.chks.complete k
                  ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk))) },
        noEarlyClaim := fun _ => rfl,
        scoreSumBound := by
          have hBnd := inv.scoreSumBound
          unfold unclaimedScoreSum at hBnd hRestEq ⊢
          simp only [List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero] at hBnd ⊢
          omega,
        liveClaimedLe := by
          rw [hClSum0]
          exact Nat.le_refl _,
        mintedEq := hMinted0 }⟩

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
  have hPoolEqR : poolRecord c' cfg.poolKey = poolRecord c cfg.poolKey := by
    unfold poolRecord
    rw [hPoolClean.2.2]
  have hOtherClean : ∀ k, k ∈ keys.erase chkKey →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hk => by
    obtain ⟨hMem, hnc⟩ := (mem_erase_iff_of_nodup inv.chks.nodup).mp hk
    have hnp : k ≠ poolKey := fun h => by
      obtain ⟨a, ha, -, hSzA, -⟩ := inv.chks.sound k hMem
      have h160 : (c.acctOrEmpty poolKey).data.size = ReceiptCheckpoint.size.toNat := by
        have ha' : c.accts poolKey = some a := h ▸ ha
        simpa [Chain.acctOrEmpty, ha'] using hSzA
      have hR : ReceiptCheckpoint.size.toNat = 160 := rfl
      omega
    exact hClean k hnp hnc
  have hEraseLe : ∀ f : Pubkey → Nat, ((keys.erase chkKey).map f).sum ≤ (keys.map f).sum := fun f => by
    by_cases hMem : chkKey ∈ keys
    · have := sumMap_erase_add (f := f) inv.chks.nodup hMem
      omega
    · rw [List.erase_of_not_mem hMem]
      exact Nat.le_refl _
  have hUnclLe : unclaimedScoreSum c' (keys.erase chkKey) ≤ unclaimedScoreSum c keys := by
    unfold unclaimedScoreSum
    have hEq := sumMap_congr (keys := keys.erase chkKey)
      (g := unclaimedScoreOf c') (f := unclaimedScoreOf c) fun k hk => by
      unfold unclaimedScoreOf chkRecord
      rw [(hOtherClean k hk).2.2]
    rw [hEq]
    exact hEraseLe (unclaimedScoreOf c)
  have hClLe : liveClaimedScoreSum c' (keys.erase chkKey) ≤ liveClaimedScoreSum c keys := by
    unfold liveClaimedScoreSum
    have hEq := sumMap_congr (keys := keys.erase chkKey) (g := claimedScoreOf c') (f := claimedScoreOf c) fun k hk => by
      unfold claimedScoreOf chkRecord
      rw [(hOtherClean k hk).2.2]
    rw [hEq]
    exact hEraseLe (claimedScoreOf c)
  exact
    { cfgLive := hCfgOk.1,
      poolLive := ⟨hPoolClean.1 inv.poolLive.exists_, hPoolClean.2.1.trans inv.poolLive.ownerProg,
        (congrArg ByteArray.size hPoolClean.2.2).trans inv.poolLive.size, hPoolEqR ▸ inv.poolLive.magic,
        hPoolEqR ▸ inv.poolLive.cfgMatch, hPoolEqR ▸ inv.poolLive.targetMatch,
        hPoolEqR ▸ inv.poolLive.epochMatch, hPoolEqR ▸ hCfgOk.2.2 ▸ inv.poolLive.capLeTerminal⟩,
      uniquePool := hUniqPool',
      chks :=
        { nodup := nodup_erase inv.chks.nodup chkKey,
          sound := fun k hk => by
            have hS := hOtherClean k hk
            exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr
              (inv.chks.sound k ((mem_erase_iff_of_nodup inv.chks.nodup).mp hk).1),
          complete := fun k hLk => by
            have hnc : k ≠ chkKey := fun h => hChkNotLive' (h ▸ hLk)
            have hnp : k ≠ poolKey := fun h => by
              obtain ⟨a, ha, -, hSzA, -⟩ := hLk
              have h160 : (c'.acctOrEmpty poolKey).data.size = ReceiptCheckpoint.size.toNat := by
                have ha' : c'.accts poolKey = some a := h ▸ ha
                simpa [Chain.acctOrEmpty, ha'] using hSzA
              have hR : ReceiptCheckpoint.size.toNat = 160 := rfl
              omega
            have hS := hClean k hnp hnc
            exact (mem_erase_iff_of_nodup inv.chks.nodup).mpr
              ⟨inv.chks.complete k ((isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk), hnc⟩ },
      noEarlyClaim := fun hLt => inv.noEarlyClaim (hSlot ▸ hCfgOk.2.1 ▸ hLt),
      scoreSumBound := by
        have hBnd := inv.scoreSumBound
        rw [hPoolEqR]
        omega,
      liveClaimedLe := Nat.le_trans hClLe inv.liveClaimedLe,
      mintedEq := hPoolEqR ▸ inv.mintedEq }

end Percolator.Verify.TypedIncClaimOp2Step

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp2Step."
