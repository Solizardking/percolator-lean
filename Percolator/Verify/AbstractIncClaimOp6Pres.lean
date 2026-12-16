import Percolator.Verify.AbstractIncClaimOp7Pres

/-!
# Invariant Preservation for Op 6 (`CloseReceiptCheckpoint`)

Proves `op6_closeCheckpoint_preserves_inv`: any successful compiled execution of
`handleCloseReceiptCheckpoint` overwrites `chk` (slot 1, 160B, writable) with `DEAD_MAGIC`
and mutates only lamports of `chk` and `owner`/`dest`, so removing `chk.key` from `keys`
preserves `IncPoolLedgerInv cfg (keys.erase chkKey) cs`.
-/

namespace Percolator.Verify.AbstractIncClaimOp6Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractIncClaimMath
open Percolator.Verify.AbstractIncClaimLayout Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractIncClaimOp5Pres
open Percolator.Verify.AbstractIncClaimOp4Aux Percolator.Verify.AbstractIncClaimCfgFrame
open Percolator.Verify.AbstractIncClaimOp7Pres

private theorem closeChk_write_frame {s sPost : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseReceiptCheckpoint ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr chkA ownA dstA tA sPre,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok ownA s ∧
      AccountView.nextCursor ownA s = .ok dstA s ∧
      n ≥ 4 ∧ s.mem chkA = ABI.nonDupMarker ∧
      s.readU8 (chkA + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (chkA + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      (tA = dstA ∨ tA = ownA) ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (chkA.toNat + 88 + 160 < 2 ^ 64 → ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr chkA) 160 x → sPre.mem x = s.mem x) ∧
      drainClosedAccount chkA tA sPre = .ok () sPost := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleCloseReceiptCheckpoint resolveDrainDest claimOpenSlot
    GovernanceModule.checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  all_goals
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, _, hparse, hcursor, hcursor_1, hcursor_2,
      hreq, hreq_5, hreq_10, hreq_7, ?_, Nat.le_trans hframe.spLe hHi,
      fun hChkHi x hx hNC => hframe.mem x fun bad => ?_, hOk⟩
    · first
      | exact Or.inl rfl
      | exact Or.inr rfl
    · have hPD : (AccountView.dataPtr chk).toNat = chk.toNat + 88 := dataPtr_toNat_of_lt (by omega)
      rcases bad with low | (w | w)
      · omega
      all_goals exact wspan_sub0 (sz := 160) (by omega) (by decide) hNC w

theorem op6_closeCheckpoint_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ keys', IncPoolLedgerInv cfg keys' cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 41 ≤ s0.stackSp.toNat := show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, chkA, ownA, dstA, tA, sPre, hp, hC1, hC2, hC3, hnGe, hMk1, hW1, hL1,
    hT, hSpP, hPre, hDr⟩ := closeChk_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen4 : 4 ≤ metas.length := AbstractGovOpTailA.metas_len_ge hB hn hnGe (by decide)
  have ⟨h0lt, h1lt, h2lt, h3lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length :=
    ⟨by omega, by omega, by omega, by omega⟩
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  have ha1 : chkA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt (ha0' ▸ hC1)
  have ha2 : ownA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt (ha1 ▸ hC2)
  have ha3 : dstA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt (ha2 ▸ hC3)
  subst ha0' ha1 ha2 ha3
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 160 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h1lt hnd1 hL1
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < metas.length ∧ tA = incSlotOf c metas sg t :=
    hT.elim (fun h => ⟨3, h3lt, h⟩) (fun h => ⟨2, h2lt, h⟩)
  obtain ⟨hDead, hSzP, hClean⟩ := drainClosed_commit hB h1lt ht hnd1 hL1 (hPre (by omega)) hSpP hDr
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
    have hSzPost : (c'.acctOrEmpty chkKey).data.size = 160 := hSzP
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
          have h160 : (c'.acctOrEmpty chkKey).data.size = 160 := hSzP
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

end Percolator.Verify.AbstractIncClaimOp6Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp6Pres."
