import Percolator.Verify.TypedIncStepC3P

/-! # Incentives Safety Step for Op `3` (`ClaimEpoch`) Over Authentic SPL `MintTo` CPI -/

namespace Percolator.Verify.TypedIncStepC3

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.TypedIncStepC1H
open Percolator.Verify.TypedIncMintCpiH Percolator.Verify.TypedIncStepC3A
open Percolator.Verify.TypedIncStepC3H Percolator.Verify.TypedIncStepC3P

theorem op3_claimEpoch_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.incAuthKey ∉ sg)
    (hUniq : metas[0]?.map TxAccMeta.key ≠ some cfg.cfgKey →
      PdaTargetSeedUnique cfg.incAuthKey
        (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg))
    (hOk : handleClaimEpoch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    IncPoolsSafe cfg c' ∧
    ((splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
        ∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∨
      (∃ (poolKey : Pubkey) (payout : Nat),
        IncPoolLive cfg poolKey c ∧
        (incPoolRecord c poolKey).totalMinted.toNat + payout ≤
          (incPoolRecord c poolKey).epochMintCap.toNat ∧
        (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout ∧
        livePoolMinted cfg c' poolKey = livePoolMinted cfg c poolKey + payout ∧
        ∀ k, k ≠ poolKey → livePoolMinted cfg c' k = livePoolMinted cfg c k)) ∧
    (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c → ownerKey ∉ sg →
      (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
    IncPoolFrozen cfg c c' := by
  obtain ⟨hLen8, payout, bump, mid, hnd0, hnd1, hnd2, hnd4, hnd5, hnd6, hOwn0, hSz0, hBump, hCfgMint,
    hOwn1, hSz1, hPoolMag, hPoolCfg, hAddLe, hAddNW, hMidMinted, hSz2, hChkOwn, hSig3, hW1, hW4,
    hOwn4Pre, hSz4, hSz5, hLenMP, hLenDP, hOwnMP, hAuth4Pre, hNoOv4, hSup4, hPdaCond, hFrMid, hFrCpi⟩ :=
    claim_cpi_bundle (cfg := cfg) hB hOk
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hInfo1.2.1
    have : EpochPool.size.toNat = 104 := rfl
    unfold slotOf
    omega
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hInfo2.2.1
    have : ReceiptCheckpoint.size.toNat = 160 := rfl
    unfold slotOf
    omega
  have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k → (metas[2]'h2lt).key ≠ k →
      (metas[4]'h4lt).key ≠ k → (metas[5]'h5lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k h2k h4k h5k =>
    commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have h1j : 1 ≠ j := fun e => h1k (e ▸ hkj)
      have h2j : 2 ≠ j := fun e => h2k (e ▸ hkj)
      have h4j : 4 ≠ j := fun e => h4k (e ▸ hkj)
      have h5j : 5 ≠ j := fun e => h5k (e ▸ hkj)
      have hx' : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := hkj ▸ hx
      have hLoJ := (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
      have hGeA : ACC_MEM_LO.toNat ≤ x.toNat := by
        have := hx'.1
        unfold slotOf at this
        omega
      have hCpiEq : sPost.mem x = mid.mem x :=
        hFrCpi x hGeA (splMintToFootprint_disj_slot (pid := cfg.incProg) (h4lt := h4lt) (h5lt := h5lt)
          hB hj hnd4 hnd5 hndj h4j h5j (slotBody_sub_inSlotFull hx'))
      refine hCpiEq.trans (slotBody_eq_of_frame hB hj hndj hFrMid (fun y hy hW => ?_) x hx')
      rcases hW with hW2 | hW1
      · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt hj
          h2j hnd2 hndj hSz2 hy
          (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
      · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt hj h1j hnd1 hndj hSz1 hy
          (field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1)
  have hCfg' := hSameOf cfg.cfgKey
    (fun e => absurd ((e ▸ hSz1).symm.trans hC.cfgSize) (by decide))
    (fun e => absurd ((e ▸ hSz2).symm.trans hC.cfgSize) (by decide))
    (fun e => absurd ((e ▸ hSz4).symm.trans hC.cfgSize) (by decide))
    (fun e => absurd ((e ▸ hSz5).symm.trans hC.cfgSize) (by decide))
  have hSz2Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data.size = 160 := by
    rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold Chain.acctOrEmpty
      rw [hEq]
      exact hSz2
    · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
      subst hj2
      have hHdr := read_slot_owner_len_of_data_frame hB h2lt hnd2 hFrMid fun x hx1 hx2 hW => by
        rcases hW with hW2 | hW1
        · exact dataSpan_disj_slotHdr (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt
            h2lt hnd2 hnd2 hSz2 hx1 hx2
            (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
        · exact dataSpan_disj_slotHdr (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt h2lt hnd1 hnd2 hSz1 hx1 hx2
            (field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1)
      have hLo2 := hInfo2.1
      have hHi2' := hInfo2.2.1
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLenEq : sPost.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) =
          mid.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by
          unfold slotOf
          rw [u64_add_toNat_noWrap (by omega), h80]
          omega) fun x hx =>
          hFrCpi x (by
            unfold inSpan slotOf at hx
            rw [u64_add_toNat_noWrap (by omega), h80] at hx
            omega) (splMintToFootprint_disj_slot (pid := cfg.incProg) (h4lt := h4lt) (h5lt := h5lt)
              hB h2lt hnd4 hnd5 hnd2 (by decide) (by decide)
              ⟨by
                unfold inSpan at hx
                unfold slotOf at hx ⊢
                rw [u64_add_toNat_noWrap (by omega), h80] at hx
                omega, by
                unfold inSpan at hx
                unfold slotOf at hx ⊢
                rw [u64_add_toNat_noWrap (by omega), h80, h8] at hx
                omega⟩)
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hLenEq, hHdr.2, hSz2]
      rfl
  have hSz4Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[4]'h4lt).key).data.size = 82 := by
    have hSlot := commitTx_writable_at_slot c metas sg sPost hW4 h4lt rfl hnd4
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_size, hLenMP]
    rfl
  have hSz5Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[5]'h5lt).key).data.size = 165 := by
    rcases commitTx_accts_cases c metas sg sPost (metas[5]'h5lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold Chain.acctOrEmpty
      rw [hEq]
      exact hSz5
    · have hj5 : j = 5 := txAccSpecs_nonDup_unique c metas sg hj h5lt hndj hnd5 hkj
      subst hj5
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hLenDP]
      rfl
  have hChkPres : ∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c → ownerKey ∉ sg →
      ((commitTx c metas sg sPost).acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data :=
    fun chkKey ownerKey hChk hNoSig => hSameOf chkKey
      (fun e => absurd ((e ▸ hSz1).symm.trans hChk.size) (by decide))
      (fun e => hNoSig ((hChk.owner.symm.trans (e ▸ hChkOwn)) ▸ hSig3))
      (fun e => absurd ((e ▸ hSz4).symm.trans hChk.size) (by decide))
      (fun e => absurd ((e ▸ hSz5).symm.trans hChk.size) (by decide))
  have hPool1 := pool1_post_claim (cfg := cfg) hB hLen8 hnd1 hnd2 hnd4 hnd5
    hOwn1 hSz1 hPoolMag hPoolCfg hSz2 hW1 hMidMinted hFrMid hFrCpi
  have hOtherPool : ∀ k, k ≠ (metas[1]'h1lt).key →
      livePoolMinted cfg (commitTx c metas sg sPost) k = livePoolMinted cfg c k := fun k hk => by
    by_cases h2k : (metas[2]'h2lt).key = k
    · subst h2k
      simp only [livePoolMinted]
      rw [ite_eq_right (fun h => absurd (hSz2Post.symm.trans h.2.1) (by decide)),
        ite_eq_right (fun h => absurd (hSz2.symm.trans h.2.1) (by decide))]
    · by_cases h4k : (metas[4]'h4lt).key = k
      · subst h4k
        simp only [livePoolMinted]
        rw [ite_eq_right (fun h => absurd (hSz4Post.symm.trans h.2.1) (by decide)),
          ite_eq_right (fun h => absurd (hSz4.symm.trans h.2.1) (by decide))]
      · by_cases h5k : (metas[5]'h5lt).key = k
        · subst h5k
          simp only [livePoolMinted]
          rw [ite_eq_right (fun h => absurd (hSz5Post.symm.trans h.2.1) (by decide)),
            ite_eq_right (fun h => absurd (hSz5.symm.trans h.2.1) (by decide))]
        · have hS := hSameOf k hk.symm h2k h4k h5k
          simp only [livePoolMinted, incPoolRecord, hS.1, hS.2]
          rfl
  have hPoolsSafePost : IncPoolsSafe cfg (commitTx c metas sg sPost) := fun k hk => by
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have h0C : (metas[0]'h0lt).key = cfg.cfgKey := hPool1.2.2.2.1.symm.trans hk.cfgMatch
      have hPre : IncPoolLive cfg (metas[1]'h1lt).key c := ⟨hOwn1, hSz1, hPoolMag, hPoolCfg.trans h0C⟩
      have hS := hPS (metas[1]'h1lt).key hPre
      dsimp only
      rw [hPool1.2.2.2.2.2.2, hPool1.2.2.2.2.2.1, hPool1.2.2.2.2.1]
      exact ⟨hAddLe, hS.2.1, hS.2.2⟩
    · by_cases h2k : (metas[2]'h2lt).key = k
      · exact absurd ((h2k ▸ hSz2Post).symm.trans hk.size) (by decide)
      · by_cases h4k : (metas[4]'h4lt).key = k
        · exact absurd ((h4k ▸ hSz4Post).symm.trans hk.size) (by decide)
        · by_cases h5k : (metas[5]'h5lt).key = k
          · exact absurd ((h5k ▸ hSz5Post).symm.trans hk.size) (by decide)
          · have hS := hSameOf k h1k h2k h4k h5k
            have hPre := incPoolLive_of_owner_data hk hS.1.symm hS.2.symm
            simpa only [incPoolRecord, hS.2] using hPS k hPre
  have hPoolFrozen : IncPoolFrozen cfg c (commitTx c metas sg sPost) := fun k hL => by
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have h0C : (metas[0]'h0lt).key = cfg.cfgKey := hPoolCfg.symm.trans hL.cfgMatch
      exact ⟨⟨hPool1.1, hPool1.2.1, hPool1.2.2.1, hPool1.2.2.2.1.trans h0C⟩,
        hPool1.2.2.2.2.1, hPool1.2.2.2.2.2.1⟩
    · have hS := hSameOf k h1k
        (fun e => absurd ((e ▸ hSz2).symm.trans hL.size) (by decide))
        (fun e => absurd ((e ▸ hSz4).symm.trans hL.size) (by decide))
        (fun e => absurd ((e ▸ hSz5).symm.trans hL.size) (by decide))
      exact incPoolFrozen_at_of_owner_data hL hS.1 hS.2
  by_cases h4M : (metas[4]'h4lt).key = cfg.mintKey
  · have hAuth6 : (metas[6]'h6lt).key = cfg.incAuthKey := hAuth4Pre.symm.trans (h4M ▸ hC.mintAuth)
    have hPda := hPdaCond (hAuth6.symm ▸ hNoPdaSig)
    rw [hAuth6] at hPda
    have h0C : (metas[0]'h0lt).key = cfg.cfgKey := by
      by_cases hEq0 : (metas[0]'h0lt).key = cfg.cfgKey
      · exact hEq0
      · have h0Ne : metas[0]?.map TxAccMeta.key ≠ some cfg.cfgKey := by
          rw [List.getElem?_eq_getElem h0lt]
          intro hE
          exact hEq0 (Option.some.inj hE)
        exact (pda3_target_seed_unique (hUniq h0Ne) hPda).2.1
    have hLive1Pre : IncPoolLive cfg (metas[1]'h1lt).key c := ⟨hOwn1, hSz1, hPoolMag, hPoolCfg.trans h0C⟩
    have hM4 := mint4_post_claim (cfg := cfg) hB hLen8 hnd1 hnd2 hnd4 hnd5 hSz1 hSz2 hSz4 hW4
      hLenMP hOwnMP hNoOv4 hSup4 hFrMid hFrCpi
    have hCfgLive' : IncCfgLive cfg (commitTx c metas sg sPost) := by
      have hCR : incCfgRecord (commitTx c metas sg sPost) cfg.cfgKey = incCfgRecord c cfg.cfgKey := by
        unfold incCfgRecord
        rw [hCfg'.2]
      exact ⟨commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists, hCfg'.1.trans hC.cfgOwner,
        hCfg'.2 ▸ hC.cfgSize, hCR ▸ hC.cfgMagic, hCR ▸ hC.cfgBump, hCR ▸ hC.cfgMint,
        hCR ▸ hC.cfgGovProg, hCR ▸ hC.cfgGovRealm, hCR ▸ hC.cfgInitMint, hCR ▸ hC.cfgRamp,
        hCR ▸ hC.cfgTerminal, hCR ▸ hC.cfgEpochLen, hCR ▸ hC.cfgGenesis, hCR ▸ hC.cfgDelay,
        hCR ▸ hC.cfgMaxTargets, commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists,
        h4M ▸ hM4.1, h4M ▸ hM4.2.1, (h4M ▸ hM4.2.2.2.1).trans hC.mintInit,
        (h4M ▸ hM4.2.2.2.2.1).trans hC.mintAuthSome, (h4M ▸ hM4.2.2.2.2.2).trans hC.mintAuth⟩
    refine ⟨hCfgLive', hPoolsSafePost,
      Or.inr ⟨(metas[1]'h1lt).key, payout.toNat, hLive1Pre, hAddLe, h4M ▸ hM4.2.2.1, ?_, hOtherPool⟩,
      hChkPres, hPoolFrozen⟩
    simp only [livePoolMinted, hPool1.1, hPool1.2.1, hPool1.2.2.1, hPool1.2.2.2.1, h0C, hOwn1, hSz1,
      hPoolMag, hPoolCfg, true_and, ↓reduceIte]
    exact hPool1.2.2.2.2.2.2
  · have hMint' := hSameOf cfg.mintKey
      (fun e => absurd ((e ▸ hSz1).symm.trans hC.mintSize) (by decide))
      (fun e => absurd ((e ▸ hSz2).symm.trans hC.mintSize) (by decide)) h4M
      (fun e => absurd ((e ▸ hSz5).symm.trans hC.mintSize) (by decide))
    have h0NeC : (metas[0]'h0lt).key ≠ cfg.cfgKey := fun e =>
      h4M (hCfgMint.symm.trans ((congrArg (fun k => (incCfgRecord c k).mint) e).trans hC.cfgMint))
    refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hCfg'.1 hCfg'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hMint'.1 hMint'.2,
      hPoolsSafePost,
      Or.inl ⟨by
          unfold splMintSupply
          rw [hMint'.2], fun k => ?_⟩,
      hChkPres, hPoolFrozen⟩
    by_cases h1k : k = (metas[1]'h1lt).key
    · subst h1k
      simp only [livePoolMinted]
      rw [ite_eq_right (fun h => h0NeC (hPool1.2.2.2.1.symm.trans h.2.2.2)),
        ite_eq_right (fun h => h0NeC (hPoolCfg.symm.trans h.2.2.2))]
    · exact hOtherPool k h1k

end Percolator.Verify.TypedIncStepC3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC3."
