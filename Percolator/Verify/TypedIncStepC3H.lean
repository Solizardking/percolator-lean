import Percolator.Verify.TypedGovSplNonAmt
import Percolator.Verify.TypedIncStepC3A

/-! # `ClaimEpoch` (Op 3) Combined Prefix + Authentic SPL `MintTo` CPI Bundle -/

namespace Percolator.Verify.TypedIncStepC3H

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovSplNonAmt
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.TypedIncStepC1H Percolator.Verify.TypedIncStepC2
open Percolator.Verify.TypedIncMintCpiH Percolator.Verify.TypedIncMintCpi
open Percolator.Verify.TypedIncStepC3A

theorem claim_cpi_bundle {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleClaimEpoch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ (hLen8 : 8 ≤ metas.length) (payout : UInt64) (bump : UInt8) (mid : SvmState),
      let h0lt : 0 < metas.length := by omega
      let h1lt : 1 < metas.length := by omega
      let h2lt : 2 < metas.length := by omega
      let h3lt : 3 < metas.length := by omega
      let h4lt : 4 < metas.length := by omega
      let h5lt : 5 < metas.length := by omega
      let h6lt : 6 < metas.length := by omega
      ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[6]'((txAccSpecs_length c metas sg).symm ▸ h6lt)).isDup = false ∧
      (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.incProg ∧
      (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 ∧
      (incCfgRecord c (metas[0]'h0lt).key).pdaBump = bump ∧
      (incCfgRecord c (metas[0]'h0lt).key).mint = (metas[4]'h4lt).key ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).owner = cfg.incProg ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104 ∧
      (incPoolRecord c (metas[1]'h1lt).key).magic = INC_POOL_MAGIC ∧
      (incPoolRecord c (metas[1]'h1lt).key).cfg = (metas[0]'h0lt).key ∧
      (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat ≤
        (incPoolRecord c (metas[1]'h1lt).key).epochMintCap.toNat ∧
      (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat < 2 ^ 64 ∧
      (EpochPool.read mid (AccountView.dataPtr (slotOf c metas sg 1))).totalMinted.toNat =
        (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat ∧
      (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160 ∧
      (incChkRecord c (metas[2]'h2lt).key).owner = (metas[3]'h3lt).key ∧
      (metas[3]'h3lt).key ∈ sg ∧
      metaIsWritable metas (metas[1]'h1lt).key = true ∧
      metaIsWritable metas (metas[4]'h4lt).key = true ∧
      (c.acctOrEmpty (metas[4]'h4lt).key).owner = splTokenProgId ∧
      (c.acctOrEmpty (metas[4]'h4lt).key).data.size = 82 ∧
      (c.acctOrEmpty (metas[5]'h5lt).key).data.size = 165 ∧
      sPost.readU64 (slotOf c metas sg 4 + ABI.accDataLenOffset) = 82 ∧
      sPost.readU64 (slotOf c metas sg 5 + ABI.accDataLenOffset) = 165 ∧
      accOwner sPost (slotOf c metas sg 4) = splTokenProgId ∧
      byteArrayReadPubkey (c.acctOrEmpty (metas[4]'h4lt).key).data 4 = (metas[6]'h6lt).key ∧
      (splMintSupply c (metas[4]'h4lt).key).toNat + payout.toNat < 2 ^ 64 ∧
      sPost.readU64 (AccountView.dataPtr (slotOf c metas sg 4) + 36) =
        splMintSupply c (metas[4]'h4lt).key + payout ∧
      ((metas[6]'h6lt).key ∉ sg →
        pdaDerive (pda3SeedsBytes TAG_INC_MINT (metas[0]'h0lt).key bump) (pubkeyToBytes cfg.incProg) =
          pubkeyToBytes (metas[6]'h6lt).key) ∧
      SymExec.SymFrame (fun x =>
        SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
        SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
        (serializeTx c metas sg ix cfg.incProg) mid ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x → sPost.mem x = mid.mem x) := by
  have hBnd := TypedIncentivesSpecs.incentives_claimEpoch_strictly_bounded ACC_MEM_LO
    (serializeTx c metas sg ix cfg.incProg) sPost (show 49 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hOk
  unfold handleClaimEpoch at hOk
  obtain ⟨⟨tokProg, mint, destTok, incAuth, payout, cfgKeyPtr, bump⟩, mid, hPref, hCpi⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hLen8, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hnd7,
    hOwn0, hSz0, hBump, hCfgMint, hOwn1, hSz1, hPoolMag, hPoolCfg, hAddLe, hAddNW, hSz2, hChkOwn,
    hSig3, hW1, hTokKey, hHand, hCallerId, hPriv, hSpLo, hSpHi, hFrMid⟩ := claimPrefix_spec hB hPref
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.incProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.incProg hB h5lt hnd5
  have hInfo6 := serializeTx_slot_info c metas sg ix cfg.incProg hB h6lt hnd6
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.incProg hB h7lt hnd7
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi1 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hInfo1.2.1
    have : EpochPool.size.toNat = 104 := rfl
    omega
  have hHi2 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hInfo2.2.1
    have : ReceiptCheckpoint.size.toNat = 160 := rfl
    omega
  have hMidSlot : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      1 ≠ j → 2 ≠ j →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        mid.mem x = (serializeTx c metas sg ix cfg.incProg).mem x := fun j hj hndj h1j h2j x hx => by
    have hLoJ := (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
    refine hFrMid.mem x fun hBad => hBad.elim (by
      have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
      rw [this]
      have := hx.1
      omega) fun hW => ?_
    rcases hW with hW2 | hW1
    · have hIn := field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2
      have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) (by omega)
      unfold inSpan at hIn
      have : ReceiptCheckpoint.size.toNat = 160 := rfl
      exact inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h2lt hj h2j hnd2 hndj hx
        ⟨by omega, by
          rw [hSz2]
          omega⟩
    · have hIn := field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1
      have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (by omega)
      unfold inSpan at hIn
      have : EpochPool.size.toNat = 104 := rfl
      exact inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h1lt hj h1j hnd1 hndj hx
        ⟨by omega, by
          rw [hSz1]
          omega⟩
  have hMidPk : ∀ j (hj : j < metas.length) hndj (h1j : 1 ≠ j) (h2j : 2 ≠ j) (off : UInt64),
      off.toNat + 32 ≤ 10328 →
      readPubkey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off) =
        readPubkey (serializeTx c metas sg ix cfg.incProg) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off) :=
    fun j hj hndj h1j h2j off hoff => by
      have hHiJ := (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).2.1
      have hB : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
        hMidSlot j hj hndj h1j h2j x ⟨by omega, by omega⟩
  have hMidTok : accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) = splTokenProgId :=
    (hMidPk 7 h7lt hnd7 (by decide) (by decide) ABI.accKeyOffset (by decide)).trans
      (hInfo7.2.2.2.1.trans hTokKey)
  have hK0 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 8 := by
    have hHi0 := hInfo0.2.1
    have : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
  have h7NW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7).toNat + 88 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) hInfo7.2.1
  have h4NW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 170 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) hInfo4.2.1
  have h5NW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5).toNat + 253 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) hInfo5.2.1
  have h6NW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6).toNat + 88 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) hInfo6.2.1
  have h0Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat :=
    Nat.le_trans hInfo0.1 (by omega)
  have h0NW : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat + 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) hInfo0.2.1
  obtain ⟨hOwnM, _, hLenM0, hLenD0, hLenMP, hLenDP, hOwnMP, _, hW4Mid, _, _, hAuth4, _, _, _, hNoOv4, _,
      hSup4, _, hPdaCond, hFrCpi⟩ :=
    tokenMintToSigned_ok hHand hSpLo hSpHi hInfo7.1 h7NW hMidTok hInfo4.1 h4NW hInfo5.1 h5NW
      hInfo6.1 h6NW h0Lo h0NW (slot45_disj_170_253 (pid := cfg.incProg) (h4lt := h4lt) (h5lt := h5lt) hB hnd4 hnd5) hCpi
  have hMidU64 : ∀ j (hj : j < metas.length) hndj (h1j : 1 ≠ j) (h2j : 2 ≠ j) (off : UInt64),
      off.toNat + 8 ≤ 10328 →
      mid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off) =
        (serializeTx c metas sg ix cfg.incProg).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off) :=
    fun j hj hndj h1j h2j off hoff => by
      have hHiJ := (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).2.1
      have hB' : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hMidSlot j hj hndj h1j h2j x ⟨by
          unfold inSpan at hx
          omega, by
          unfold inSpan at hx
          omega⟩
  have hW4 : metaIsWritable metas (metas[4]'h4lt).key = true := by
    have hHi4 := hInfo4.2.1
    have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact callerWritable_of_priv_mem (pid := cfg.incProg) hB h4lt hnd4 hPriv
      (hMidSlot 4 h4lt hnd4 (by decide) (by decide) _ ⟨by
        unfold slotOf
        rw [u64_add_toNat_noWrap (by omega), h2]
        omega, by
        unfold slotOf
        rw [u64_add_toNat_noWrap (by omega), h2]
        omega⟩) hW4Mid
  have hSz4 : (c.acctOrEmpty (metas[4]'h4lt).key).data.size = 82 :=
    slot_size_of_read hB h4lt hnd4
      ((hMidU64 4 h4lt hnd4 (by decide) (by decide) ABI.accDataLenOffset (by decide)).symm.trans hLenM0)
  have hSz5 : (c.acctOrEmpty (metas[5]'h5lt).key).data.size = 165 :=
    slot_size_of_read hB h5lt hnd5
      ((hMidU64 5 h5lt hnd5 (by decide) (by decide) ABI.accDataLenOffset (by decide)).symm.trans hLenD0)
  have hOwn4Pre : (c.acctOrEmpty (metas[4]'h4lt).key).owner = splTokenProgId :=
    hInfo4.2.2.2.2.1.symm.trans
      ((hMidPk 4 h4lt hnd4 (by decide) (by decide) ABI.accOwnerOffset (by decide)).symm.trans hOwnM)
  have hAuth4Pre : byteArrayReadPubkey (c.acctOrEmpty (metas[4]'h4lt).key).data 4 = (metas[6]'h6lt).key := by
    have h92 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 4 =
        accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + 92 := by
      unfold AccountView.dataPtr
      rw [UInt64.add_assoc]
      rfl
    have hE4 : readPubkey mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 4) =
        readPubkey (serializeTx c metas sg ix cfg.incProg)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 4) := by
      rw [h92]
      exact hMidPk 4 h4lt hnd4 (by decide) (by decide) 92 (by decide)
    have hE6 := hMidPk 6 h6lt hnd6 (by decide) (by decide) ABI.accKeyOffset (by decide)
    have hRd4 : readPubkey (serializeTx c metas sg ix cfg.incProg)
        (AccountView.dataPtr (slotOf c metas sg 4) + 4) =
        byteArrayReadPubkey (c.acctOrEmpty (metas[4]'h4lt).key).data 4 :=
      readPk_slotData_eq (off := 4) hB h4lt hnd4 (by omega)
    exact hRd4.symm.trans (hE4.symm.trans (hAuth4.trans (hE6.trans hInfo6.2.2.2.1)))
  have hPreSup4 : mid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 36) =
      splMintSupply c (metas[4]'h4lt).key := by
    have h124 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 36 =
        accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + 124 := by
      unfold AccountView.dataPtr
      rw [UInt64.add_assoc]
      rfl
    have hE : mid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 36) =
        (serializeTx c metas sg ix cfg.incProg).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + 36) := by
      rw [h124]
      exact hMidU64 4 h4lt hnd4 (by decide) (by decide) 124 (by decide)
    have hS4 : (serializeTx c metas sg ix cfg.incProg).readU64 (AccountView.dataPtr (slotOf c metas sg 4) + 36) =
        byteArrayReadU64 (c.acctOrEmpty (metas[4]'h4lt).key).data 36 :=
      congrArg Pubkey.w0 (readPk_slotData_eq (off := 36) hB h4lt hnd4 (by omega))
    exact hE.trans hS4
  have hMidMinted : (EpochPool.read mid (AccountView.dataPtr (slotOf c metas sg 1))).totalMinted.toNat =
      (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat := by
    rcases hBnd with ⟨_, cfgB, _, _, poolB, chkB, _, argsB, midB, hpB, hcB, hc2B, -, hPrefB, hClm⟩
    have hEqP := hPrefB.symm.trans hPref
    cases hEqP
    obtain ⟨-, ha0B, -, -⟩ := parseIxOnly_slot0 hB hpB
    have ha1B : poolB = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt (ha0B ▸ hcB)
    subst ha1B
    have ha2B : chkB = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc2B
    subst ha2B
    obtain ⟨hSp1, hSp2, hDisj21⟩ :=
      slot12_data_disj (pid := cfg.incProg) (h1lt := h1lt) (h2lt := h2lt) hB hnd1 hnd2 hSz1 hSz2
    have hM := (hClm.2.2.2.2.2.2.2.2.2.2.2.2 hSp1 hSp2 hDisj21).2
    rw [incPool_pre_read_from_slot (pid := cfg.incProg) hB h1lt hnd1 hSz1] at hM
    exact hM
  refine ⟨hLen8, payout, bump, mid, hnd0, hnd1, hnd2, hnd4, hnd5, hnd6, hOwn0, hSz0, hBump, hCfgMint,
    hOwn1, hSz1, hPoolMag, hPoolCfg, hAddLe, hAddNW, hMidMinted, hSz2, hChkOwn, hSig3, hW1, hW4,
    hOwn4Pre, hSz4, hSz5, hLenMP, hLenDP, hOwnMP, hAuth4Pre, hPreSup4 ▸ hNoOv4, hPreSup4 ▸ hSup4, ?_,
    hFrMid, hFrCpi⟩
  intro hNoSig6
  have hCSK : ∀ k (hk : k < metas.length)
      (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
      1 ≠ k → 2 ≠ k → (metas[k]'hk).key ∉ sg →
      accCallerSigner mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) = false :=
    fun k hk hndk h1k h2k hNotK => by
      have hHiK := (serializeTx_slot_info c metas sg ix cfg.incProg hB hk hndk).2.1
      have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
      exact callerNotSigner_of_priv_mem (pid := cfg.incProg) hB hk hndk hPriv
        (hMidSlot k hk hndk h1k h2k _ ⟨by
          unfold slotOf
          rw [u64_add_toNat_noWrap (by omega), h1]
          omega, by
          unfold slotOf
          rw [u64_add_toNat_noWrap (by omega), h1]
          omega⟩) hNotK
  have hNotSig : ∀ a ∈ [accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4,
        accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5,
        accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6],
      accKey mid a = accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) →
      accCallerSigner mid a = false := by
    intro a ha hEq
    have hK6 : accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) = (metas[6]'h6lt).key :=
      (hMidPk 6 h6lt hnd6 (by decide) (by decide) ABI.accKeyOffset (by decide)).trans hInfo6.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · have hK4 : accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = (metas[4]'h4lt).key :=
        (hMidPk 4 h4lt hnd4 (by decide) (by decide) ABI.accKeyOffset (by decide)).trans hInfo4.2.2.2.1
      exact hCSK 4 h4lt hnd4 (by decide) (by decide) ((hK4.symm.trans (hEq.trans hK6)) ▸ hNoSig6)
    · have hK5 : accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) = (metas[5]'h5lt).key :=
        (hMidPk 5 h5lt hnd5 (by decide) (by decide) ABI.accKeyOffset (by decide)).trans hInfo5.2.2.2.1
      exact hCSK 5 h5lt hnd5 (by decide) (by decide) ((hK5.symm.trans (hEq.trans hK6)) ▸ hNoSig6)
    · exact hCSK 6 h6lt hnd6 (by decide) (by decide) hNoSig6
  have hPda := (hPdaCond hNotSig).1
  have hE0 : readPubkey mid (AccountView.keyPtr (slotOf c metas sg 0)) =
      readPubkey (serializeTx c metas sg ix cfg.incProg) (AccountView.keyPtr (slotOf c metas sg 0)) :=
    hMidPk 0 h0lt hnd0 (by decide) (by decide) ABI.accKeyOffset (by decide)
  have hE6 : accKey mid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) =
      readPubkey (serializeTx c metas sg ix cfg.incProg)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6)) :=
    hMidPk 6 h6lt hnd6 (by decide) (by decide) ABI.accKeyOffset (by decide)
  rw [hE0, hInfo0.2.2.2.1, hCallerId, hE6, hInfo6.2.2.2.1] at hPda
  exact hPda

end Percolator.Verify.TypedIncStepC3H

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC3H."
