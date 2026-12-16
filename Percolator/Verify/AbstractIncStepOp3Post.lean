import Percolator.Verify.AbstractIncStepOp3Cpi

/-! # Post-Commit `EpochPool` & SPL `Mint` Readback Lemmas for `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.AbstractIncStepOp3Post

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.AbstractIncMintCpiH
open Percolator.Verify.AbstractIncStepBase Percolator.Verify.AbstractIncStepOp3Pre

theorem splMintToFootprint_disj_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h4lt : 4 < metas.length} {h5lt : 5 < metas.length} {j : Nat} (hj : j < metas.length)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (h4j : 4 ≠ j) (h5j : 5 ≠ j)
    {x : Ptr} (hx : inSlotFull (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x := by
  intro hF
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hF with hM | hD
  · have hHi4 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 88 +
        (c.acctOrEmpty (metas[4]'h4lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
    have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (by omega)
    have h36 : (36 : UInt64).toNat = 36 := rfl
    unfold inSpan slotOf at hM
    rw [u64_add_toNat_noWrap (by omega), hPD4, h36, h8] at hM
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h4lt hj h4j hnd4 hndj hx ⟨by omega, by omega⟩
  · have hHi5 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5).toNat + 88 +
        (c.acctOrEmpty (metas[5]'h5lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
    have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    unfold inSpan slotOf at hD
    rw [u64_add_toNat_noWrap (by omega), hPD5, h64, h8] at hD
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h5lt hj h5j hnd5 hndj hx ⟨by omega, by omega⟩

theorem mint_supply_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 82) :
    byteArrayReadU64 (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data 36 =
      sPost.readU64 (AccountView.dataPtr (slotOf c metas sg j) + 36) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have h36P : (AccountView.dataPtr (slotOf c metas sg j) + 36).toNat = (slotOf c metas sg j).toNat + 88 + 36 := by
    have h36 : (36 : UInt64).toNat = 36 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPD, h36]
  have hBByte : ∀ t, t < 8 →
      byteArrayRead (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data (36 + t) =
        sPost.mem (AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat t) := fun t ht => by
    rw [readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec (36 + t)
      (hLen ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht 36) (by decide))]
    have hT : (UInt64.ofNat t).toNat = t := (UInt64.toNat_ofNat' (n := t)).trans (Nat.mod_eq_of_lt (by omega))
    have h36T : (UInt64.ofNat (36 + t)).toNat = 36 + t :=
      (UInt64.toNat_ofNat' (n := 36 + t)).trans (Nat.mod_eq_of_lt (by omega))
    rw [show AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat (36 + t) =
        AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat t from UInt64.toNat_inj.mp (by
      rw [u64_add_toNat_noWrap (by omega), hPD, h36T, u64_add_toNat_noWrap (by omega), h36P, hT]
      omega)]
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h0 : byteArrayRead (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data 36 =
      sPost.mem (AccountView.dataPtr (slotOf c metas sg j) + 36) := by
    simpa only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] using hBByte 0 (by decide)
  dsimp only
  rw [h0, hBByte 1 (by decide), hBByte 2 (by decide), hBByte 3 (by decide), hBByte 4 (by decide),
    UInt64.add_assoc _ 4 1, UInt64.add_assoc _ 4 2, UInt64.add_assoc _ 4 3,
    show (4 + 1 : UInt64) = 5 from rfl, show (4 + 2 : UInt64) = 6 from rfl,
    show (4 + 3 : UInt64) = 7 from rfl, hBByte 5 (by decide), hBByte 6 (by decide), hBByte 7 (by decide)]
  rfl

theorem claim_mid_mem_eq {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    (hB : AgaveTxBounds c metas sg ix) {h1lt : 1 < metas.length} {h2lt : 2 < metas.length}
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160)
    (hFrMid : SymExec.SymFrame (fun x =>
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
      (serializeTx c metas sg ix cfg.incProg) mid)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (h2j : 2 ≠ j) {i : Nat} (hi : i < (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hNotMinted : 1 = j → i < 64 ∨ 72 ≤ i) :
    mid.mem (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat i) =
      (serializeTx c metas sg ix cfg.incProg).mem
        (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat i) := by
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (show EpochPool.size.toNat = 104 from rfl) ▸ hSz1 ▸
      (serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1).2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (show ReceiptCheckpoint.size.toNat = 160 from rfl) ▸ hSz2 ▸
      (serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2).2.1
  have hPDJ := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hI : (UInt64.ofNat i).toNat = i := (UInt64.toNat_ofNat' (n := i)).trans (Nat.mod_eq_of_lt (by omega))
  have hP : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat i).toNat =
      (slotOf c metas sg j).toNat + 88 + i := by rw [u64_add_toNat_noWrap (by omega), hPDJ, hI]
  refine hFrMid.mem _ fun hBad => hBad.elim (by
    have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
    rw [this]
    omega) fun hW => ?_
  have hSb : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat i) :=
    ⟨by omega, by omega, fun hL => by
      unfold inSpan at hL
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      rw [u64_add_toNat_noWrap (by omega), h72, h8] at hL
      omega⟩
  rcases hW with hW2 | hW1
  · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt hj h2j
      hnd2 hndj hSz2 hSb (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
  · by_cases h1j : 1 = j
    · subst h1j
      unfold SymExec.WSpan at hW1
      have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
      have hOff64 : (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff).toNat =
          (slotOf c metas sg 1).toNat + 88 + 64 := by rw [u64_add_toNat_noWrap (by omega), hPDJ, h64]
      rw [hP, hOff64] at hW1
      rcases hNotMinted rfl with hLt | hGe
      · rw [Nat.mod_eq_of_lt (by omega)] at hW1
        omega
      · have hEq : (slotOf c metas sg 1).toNat + 88 + i + (2 ^ 64 - ((slotOf c metas sg 1).toNat + 88 + 64)) =
            (i - 64) + 2 ^ 64 := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hW1
        omega
    · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt hj h1j
        hnd1 hndj hSz1 hSb (field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1)

theorem pool1_post_claim {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid sPost : SvmState} {payout : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (hLen8 : 8 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = cfg.incProg)
    (hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 104)
    (hPoolMag : (incPoolRecord c (metas[1]'(by omega)).key).magic = INC_POOL_MAGIC)
    (hPoolCfg : (incPoolRecord c (metas[1]'(by omega)).key).cfg = (metas[0]'(by omega)).key)
    (hSz2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = 160)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hMidMinted : (EpochPool.read mid (AccountView.dataPtr (slotOf c metas sg 1))).totalMinted.toNat =
      (incPoolRecord c (metas[1]'(by omega)).key).totalMinted.toNat + payout.toNat)
    (hFrMid : SymExec.SymFrame (fun x =>
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
      (serializeTx c metas sg ix cfg.incProg) mid)
    (hFrCpi : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x → sPost.mem x = mid.mem x) :
    let c' := commitTx c metas sg sPost
    let pKey := (metas[1]'(by omega)).key
    (c'.acctOrEmpty pKey).owner = cfg.incProg ∧ (c'.acctOrEmpty pKey).data.size = 104 ∧
    (incPoolRecord c' pKey).magic = INC_POOL_MAGIC ∧ (incPoolRecord c' pKey).cfg = (metas[0]'(by omega)).key ∧
    (incPoolRecord c' pKey).epoch = (incPoolRecord c pKey).epoch ∧
    (incPoolRecord c' pKey).epochMintCap = (incPoolRecord c pKey).epochMintCap ∧
    (incPoolRecord c' pKey).totalMinted.toNat = (incPoolRecord c pKey).totalMinted.toNat + payout.toNat := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (show EpochPool.size.toNat = 104 from rfl) ▸ hSz1 ▸ hInfo1.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (show ReceiptCheckpoint.size.toNat = 160 from rfl) ▸ hSz2 ▸ hInfo2.2.1
  have hHi1N : (slotOf c metas sg 1).toNat + 88 + 104 + 10240 < 2 ^ 64 := hHi1
  have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have hSlot := commitTx_writable_at_slot c metas sg sPost hW1 h1lt rfl hnd1
  have hS1Mem : ∀ x, inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x →
      sPost.mem x = mid.mem x := fun x hx =>
    hFrCpi x (Nat.le_trans hLo1 hx.1)
      (splMintToFootprint_disj_slot (pid := cfg.incProg) (h4lt := h4lt) (h5lt := h5lt) hB h1lt
        hnd4 hnd5 hnd1 (by decide) (by decide) hx)
  have hHdrMid := read_slot_owner_len_of_data_frame hB h1lt hnd1 hFrMid fun x hx1 hx2 hW => by
    rcases hW with hW2 | hW1
    · exact dataSpan_disj_slotHdr (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt h1lt
        hnd2 hnd1 hSz2 hx1 hx2 (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
    · exact dataSpan_disj_slotHdr (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt h1lt hnd1 hnd1 hSz1 hx1 hx2
        (field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1)
  have hO1 : (AccountView.ownerPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL1 : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hOwn1P : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 1)) = cfg.incProg :=
    (readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
      hS1Mem x ⟨by omega, hSz1.symm ▸ by omega⟩).trans (hHdrMid.1.trans hOwn1)
  have hLen1P : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 104 :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => hS1Mem x (by
      unfold inSpan at hx
      rw [hSz1]
      exact ⟨by omega, by omega⟩)).trans (hHdrMid.2.trans (hSz1 ▸ rfl))
  have hRd1P : incPoolRecord (commitTx c metas sg sPost) (metas[1]'h1lt).key =
      EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 1)) := by
    unfold incPoolRecord Chain.acctOrEmpty
    rw [hSlot]
    exact incPool_read_from_slot (pid := cfg.incProg) hB h1lt hnd1 _ hLen1P
  have hPostEqMid : EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 1)) =
      EpochPool.read mid (AccountView.dataPtr (slotOf c metas sg 1)) := by
    have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) EpochPool.size := ⟨by omega, by omega⟩
    let codec : TypedStructCodec EpochPool := svm_codec EpochPool
    have hCSz : codec.size.toNat = 104 := rfl
    exact codec.read_local hSp fun x hx =>
      (hS1Mem x (by
        unfold inSpan at hx
        rw [hSz1]
        exact ⟨by omega, by omega⟩)).symm
  have hBytes : ∀ i, i < 104 → (i < 64 ∨ 72 ≤ i) →
      byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[1]'h1lt).key).data i := fun i hi hOut => by
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1) _ i (hLen1P ▸ hi)]
    have hI : (UInt64.ofNat i).toNat = i := (UInt64.toNat_ofNat' (n := i)).trans (Nat.mod_eq_of_lt (by omega))
    have hP : (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat i).toNat =
        (slotOf c metas sg 1).toNat + 88 + i := by rw [u64_add_toNat_noWrap (by omega), hPD1, hI]
    rw [hS1Mem _ ⟨by omega, hSz1.symm ▸ by omega⟩,
      claim_mid_mem_eq hB hnd1 hnd2 hSz1 hSz2 hFrMid h1lt hnd1 (by decide) (hSz1.symm ▸ hi) (fun _ => hOut)]
    exact hInfo1.2.2.2.2.2.2.2.2.2 i (by omega)
  have hF := pool_nonMinted_eq_of_bytes hBytes
  exact ⟨by
      unfold Chain.acctOrEmpty
      rw [hSlot]
      exact (readChainAcctFromSlot_owner ..).trans hOwn1P,
    by
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hLen1P]
      rfl,
    hF.1.trans hPoolMag, hF.2.1.trans hPoolCfg, hF.2.2.1, hF.2.2.2, (hRd1P ▸ hPostEqMid ▸ hMidMinted)⟩

end Percolator.Verify.AbstractIncStepOp3Post

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp3Post."
