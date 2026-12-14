import Percolator.Verify.TypedIncStepC3H

/-! # Post-Commit `EpochPool` & SPL `Mint` Readback Lemmas for `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.TypedIncStepC3P

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.TypedIncStepC1H
open Percolator.Verify.TypedIncMintCpiH Percolator.Verify.TypedIncStepC3A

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
    (c'.acctOrEmpty pKey).owner = cfg.incProg ∧
    (c'.acctOrEmpty pKey).data.size = 104 ∧
    (incPoolRecord c' pKey).magic = INC_POOL_MAGIC ∧
    (incPoolRecord c' pKey).cfg = (metas[0]'(by omega)).key ∧
    (incPoolRecord c' pKey).epoch = (incPoolRecord c pKey).epoch ∧
    (incPoolRecord c' pKey).epochMintCap = (incPoolRecord c pKey).epochMintCap ∧
    (incPoolRecord c' pKey).totalMinted.toNat =
      (incPoolRecord c pKey).totalMinted.toNat + payout.toNat := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [show EpochPool.size.toNat = 104 from rfl, ← hSz1]
    exact hInfo1.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [show ReceiptCheckpoint.size.toNat = 160 from rfl, ← hSz2]
    exact hInfo2.2.1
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
  have hOwn1P : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 1)) = cfg.incProg :=
    (readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
      hS1Mem x ⟨by omega, by rw [hSz1]
                             omega⟩).trans (hHdrMid.1.trans hOwn1)
  have hLen1P : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 104 :=
    (readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), h80]
                                  omega) fun x hx =>
      hS1Mem x ⟨by unfold inSpan at hx
                   rw [u64_add_toNat_noWrap (by omega), h80] at hx
                   omega,
                by unfold inSpan at hx
                   rw [u64_add_toNat_noWrap (by omega), h80, h8] at hx
                   rw [hSz1]
                   omega⟩).trans (hHdrMid.2.trans (by rw [hSz1]
                                                      rfl))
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
      (hS1Mem x ⟨by unfold inSpan at hx
                    omega,
                 by unfold inSpan at hx
                    rw [hSz1]
                    omega⟩).symm
  have hBytes : ∀ i, i < 104 → (i < 64 ∨ 72 ≤ i) →
      byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[1]'h1lt).key).data i := fun i hi hOut => by
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1) _ i (by rw [hLen1P]
                                                                                                  exact hi)]
    have hI : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hP : (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat i).toNat =
        (slotOf c metas sg 1).toNat + 88 + i := by rw [u64_add_toNat_noWrap (by omega), hPD1, hI]
    rw [hS1Mem _ ⟨by omega, by rw [hSz1]
                               omega⟩]
    have hEqM : mid.mem (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat i) =
        (serializeTx c metas sg ix cfg.incProg).mem
          (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat i) := by
      refine hFrMid.mem _ fun hBad => hBad.elim (by
        have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
        rw [this]
        omega) fun hW => ?_
      rcases hW with hW2 | hW1
      · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt
          h1lt (by decide) hnd2 hnd1 hSz2
          ⟨by
            rw [hP]
            omega, by
            rw [hP, hSz1]
            omega, fun hL => by
            unfold inSpan at hL
            have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
            rw [u64_add_toNat_noWrap (by omega), h72, h8] at hL
            omega⟩ (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
      · unfold SymExec.WSpan at hW1
        have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
        have hOff64 : (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff).toNat =
            (slotOf c metas sg 1).toNat + 88 + 64 := by
          rw [u64_add_toNat_noWrap (by omega), hPD1, h64]
        rw [hP, hOff64] at hW1
        rcases hOut with hLt | hGe
        · rw [Nat.mod_eq_of_lt (by omega)] at hW1
          omega
        · have hEq : (slotOf c metas sg 1).toNat + 88 + i + (2 ^ 64 - ((slotOf c metas sg 1).toNat + 88 + 64)) =
              (i - 64) + 2 ^ 64 := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hW1
          omega
    rw [hEqM]
    exact hInfo1.2.2.2.2.2.2.2.2.2 i (by omega)
  have hF := pool_nonMinted_eq_of_bytes hBytes
  exact ⟨by unfold Chain.acctOrEmpty
            rw [hSlot]
            exact (readChainAcctFromSlot_owner ..).trans hOwn1P,
    by unfold Chain.acctOrEmpty
       rw [hSlot, readChainAcctFromSlot_size, hLen1P]
       rfl,
    hF.1.trans hPoolMag, hF.2.1.trans hPoolCfg, hF.2.2.1, hF.2.2.2,
    by rw [hRd1P, hPostEqMid]
       exact hMidMinted⟩

theorem mint4_post_claim {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid sPost : SvmState} {payout : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (hLen8 : 8 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 104)
    (hSz2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = 160)
    (hSz4 : (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 82)
    (hW4 : metaIsWritable metas (metas[4]'(by omega)).key = true)
    (hLenMP : sPost.readU64 (slotOf c metas sg 4 + ABI.accDataLenOffset) = 82)
    (hOwnMP : accOwner sPost (slotOf c metas sg 4) = splTokenProgId)
    (hNoOv4 : (splMintSupply c (metas[4]'(by omega)).key).toNat + payout.toNat < 2 ^ 64)
    (hSup4 : sPost.readU64 (AccountView.dataPtr (slotOf c metas sg 4) + 36) =
      splMintSupply c (metas[4]'(by omega)).key + payout)
    (hFrMid : SymExec.SymFrame (fun x =>
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
      (serializeTx c metas sg ix cfg.incProg) mid)
    (hFrCpi : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x → sPost.mem x = mid.mem x) :
    let c' := commitTx c metas sg sPost
    let mKey := (metas[4]'(by omega)).key
    (c'.acctOrEmpty mKey).owner = splTokenProgId ∧
    (c'.acctOrEmpty mKey).data.size = 82 ∧
    (splMintSupply c' mKey).toNat = (splMintSupply c mKey).toNat + payout.toNat ∧
    byteArrayRead (c'.acctOrEmpty mKey).data 45 = byteArrayRead (c.acctOrEmpty mKey).data 45 ∧
    byteArrayReadU32 (c'.acctOrEmpty mKey).data 0 = byteArrayReadU32 (c.acctOrEmpty mKey).data 0 ∧
    byteArrayReadPubkey (c'.acctOrEmpty mKey).data 4 = byteArrayReadPubkey (c.acctOrEmpty mKey).data 4 := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.incProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.incProg hB h5lt hnd5
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo4 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 4).toNat := hInfo4.1
  have hHi4 : (slotOf c metas sg 4).toNat + 88 + 82 + 10240 < 2 ^ 64 := hSz4 ▸ hInfo4.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [show EpochPool.size.toNat = 104 from rfl, ← hSz1]
    exact hInfo1.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [show ReceiptCheckpoint.size.toNat = 160 from rfl, ← hSz2]
    exact hInfo2.2.1
  have hPD4 := dataPtr_toNat_of_lt (a := slotOf c metas sg 4) (by omega)
  have hSlot := commitTx_writable_at_slot c metas sg sPost hW4 h4lt rfl hnd4
  have hBytes : ∀ i, i < 82 → (i < 36 ∨ 44 ≤ i) →
      byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[4]'h4lt).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[4]'h4lt).key).data i := fun i hi hOut => by
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_byte sPost (metas[4]'h4lt).key (slotOf c metas sg 4) _ i (by
      rw [hLenMP]
      exact hi)]
    have hI : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hP : (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i).toNat =
        (slotOf c metas sg 4).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hPD4, hI]
    have hCpiEq : sPost.mem (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) =
        mid.mem (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) := by
      refine hFrCpi _ (by omega) fun hF => ?_
      rcases hF with hM | hD
      · unfold inSpan at hM
        have h36 : (36 : UInt64).toNat = 36 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPD4, h36, h8, hP] at hM
        omega
      · have hHi5 := hInfo5.2.1
        have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
        have h64 : (64 : UInt64).toNat = 64 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold inSpan slotOf at hD hP
        rw [u64_add_toNat_noWrap (by omega), hPD5, h64, h8] at hD
        exact inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h4lt h5lt (by decide) hnd4 hnd5
          (x := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + UInt64.ofNat i)
          ⟨by omega, by omega⟩ ⟨by omega, by
            rw [hSz4]
            omega⟩
    have hMidEq : mid.mem (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) =
        (serializeTx c metas sg ix cfg.incProg).mem
          (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) := by
      refine hFrMid.mem _ fun hBad => hBad.elim (by
        have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
        rw [this]
        omega) fun hW => ?_
      have hSb : SlotBody (slotOf c metas sg 4) (c.acctOrEmpty (metas[4]'h4lt).key).data.size
          (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) :=
        ⟨by
          rw [hP]
          omega, by
          rw [hP, hSz4]
          omega, fun hL => by
          unfold inSpan at hL
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [u64_add_toNat_noWrap (by omega), h72, h8] at hL
          omega⟩
      rcases hW with hW2 | hW1
      · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := ReceiptCheckpoint.size) hB h2lt
          h4lt (by decide) hnd2 hnd4 hSz2 hSb
          (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi2 (by decide) hW2)
      · exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := EpochPool.size) hB h1lt h4lt
          (by decide) hnd1 hnd4 hSz1 hSb
          (field_wspan_in_data (sz := EpochPool.size) hHi1 (by decide) hW1)
    rw [hCpiEq, hMidEq]
    exact hInfo4.2.2.2.2.2.2.2.2.2 i (by omega)
  have hNS := mint_nonSupply_eq_of_bytes hBytes
  have hSupPost : (splMintSupply (commitTx c metas sg sPost) (metas[4]'h4lt).key).toNat =
      (splMintSupply c (metas[4]'h4lt).key).toNat + payout.toNat := by
    unfold splMintSupply Chain.acctOrEmpty
    rw [hSlot, mint_supply_read_from_slot (pid := cfg.incProg) hB h4lt hnd4 _ hLenMP, hSup4]
    exact MathAuto.toNat_add_eq hNoOv4
  exact ⟨by unfold Chain.acctOrEmpty
            rw [hSlot]
            exact (readChainAcctFromSlot_owner ..).trans hOwnMP,
    by unfold Chain.acctOrEmpty
       rw [hSlot, readChainAcctFromSlot_size, hLenMP]
       rfl,
    hSupPost, hNS.1, hNS.2.1, hNS.2.2⟩

end Percolator.Verify.TypedIncStepC3P

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC3P."
