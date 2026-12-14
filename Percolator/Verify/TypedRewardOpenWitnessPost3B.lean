import Percolator.Verify.TypedRewardOpenWitnessPost3

/-!
Byte-level frame and `BidReceipt` field readback on `wDb3` after committed Op 2 (`SubmitBid`),
supplying all epoch, escrow, and bid-receipt invariants needed by `SettleEpoch` and `ClaimQuote`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessPost3B

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessBidTx
open Percolator.Verify.TypedRewardOpenWitnessPost3

private theorem wDb3_slot_disj_other {j k : Nat} (hj : j < 8) (hk : k < 8) (hne : j ≠ k)
    {i : Nat} (hi : i < (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size)
    (dOff w : UInt64)
    (hInK : dOff.toNat + w.toNat ≤ (wDb2.acctOrEmpty (wBidTx.metas[k]'hk).key).data.size) :
    ¬ inSpan ((wBidSlot k).dataPtr + dOff) w ((wBidSlot j).dataPtr + UInt64.ofNat i) := by
  intro hIn
  have hIj := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hIk := txSlot_info (L := wLayout2) wBid_bounds hk (wBid_nd hk)
  have hDj : (V wBidTx wDb2 j).dataPtr.toNat = (V wBidTx wDb2 j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPj : ((V wBidTx wDb2 j).dataPtr + UInt64.ofNat i).toNat = (V wBidTx wDb2 j).dataPtr.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hDk : (V wBidTx wDb2 k).dataPtr.toNat = (V wBidTx wDb2 k).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hAk : ((V wBidTx wDb2 k).dataPtr + dOff).toNat = (V wBidTx wDb2 k).dataPtr.toNat + dOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hD := txSlot_disj wBid_bounds hj hk hne (wBid_nd hj) (wBid_nd hk)
  unfold inSpan at hIn
  dsimp only [wBidSlot] at hIn
  omega

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem wDb3_slot_byte_eq {j : Nat} {k : Pubkey} (hj : j < 8)
    (hk : (wBidTx.metas[j]'hj).key = k) (hw : metaIsWritable wBidTx.metas k = true)
    {i : Nat} (hi : i < (wDb2.acctOrEmpty k).data.size)
    (hMem : wBidStateL.mem ((wBidSlot j).dataPtr + UInt64.ofNat i) =
      wBidS0.mem ((wBidSlot j).dataPtr + UInt64.ofNat i)) :
    byteArrayRead (dbData wDb3 k) i = byteArrayRead (dbData wDb2 k) i := by
  unfold dbData
  rw [wDb3_slot_acct hj hk hw]
  have hLen := wBid_len_toNat hj
  rw [hk] at hLen
  rw [readChainAcctFromSlot_byte _ _ _ _ i (hLen.symm ▸ hi), hMem]
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  rw [hk] at hI
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hMod : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt (by omega)
  have hi' : (UInt64.ofNat i).toNat < (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size := by
    rw [hk, hMod]
    exact hi
  have hT := txSlot_u8 (L := wLayout2) wBid_bounds hj (wBid_nd hj) (UInt64.ofNat i) hi'
  unfold SvmState.readU8 dbByte dbData at hT
  rw [hk, hMod] at hT
  exact hT

theorem wDb3_ep_byte {i : Nat} (hi : i < 112) (hOut : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData wDb3 wEpKey) i = byteArrayRead (dbData wDb2 wEpKey) i := by
  have hi' : i < (wDb2.acctOrEmpty (wBidTx.metas[1]'(by decide)).key).data.size := wBid_S1.symm ▸ hi
  refine wDb3_slot_byte_eq (j := 1) (by decide) rfl (by decide) hi' ?_
  have hI1 := txSlot_info (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
  have hS1 := wBid_S1
  have hD1 : (V wBidTx wDb2 1).dataPtr.toNat = (V wBidTx wDb2 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hP1 : ((V wBidTx wDb2 1).dataPtr + UInt64.ofNat i).toNat = (V wBidTx wDb2 1).dataPtr.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hAccLo : ACC_MEM_LO.toNat ≤ ((wBidSlot 1).dataPtr + UInt64.ofNat i).toNat := by
    dsimp only [wBidSlot]
    omega
  refine wBid_mem_outside hAccLo ?_ ?_
    (wDb3_slot_disj_other (j := 1) (k := 4) (by decide) (by decide) (by decide) hi' 64 8 (hFit (by decide) wBid_S4))
    (wDb3_slot_disj_other (j := 1) (k := 5) (by decide) (by decide) (by decide) hi' 64 8 (hFit (by decide) wBid_S5))
  · rw [← u64_add_0 (wBidSlot 2).dataPtr]
    exact wDb3_slot_disj_other (j := 1) (k := 2) (by decide) (by decide) (by decide) hi' 0 120
      (hFit (by decide) wBid_S2)
  · intro hIn
    have hA1 : ((V wBidTx wDb2 1).dataPtr + EpochOff.totalBids).toNat =
        (V wBidTx wDb2 1).dataPtr.toNat + 64 := u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hIn
    dsimp only [wBidSlot] at hIn
    omega

theorem wDb3_esc_byte {i : Nat} (hi : i < 165) (hOut : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData wDb3 wTargetEscrow) i = byteArrayRead (dbData wDb2 wTargetEscrow) i := by
  have hi' : i < (wDb2.acctOrEmpty (wBidTx.metas[5]'(by decide)).key).data.size := wBid_S5.symm ▸ hi
  refine wDb3_slot_byte_eq (j := 5) (by decide) rfl (by decide) hi' ?_
  have hI5 := txSlot_info (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
  have hS5 := wBid_S5
  have hD5 : (V wBidTx wDb2 5).dataPtr.toNat = (V wBidTx wDb2 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hP5 : ((V wBidTx wDb2 5).dataPtr + UInt64.ofNat i).toNat = (V wBidTx wDb2 5).dataPtr.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hAccLo : ACC_MEM_LO.toNat ≤ ((wBidSlot 5).dataPtr + UInt64.ofNat i).toNat := by
    dsimp only [wBidSlot]
    omega
  refine wBid_mem_outside hAccLo ?_
    (wDb3_slot_disj_other (j := 5) (k := 1) (by decide) (by decide) (by decide) hi'
      EpochOff.totalBids 8 (hFit (by decide) wBid_S1))
    (wDb3_slot_disj_other (j := 5) (k := 4) (by decide) (by decide) (by decide) hi' 64 8 (hFit (by decide) wBid_S4)) ?_
  · rw [← u64_add_0 (wBidSlot 2).dataPtr]
    exact wDb3_slot_disj_other (j := 5) (k := 2) (by decide) (by decide) (by decide) hi' 0 120
      (hFit (by decide) wBid_S2)
  · intro hIn
    have hA5 : ((V wBidTx wDb2 5).dataPtr + 64).toNat = (V wBidTx wDb2 5).dataPtr.toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hIn
    dsimp only [wBidSlot] at hIn
    omega

theorem wDb3_ep_word_eq {off : UInt64} (ho : off.toNat + 8 ≤ 112)
    (hOut : off.toNat + 8 ≤ 64 ∨ 72 ≤ off.toNat) :
    dbWord wDb3 wEpKey off = dbWord wDb2 wEpKey off := by
  unfold dbWord
  exact byteArrayReadU64_eq_of_bytes fun i hi =>
    wDb3_ep_byte (by omega) (by omega)

theorem wDb3_ep_magic : (dbWord wDb3 wEpKey EpochOff.magic).toUInt32 = MAGIC_EPOCH := by
  rw [wDb3_ep_word_eq (by decide) (Or.inl (by decide))]
  exact wDb2_ep_magic

theorem wDb3_ep_epochId : dbWord wDb3 wEpKey EpochOff.epochId = 1 :=
  (wDb3_ep_word_eq (by decide) (Or.inl (by decide))).trans wDb2_ep_epochId

theorem wDb3_ep_quotePot : dbWord wDb3 wEpKey EpochOff.quotePot = 510 :=
  (wDb3_ep_word_eq (by decide) (Or.inl (by decide))).trans wDb2_ep_quotePot

theorem wDb3_ep_virtBids : dbWord wDb3 wEpKey EpochOff.virtBids = 510 :=
  (wDb3_ep_word_eq (by decide) (Or.inl (by decide))).trans wDb2_ep_virtBids

theorem wDb3_ep_endSlot : dbWord wDb3 wEpKey EpochOff.endSlot = 21 :=
  (wDb3_ep_word_eq (by decide) (Or.inr (by decide))).trans wDb2_ep_endSlot

theorem wDb3_ep_settled : dbByte wDb3 wEpKey EpochOff.settled = 0 :=
  (wDb3_ep_byte (by decide) (Or.inl (by decide))).trans wDb2_ep_settled

theorem wDb3_ep_cfg : dbPubkey wDb3 wEpKey EpochOff.cfg = wCfgKey := by
  unfold dbPubkey
  rw [wDb3_ep_word_eq (by decide) (Or.inl (by decide)),
    wDb3_ep_word_eq (by decide) (Or.inl (by decide)),
    wDb3_ep_word_eq (by decide) (Or.inl (by decide)),
    wDb3_ep_word_eq (by decide) (Or.inl (by decide))]
  exact wDb2_ep_cfg

private theorem wDb3_bidRec_u64 {off : UInt64} (ho : off.toNat + 8 ≤ 120) :
    dbWord wDb3 wBidRec off = wBidStateL.readU64 ((wBidSlot 2).dataPtr + off) := by
  unfold dbWord dbData
  rw [wDb3_slot_acct (j := 2) (k := wBidRec) (by decide) rfl (by decide)]
  have hLen := (wBid_len_toNat (j := 2) (by decide)).trans wBid_S2
  have hI2 := txSlot_info (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide))
  have hD2 : (V wBidTx wDb2 2).dataPtr.toNat = (V wBidTx wDb2 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hNW : (wBidSlot 2).dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [wBidSlot]
    have := wBid_S2
    omega
  have hR := readChainAcctFromSlot_readU64 wBidStateL wBidRec (wBidSlot 2)
    (wDb2.acctOrEmpty wBidRec).executable off.toNat (by omega) hNW
  rwa [UInt64.ofNat_toNat] at hR

private theorem wDb3_bidRec_pk {off : UInt64} (ho : off.toNat + 32 ≤ 120) :
    dbPubkey wDb3 wBidRec off = readPubkey wBidStateL ((wBidSlot 2).dataPtr + off) := by
  have hO8 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hO16 : (off + 16).toNat = off.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have hO24 : (off + 24).toNat = off.toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
  unfold dbPubkey readPubkey
  rw [wDb3_bidRec_u64 (by omega), wDb3_bidRec_u64 (by omega),
    wDb3_bidRec_u64 (by omega), wDb3_bidRec_u64 (by omega),
    u64_add_assoc, u64_add_assoc, u64_add_assoc]

theorem wDb3_bidRec_magic : byteArrayReadU32 (dbData wDb3 wBidRec) BidOff.magic.toNat = MAGIC_BID := by
  have hLow (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< 32)).toUInt32 = a := by
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 :=
      UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    rw [hSh, UInt32.or_zero]
  have h64 := congrArg UInt64.toUInt32 (wDb3_bidRec_u64 (off := BidOff.magic) (by decide))
  have hL : (dbWord wDb3 wBidRec BidOff.magic).toUInt32 =
      byteArrayReadU32 (dbData wDb3 wBidRec) BidOff.magic.toNat := hLow _ _
  have hR : (wBidStateL.readU64 ((wBidSlot 2).dataPtr + BidOff.magic)).toUInt32 =
      wBidStateL.readU32 ((wBidSlot 2).dataPtr + BidOff.magic) := hLow _ _
  rw [hL, hR] at h64
  exact h64.trans (Classical.choose_spec wBid_exec).2.2.2.2.2.1

theorem wDb3_bidRec_cfg : dbPubkey wDb3 wBidRec BidOff.cfg = wCfgKey := by
  have h1 := wDb3_bidRec_pk (off := BidOff.cfg) (by decide)
  have h2 : readPubkey wBidStateL ((wBidSlot 2).dataPtr + BidOff.cfg) = accKey wBidS0 (wBidSlot 0) :=
    (Classical.choose_spec wBid_exec).2.2.2.2.2.2.1
  have h3 : accKey wBidS0 (wBidSlot 0) = wCfgKey :=
    (txSlot_info (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))).2.2.2.1
  exact h1.trans (h2.trans h3)

theorem wDb3_bidRec_ep : dbPubkey wDb3 wBidRec BidOff.epochAcc = wEpKey := by
  have h1 := wDb3_bidRec_pk (off := BidOff.epochAcc) (by decide)
  have h2 : readPubkey wBidStateL ((wBidSlot 2).dataPtr + BidOff.epochAcc) = accKey wBidS0 (wBidSlot 1) :=
    (Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.1
  have h3 : accKey wBidS0 (wBidSlot 1) = wEpKey :=
    (txSlot_info (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))).2.2.2.1
  exact h1.trans (h2.trans h3)

theorem wDb3_bidRec_bidder : dbPubkey wDb3 wBidRec BidOff.bidder = wBidder := by
  have h1 := wDb3_bidRec_pk (off := BidOff.bidder) (by decide)
  have h2 : readPubkey wBidStateL ((wBidSlot 2).dataPtr + BidOff.bidder) = accKey wBidS0 (wBidSlot 3) :=
    (Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.2.1
  have h3 : accKey wBidS0 (wBidSlot 3) = wBidder :=
    (txSlot_info (L := wLayout2) wBid_bounds (j := 3) (by decide) (wBid_nd (by decide))).2.2.2.1
  exact h1.trans (h2.trans h3)

end Percolator.Verify.TypedRewardOpenWitnessPost3B

#print axioms Percolator.Verify.TypedRewardOpenWitnessPost3B.wDb3_ep_byte
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost3B.wDb3_bidRec_magic
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessPost3B."
