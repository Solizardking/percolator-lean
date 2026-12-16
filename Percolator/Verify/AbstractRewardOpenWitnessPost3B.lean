import Percolator.Verify.AbstractRewardOpenWitnessPost3

/-!
Byte-level frame and `BidReceipt` field readback on `wDb3` after committed Op 2 (`SubmitBid`),
supplying epoch, escrow, and bid-receipt invariants needed by `SettleEpoch` and `ClaimQuote`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessPost3B

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessBidTx Percolator.Verify.AbstractRewardOpenWitnessPost3

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem wDb3_mem_at {j : Nat} (hj : j < 8)
    (hw : metaIsWritable wBidTx.metas (wBidTx.metas[j]'hj).key = true) {i : Nat}
    (hi : i < (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size)
    (h1 : j = 1 → i < 64 ∨ 72 ≤ i) (h5 : j = 5 → i < 64 ∨ 72 ≤ i) (hne2 : j ≠ 2) (hne4 : j ≠ 4) :
    byteArrayRead (dbData wDb3 (wBidTx.metas[j]'hj).key) i =
      byteArrayRead (dbData wDb2 (wBidTx.metas[j]'hj).key) i := by
  refine txSlot_commit_byte_eq (L := wLayout2) (c := wDb2) (tx := wBidTx) (sPost := wBidStateL)
    wBid_bounds hj (wBid_nd hj) rfl hw (wBid_len_eq hj) hi ?_
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hD : (V wBidTx wDb2 j).dataPtr.toNat = (V wBidTx wDb2 j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hP : ((V wBidTx wDb2 j).dataPtr + UInt64.ofNat i).toNat = (V wBidTx wDb2 j).dataPtr.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine wBid_mem_outside (by omega) ?_ ?_ ?_ ?_
  · rw [← u64_add_0 (wBidSlot 2).dataPtr]
    exact txSlot_not_in_other_data wBid_bounds hj (by decide) hne2 (wBid_nd hj) (wBid_nd (by decide))
      0 120 (hFit (by decide) wBid_S2) (by omega) (by omega)
  · by_cases hEq1 : j = 1
    · subst hEq1
      intro hIn
      have hS1 := wBid_S1
      have hA1 : ((V wBidTx wDb2 1).dataPtr + EpochOff.totalBids).toNat =
          (V wBidTx wDb2 1).dataPtr.toNat + 64 := u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have := h1 rfl
      unfold inSpan at hIn
      dsimp only [wBidSlot] at hIn
      omega
    · exact txSlot_not_in_other_data wBid_bounds hj (by decide) hEq1 (wBid_nd hj) (wBid_nd (by decide))
        EpochOff.totalBids 8 (hFit (by decide) wBid_S1) (by omega) (by omega)
  · exact txSlot_not_in_other_data wBid_bounds hj (by decide) hne4 (wBid_nd hj) (wBid_nd (by decide))
      64 8 (hFit (by decide) wBid_S4) (by omega) (by omega)
  · by_cases hEq5 : j = 5
    · subst hEq5
      intro hIn
      have hS5 := wBid_S5
      have hA5 : ((V wBidTx wDb2 5).dataPtr + 64).toNat = (V wBidTx wDb2 5).dataPtr.toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have := h5 rfl
      unfold inSpan at hIn
      dsimp only [wBidSlot] at hIn
      omega
    · exact txSlot_not_in_other_data wBid_bounds hj (by decide) hEq5 (wBid_nd hj) (wBid_nd (by decide))
        64 8 (hFit (by decide) wBid_S5) (by omega) (by omega)

theorem wDb3_ep_byte {i : Nat} (hi : i < 112) (hOut : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData wDb3 wEpKey) i = byteArrayRead (dbData wDb2 wEpKey) i :=
  wDb3_mem_at (j := 1) (by decide) (by decide) (wBid_S1.symm ▸ hi) (fun _ => hOut)
    (fun h => absurd h (by decide)) (by decide) (by decide)

theorem wDb3_esc_byte {i : Nat} (hi : i < 165) (hOut : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData wDb3 wTargetEscrow) i = byteArrayRead (dbData wDb2 wTargetEscrow) i :=
  wDb3_mem_at (j := 5) (by decide) (by decide) (wBid_S5.symm ▸ hi) (fun h => absurd h (by decide))
    (fun _ => hOut) (by decide) (by decide)

theorem wDb3_ep_word_eq {off : UInt64} (ho : off.toNat + 8 ≤ 112)
    (hOut : off.toNat + 8 ≤ 64 ∨ 72 ≤ off.toNat) : dbWord wDb3 wEpKey off = dbWord wDb2 wEpKey off :=
  byteArrayReadU64_eq_of_bytes fun i hi => wDb3_ep_byte (by omega) (by omega)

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
  rw [wDb3_ep_word_eq (by decide) (Or.inl (by decide)), wDb3_ep_word_eq (by decide) (Or.inl (by decide)),
    wDb3_ep_word_eq (by decide) (Or.inl (by decide)), wDb3_ep_word_eq (by decide) (Or.inl (by decide))]
  exact wDb2_ep_cfg

private theorem wDb3_bidRec_pk {off : UInt64} (ho : off.toNat + 32 ≤ 120) :
    dbPubkey wDb3 wBidRec off = readPubkey wBidStateL ((wBidSlot 2).dataPtr + off) := by
  have hO8 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hO16 : (off + 16).toNat = off.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have hO24 : (off + 24).toNat = off.toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
  unfold dbPubkey readPubkey
  rw [wDb3_cw (j := 2) (k := wBidRec) (by decide) rfl (by decide) (hFit (by omega) wBid_S2),
    wDb3_cw (j := 2) (k := wBidRec) (by decide) rfl (by decide) (hFit (by omega) wBid_S2),
    wDb3_cw (j := 2) (k := wBidRec) (by decide) rfl (by decide) (hFit (by omega) wBid_S2),
    wDb3_cw (j := 2) (k := wBidRec) (by decide) rfl (by decide) (hFit (by omega) wBid_S2),
    u64_add_assoc, u64_add_assoc, u64_add_assoc]

theorem wDb3_bidRec_magic : byteArrayReadU32 (dbData wDb3 wBidRec) BidOff.magic.toNat = MAGIC_BID := by
  have hLow (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< 32)).toUInt32 = a := by
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 := UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    rw [hSh, UInt32.or_zero]
  have h64 := congrArg UInt64.toUInt32
    (wDb3_cw (j := 2) (k := wBidRec) (by decide) rfl (by decide) (off := BidOff.magic) (hFit (by decide) wBid_S2))
  have hL : (dbWord wDb3 wBidRec BidOff.magic).toUInt32 = byteArrayReadU32 (dbData wDb3 wBidRec) BidOff.magic.toNat :=
    hLow _ _
  have hR : (wBidStateL.readU64 ((wBidSlot 2).dataPtr + BidOff.magic)).toUInt32 =
      wBidStateL.readU32 ((wBidSlot 2).dataPtr + BidOff.magic) := hLow _ _
  rw [hL, hR] at h64
  exact h64.trans (Classical.choose_spec wBid_exec).2.2.2.2.2.1

theorem wDb3_bidRec_cfg : dbPubkey wDb3 wBidRec BidOff.cfg = wCfgKey :=
  (wDb3_bidRec_pk (by decide)).trans ((Classical.choose_spec wBid_exec).2.2.2.2.2.2.1.trans
    (txSlot_info (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))).2.2.2.1)

theorem wDb3_bidRec_ep : dbPubkey wDb3 wBidRec BidOff.epochAcc = wEpKey :=
  (wDb3_bidRec_pk (by decide)).trans ((Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.1.trans
    (txSlot_info (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))).2.2.2.1)

theorem wDb3_bidRec_bidder : dbPubkey wDb3 wBidRec BidOff.bidder = wBidder :=
  (wDb3_bidRec_pk (by decide)).trans ((Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.2.1.trans
    (txSlot_info (L := wLayout2) wBid_bounds (j := 3) (by decide) (wBid_nd (by decide))).2.2.2.1)

end Percolator.Verify.AbstractRewardOpenWitnessPost3B

#print axioms Percolator.Verify.AbstractRewardOpenWitnessPost3B.wDb3_ep_byte
#print axioms Percolator.Verify.AbstractRewardOpenWitnessPost3B.wDb3_bidRec_magic
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessPost3B."
