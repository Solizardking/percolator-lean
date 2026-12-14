import Percolator.Verify.TypedRewardOpenWitnessClaimQExec

/-!
Committed `AccountDb` postconditions on `wDb6` after Step 6 (`ClaimQuote`, Op 4):
bidder quote SPL payout credit (`0 → 255`), quote vault debit (`510 → 255`), receipt closed
(`MAGIC_CLOSED`, lamports `0`), bidder rent refund (`1000 → 1100`), `pendingClaims = 0`,
`rolloverQuote = 255`, `claimedBids = 510`, and `claimedQuote = 255`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessPost6

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessPost3
open Percolator.Verify.TypedRewardOpenWitnessPost5
open Percolator.Verify.TypedRewardOpenWitnessSettleBurn
open Percolator.Verify.TypedRewardOpenWitnessClaimQTx
open Percolator.Verify.TypedRewardOpenWitnessClaimQExec

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem wClaim_pre_u64 (p : Ptr) :
    (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64 p = wClaimS0.readU64 p := by
  have hM : (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).mem = wClaimS0.mem := rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [hM]

private theorem wClaim_pre_ep (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
    (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64 ((wClaimSlot 1).dataPtr + off) =
      dbWord wDb5 wEpKey off :=
  (wClaim_pre_u64 _).trans (txSlot_u64 (L := wLayout5) wClaim_bounds (j := 1) (by decide)
    (wClaim_nd (by decide)) off (hFit ho wClaim_S1))

private theorem wClaim_tail :
    TailPost (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3) (wClaimSlot 5)
      (wClaimSlot 6) (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) wClaimState 510 510 255 := by
  have hTot := (wClaim_pre_ep EpochOff.totalBids (by decide)).trans wDb5_ep_totalBids
  have hVirt := (wClaim_pre_ep EpochOff.virtBids (by decide)).trans wDb5_ep_virtBids
  have hPot := (wClaim_pre_ep EpochOff.quotePot (by decide)).trans wDb5_ep_quotePot
  have hBid : (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
      ((wClaimSlot 2).dataPtr + BidOff.amount) = 510 := by
    rw [wClaim_pre_u64, txSlot_u64 (L := wLayout5) wClaim_bounds (j := 2) (by decide)
      (wClaim_nd (by decide)) BidOff.amount (hFit (by decide) wClaim_S2)]
    change dbWord wDb5 wBidRec BidOff.amount = 510
    unfold dbWord dbData
    rw [wDb5_bidRec]
    exact wDb3_bidRec_amount
  have hPosB : 0 < ((serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
      ((wClaimSlot 2).dataPtr + BidOff.amount)).toNat := by
    rw [hBid]
    decide
  have hPosT : 0 < ((serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
      ((wClaimSlot 1).dataPtr + EpochOff.totalBids)).toNat := by
    rw [hTot]
    decide
  have hT := wClaim_post.2.2.2.2.1 hPosB hPosT 255 (by
    rw [hPot, hBid, hTot, hVirt]
    decide)
  rw [hTot, hBid] at hT
  exact hT

/-- Committed bidder quote token payout credit on `wDb6` (`0 → 255`). -/
theorem wDb6_bQT_amount : dbWord wDb6 wBidderQuoteTok 64 = 255 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 6)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 6) (by decide))
    64 (hFit (by decide) wClaim_S6)
  have hPre : splBalance (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) (wClaimSlot 6) = 0 := by
    unfold splBalance
    rw [wClaim_pre_u64, txSlot_u64 (L := wLayout5) wClaim_bounds (j := 6) (by decide)
      (wClaim_nd (by decide)) 64 (hFit (by decide) wClaim_S6)]
    change byteArrayReadU64 (dbData wDb5 wBidderQuoteTok) 64 = 0
    have hD : dbData wDb5 wBidderQuoteTok = wSplAcctData wQuoteMint wBidder 0 := by
      unfold dbData
      rw [wDb5_bQT, wDb3_bQT, wDb2_bQT]
      rfl
    rw [hD]
    unfold wSplAcctData
    rw [baOfFn_readU64 165 _ 64 (by decide)]
    decide
  have hP := (wClaim_tail.2.2.2.2.2.2.2.2.2.1 (by decide)).2
  rw [hPre] at hP
  exact hC.trans hP

/-- Committed Reward quote vault debit on `wDb6` (`510 → 255`). -/
theorem wDb6_qv_amount : dbWord wDb6 wQuoteVault 64 = 255 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 5)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 5) (by decide))
    64 (hFit (by decide) wClaim_S5)
  have hPre : splBalance (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) (wClaimSlot 5) = 510 := by
    unfold splBalance
    rw [wClaim_pre_u64, txSlot_u64 (L := wLayout5) wClaim_bounds (j := 5) (by decide)
      (wClaim_nd (by decide)) 64 (hFit (by decide) wClaim_S5)]
    change dbWord wDb5 wQuoteVault 64 = 510
    unfold dbWord dbData
    rw [wDb5_qv, wDb3_qv]
    exact wDb2_qv_amount
  have hP := (wClaim_tail.2.2.2.2.2.2.2.2.2.1 (by decide)).1
  rw [hPre] at hP
  exact hC.trans (hP.trans (by decide))

theorem wDb6_slot_acct {j : Nat} {k : Pubkey} (hj : j < 10)
    (hk : (wClaimTx.metas[j]'hj).key = k) (hw : metaIsWritable wClaimTx.metas k = true) :
    wDb6.acctOrEmpty k =
      readChainAcctFromSlot wClaimState k (wClaimSlot j) (wDb5.acctOrEmpty k).executable := by
  unfold Chain.acctOrEmpty wDb6
  rw [commitTx_writable_at_slot wDb5 wClaimTx.metas wClaimTx.signers wClaimState hw
    (j := j) hj hk (wClaim_nd hj)]
  rfl

theorem wDb6_bidRec_lamports : (wDb6.acctOrEmpty wBidRec).lamports = 0 := by
  rw [wDb6_slot_acct (j := 2) (k := wBidRec) (by decide) rfl (by decide),
    readChainAcctFromSlot_lamports]
  exact wClaim_post.2.1

theorem wDb6_bidder_lamports : (wDb6.acctOrEmpty wBidder).lamports = 1100 := by
  rw [wDb6_slot_acct (j := 3) (k := wBidder) (by decide) rfl (by decide),
    readChainAcctFromSlot_lamports]
  have hI2 := txSlot_info (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
  have hI3 := txSlot_info (L := wLayout5) wClaim_bounds (j := 3) (by decide) (wClaim_nd (by decide))
  have hL := wClaim_post.2.2.1
  rw [wClaim_pre_u64, wClaim_pre_u64, hI3.2.2.2.2.2.1, hI2.2.2.2.2.2.1] at hL
  change wClaimState.readU64 (wClaimSlot 3 + ABI.accLamportsOffset) =
    (wDb5.acctOrEmpty wBidder).lamports + (wDb5.acctOrEmpty wBidRec).lamports at hL
  rw [wDb5_bidder, wDb3_bidder, wDb2_bidder, wDb5_bidRec, wDb3_bidRec_lamports] at hL
  exact hL

theorem wDb6_bidRec_magic : byteArrayReadU32 (dbData wDb6 wBidRec) BidOff.magic.toNat = MAGIC_CLOSED := by
  unfold dbData
  rw [wDb6_slot_acct (j := 2) (k := wBidRec) (by decide) rfl (by decide)]
  have hLen : wClaimState.readU64 (wClaimSlot 2 + ABI.accDataLenOffset) = 120 :=
    (wClaim_len_eq (j := 2) (by decide)).trans (congrArg UInt64.ofNat wClaim_S2)
  have hL : (wClaimState.readU64 (wClaimSlot 2 + ABI.accDataLenOffset)).toNat = 120 :=
    congrArg UInt64.toNat hLen
  have hB (k : Nat) (hk : k < 4) :
      byteArrayRead (readChainAcctFromSlot wClaimState wBidRec (wClaimSlot 2)
        (wDb5.acctOrEmpty wBidRec).executable).data k =
        wClaimState.mem ((wClaimSlot 2).dataPtr + UInt64.ofNat k) :=
    readChainAcctFromSlot_byte _ _ _ _ k (by
      rw [hL]
      omega)
  change byteArrayReadU32 _ 0 = MAGIC_CLOSED
  unfold byteArrayReadU32
  rw [hB 0 (by decide), hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
  have hM := wClaim_post.1
  change wClaimState.readU32 ((wClaimSlot 2).dataPtr + 0) = MAGIC_CLOSED at hM
  rw [UInt64.add_zero] at hM
  unfold SvmState.readU32 at hM
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  exact hM

theorem wDb6_ep_claimedBids : dbWord wDb6 wEpKey EpochOff.claimedBids = 510 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 1)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 1) (by decide))
    EpochOff.claimedBids (hFit (by decide) wClaim_S1)
  have hP := wClaim_tail.2.2.2.1
  rw [wClaim_pre_ep EpochOff.claimedBids (by decide), wDb5_ep_claimedBids] at hP
  exact hC.trans hP

theorem wDb6_ep_claimedQuote : dbWord wDb6 wEpKey EpochOff.claimedQuote = 255 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 1)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 1) (by decide))
    EpochOff.claimedQuote (hFit (by decide) wClaim_S1)
  have hPreCB := (wClaim_pre_ep EpochOff.claimedBids (by decide)).trans wDb5_ep_claimedBids
  have hPreQP := (wClaim_pre_ep EpochOff.quotePaid (by decide)).trans wDb5_ep_quotePaid
  have hFin : (0 < (510 : UInt64).toNat) ∧
      ((serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
        ((wClaimSlot 1).dataPtr + EpochOff.claimedBids)).toNat + (510 : UInt64).toNat =
        (510 : UInt64).toNat := by
    rw [hPreCB]
    decide
  have hP := wClaim_tail.2.2.2.2.2.2.2.2.1 hFin
  rw [hPreQP] at hP
  exact hC.trans hP

theorem wDb6_cfg_pendingClaims : dbWord wDb6 wCfgKey RewOff.pendingClaims = 0 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 0)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 0) (by decide))
    RewOff.pendingClaims (hFit (by decide) wClaim_S0)
  have hP := wClaim_tail.2.2.2.2.2.2.1
  have hPrePend : (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
      ((wClaimSlot 0).dataPtr + RewOff.pendingClaims) = 255 :=
    (wClaim_pre_u64 _).trans ((txSlot_u64 (L := wLayout5) wClaim_bounds (j := 0) (by decide)
      (wClaim_nd (by decide)) RewOff.pendingClaims (hFit (by decide) wClaim_S0)).trans
      wDb5_cfg_pendingClaims)
  have hPreCB := (wClaim_pre_ep EpochOff.claimedBids (by decide)).trans wDb5_ep_claimedBids
  have hPreQP := (wClaim_pre_ep EpochOff.quotePaid (by decide)).trans wDb5_ep_quotePaid
  have hPreCQ := (wClaim_pre_ep EpochOff.claimedQuote (by decide)).trans wDb5_ep_claimedQuote
  rw [hPrePend, hPreCB, hPreQP, hPreCQ] at hP
  exact hC.trans (UInt64.toNat_inj.mp (hP.trans (by decide)))

theorem wDb6_cfg_rolloverQuote : dbWord wDb6 wCfgKey RewOff.rolloverQuote = 255 := by
  have hC := txSlot_commit_word (L := wLayout5) (sPost := wClaimState) wClaim_bounds (j := 0)
    (by decide) (wClaim_nd (by decide)) rfl (by decide) (wClaim_len_eq (j := 0) (by decide))
    RewOff.rolloverQuote (hFit (by decide) wClaim_S0)
  have hP := wClaim_tail.2.2.2.2.2.2.2.1
  have hPreRoll : (serializeLinked wClaimTx wLayout5 wCoreProg wDb5).readU64
      ((wClaimSlot 0).dataPtr + RewOff.rolloverQuote) = 255 :=
    (wClaim_pre_u64 _).trans ((txSlot_u64 (L := wLayout5) wClaim_bounds (j := 0) (by decide)
      (wClaim_nd (by decide)) RewOff.rolloverQuote (hFit (by decide) wClaim_S0)).trans
      wDb5_cfg_rolloverQuote)
  have hPreCB := (wClaim_pre_ep EpochOff.claimedBids (by decide)).trans wDb5_ep_claimedBids
  have hPreQP := (wClaim_pre_ep EpochOff.quotePaid (by decide)).trans wDb5_ep_quotePaid
  have hPreCQ := (wClaim_pre_ep EpochOff.claimedQuote (by decide)).trans wDb5_ep_claimedQuote
  rw [hPreRoll, hPreCB, hPreQP, hPreCQ] at hP
  exact hC.trans (UInt64.toNat_inj.mp (hP.trans (by decide)))

end Percolator.Verify.TypedRewardOpenWitnessPost6

#print axioms Percolator.Verify.TypedRewardOpenWitnessPost6.wDb6_bQT_amount
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost6.wDb6_qv_amount
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost6.wDb6_bidRec_magic
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost6.wDb6_cfg_pendingClaims
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessPost6."
