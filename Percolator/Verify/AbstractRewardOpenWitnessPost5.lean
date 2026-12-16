import Percolator.Verify.AbstractRewardOpenWitnessSettleGuards
import Percolator.Verify.AbstractRewardOpenOp3

/-!
Executes and commits Step 5 (`SettleEpoch`, Op 3, SPL Burn) via
`openRewardDbTrace_settleEpoch_liveness_spl_burn` on `wDb4 → wDb5`, proves `OpenRewardDbTrace`,
`CompleteRewardDbInv`, and concrete per-receipt quote/escrow safety on `wDb5`, and exports
the committed `SettlePost` state fields on `wDb5`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessPost5

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx
open Percolator.Verify.AbstractRewardOpenWitnessSettlePre
open Percolator.Verify.AbstractRewardOpenWitnessSettleGuards

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

theorem wSettle_exec :
    ∃ wL, RewardModule.dispatch ACC_MEM_LO (serializeLinked wSettleTx wLayout3 wCoreProg wDb4) =
      .ok () wL ∧
      SettlePost (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 3) (wSettleSlot 4) (wSettleSlot 6)
        (serializeLinked wSettleTx wLayout3 wCoreProg wDb4) wL := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  have h := openRewardDbTrace_settleEpoch_liveness_spl_burn wSettle_burnPre wInitialInv wIdsDistinct
    wDb4_trace wSettle_bound (by decide)
    (by
      rw [hVc, wSettleView_ep, hVe]
      exact wSettle_req)
    { n := wSettle_dispatchAt.n, ix := wSettle_dispatchAt.ix, pid := wSettle_dispatchAt.pid
      parse := by
        rw [hVc]
        exact wSettle_dispatchAt.parse
      len := wSettle_dispatchAt.len
      op := wSettle_dispatchAt.op }
    (by
      dsimp only
      rw [hVc, wSettleView_ep, hVe]
      exact wSettle_guards)
    (by
      rw [hVc, wSettleView_ep, hVe]
      exact wSettle_cs)
    (by
      rw [hVc]
      exact wSettle_mode)
  rw [hVc, wSettleView_ep, hVe] at h
  exact h

noncomputable def wSettleState : SvmState := Classical.choose wSettle_exec
noncomputable def wDb5 : AccountDb := commitTx wDb4 wSettleTx.metas wSettleTx.signers wSettleState
def wLayout5 : RewardDbLayout := wLayout3.settle wEpKey

theorem wSettle_post :
    SettlePost (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 3) (wSettleSlot 4) (wSettleSlot 6)
      (serializeLinked wSettleTx wLayout3 wCoreProg wDb4) wSettleState :=
  (Classical.choose_spec wSettle_exec).2

theorem wSettle_succeeds : SucceedsLinked wSettleTx wLayout3 wCoreProg wDb4 wDb5 :=
  ⟨rfl, wSettleState, (Classical.choose_spec wSettle_exec).1, rfl⟩

theorem wDb5_trace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout5 wDb5 :=
  .step wDb4_trace (.settleEpoch wEpKey (by decide) rfl rfl (by decide) wSettle_bound wSettle_succeeds)

theorem wDb5_inv : CompleteRewardDbInv wRewAuth wLayout5 wDb5 :=
  (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb5_trace).1

theorem wDb5_slot : wDb5.slot = 21 := rfl

theorem wDb5_unwritten {k : Pubkey} (h : metaIsWritable wSettleTx.metas k = false) :
    wDb5.acctOrEmpty k = wDb3.acctOrEmpty k := by
  unfold Chain.acctOrEmpty wDb5
  rw [commitTx_not_writable_eq wDb4 wSettleTx.metas wSettleTx.signers wSettleState h]
  rfl

theorem wDb5_qv : wDb5.acctOrEmpty wQuoteVault = wDb3.acctOrEmpty wQuoteVault := wDb5_unwritten (by decide)
theorem wDb5_bidRec : wDb5.acctOrEmpty wBidRec = wDb3.acctOrEmpty wBidRec := wDb5_unwritten (by decide)
theorem wDb5_bidder : wDb5.acctOrEmpty wBidder = wDb3.acctOrEmpty wBidder := wDb5_unwritten (by decide)
theorem wDb5_bQT : wDb5.acctOrEmpty wBidderQuoteTok = wDb3.acctOrEmpty wBidderQuoteTok := wDb5_unwritten (by decide)
theorem wDb5_qMint : wDb5.acctOrEmpty wQuoteMint = wDb3.acctOrEmpty wQuoteMint := wDb5_unwritten (by decide)
theorem wDb5_rewAuth : wDb5.acctOrEmpty wRewAuth = wDb3.acctOrEmpty wRewAuth := wDb5_unwritten (by decide)
theorem wDb5_splTok : wDb5.acctOrEmpty splTokenProgId = wDb3.acctOrEmpty splTokenProgId := wDb5_unwritten (by decide)

theorem wSettle_hdr_info {j : Nat} (hj : j < 8) :
    wSettleState.readU64 (wSettleSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).data.size ∧
    readPubkey wSettleState (wSettleSlot j).ownerPtr = (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).owner ∧
    wSettleState.readU64 (wSettleSlot j + ABI.accLamportsOffset) =
      (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).lamports := by
  refine txSlot_hdr_unchanged (L := wLayout3) (c := wDb4) (tx := wSettleTx) (sPost := wSettleState)
    (fun x => Sp (wSettleSlot 0).dataPtr 400 x ∨ Sp (wSettleSlot 1).dataPtr 112 x ∨
      Sp (wSettleSlot 3).dataPtr 165 x ∨ Sp (wSettleSlot 4).dataPtr 82 x ∨ Sp (wSettleSlot 6).dataPtr 165 x)
    (fun x hAcc hNot => by
      have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact wSettle_post.2.2.2.2.2.2.2.2.2.2 x fun hW => by
        rcases hW with hSt | h0 | h1 | h3 | h4 | h6
        · omega
        · exact hNot (Or.inl h0)
        · exact hNot (Or.inr (Or.inl h1))
        · exact hNot (Or.inr (Or.inr (Or.inl h3)))
        · exact hNot (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        · exact hNot (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
    wSettle_bounds hj (wSettle_nd hj) fun x hxLo hxHi hW => ?_
  have hNotSp (k : Nat) (hk : k < 8) (w : UInt64)
      (hSz : w.toNat ≤ (wDb4.acctOrEmpty (wSettleTx.metas[k]'hk).key).data.size) :
      ¬ Sp (wSettleSlot k).dataPtr w.toNat x := by
    by_cases hEq : j = k
    · subst hEq
      intro hIn
      have hIk := txSlot_info (L := wLayout3) wSettle_bounds hk (wSettle_nd hk)
      have hDk : (V wSettleTx wDb4 j).dataPtr.toNat = (V wSettleTx wDb4 j).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold Sp at hIn
      dsimp only [wSettleSlot] at hIn
      omega
    · intro hIn
      rw [← u64_add_0 (wSettleSlot k).dataPtr] at hIn
      exact txSlot_not_in_other_data wSettle_bounds hj hk hEq (wSettle_nd hj) (wSettle_nd hk)
        0 w (by simpa only [UInt64.toNat_zero, Nat.zero_add] using hSz) hxLo (by omega) hIn
  rcases hW with h0 | h1 | h3 | h4 | h6
  · exact hNotSp 0 (by decide) 400 (hFit (by decide) wSettle_S0) h0
  · exact hNotSp 1 (by decide) 112 (hFit (by decide) wSettle_S1) h1
  · exact hNotSp 3 (by decide) 165 (hFit (by decide) wSettle_S3) h3
  · exact hNotSp 4 (by decide) 82 (hFit (by decide) wSettle_S4) h4
  · exact hNotSp 6 (by decide) 165 (hFit (by decide) wSettle_S6) h6

theorem wSettle_len_eq {j : Nat} (hj : j < 8) :
    wSettleState.readU64 (wSettleSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).data.size :=
  (wSettle_hdr_info hj).1

theorem wSettle_len_toNat {j : Nat} (hj : j < 8) :
    (wSettleState.readU64 (wSettleSlot j + ABI.accDataLenOffset)).toNat =
      (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).data.size := by
  rw [wSettle_len_eq hj]
  have hI := txSlot_info (L := wLayout3) wSettle_bounds hj (wSettle_nd hj)
  have hU : UInt64.size = 2 ^ 64 := rfl
  exact UInt64.toNat_ofNat_of_lt (by omega)

theorem wDb5_slot_acct {j : Nat} {k : Pubkey} (hj : j < 8)
    (hk : (wSettleTx.metas[j]'hj).key = k) (hw : metaIsWritable wSettleTx.metas k = true) :
    wDb5.acctOrEmpty k =
      readChainAcctFromSlot wSettleState k (wSettleSlot j) (wDb4.acctOrEmpty k).executable := by
  unfold Chain.acctOrEmpty wDb5
  rw [commitTx_writable_at_slot wDb4 wSettleTx.metas wSettleTx.signers wSettleState hw (j := j) hj hk (wSettle_nd hj)]
  rfl

private theorem wDb5_cw {j : Nat} (hj : j < 8) {k : Pubkey} (hk : (wSettleTx.metas[j]'hj).key = k)
    (hw : metaIsWritable wSettleTx.metas k = true) {off : UInt64}
    (hF : off.toNat + 8 ≤ (wDb4.acctOrEmpty k).data.size) :
    dbWord wDb5 k off = wSettleState.readU64 ((wSettleSlot j).dataPtr + off) :=
  txSlot_commit_word (L := wLayout3) (c := wDb4) (tx := wSettleTx) wSettle_bounds hj (wSettle_nd hj)
    hk hw (hk ▸ wSettle_len_eq hj) off hF

theorem wDb5_cfg_owner : (wDb5.acctOrEmpty wCfgKey).owner = wProgId := wDb5_inv.accounting.binding.cfgOwner
theorem wDb5_cfg_size : (wDb5.acctOrEmpty wCfgKey).data.size = 400 := by
  rw [wDb5_slot_acct (j := 0) (k := wCfgKey) (by decide) rfl (by decide), readChainAcctFromSlot_size,
    wSettle_len_toNat (j := 0) (by decide)]
  exact wSettle_S0
theorem wDb5_ep_owner : (wDb5.acctOrEmpty wEpKey).owner = wProgId :=
  (wDb5_inv.epochs.settled (wEpKey, [wBidRec]) List.mem_cons_self).1
theorem wDb5_ep_size : (wDb5.acctOrEmpty wEpKey).data.size = 112 := by
  rw [wDb5_slot_acct (j := 1) (k := wEpKey) (by decide) rfl (by decide), readChainAcctFromSlot_size,
    wSettle_len_toNat (j := 1) (by decide)]
  exact wSettle_S1

private theorem wSettle_pre_readU64 (p : Ptr) :
    (serializeLinked wSettleTx wLayout3 wCoreProg wDb4).readU64 p = wSettleS0.readU64 p := by
  have hM : (serializeLinked wSettleTx wLayout3 wCoreProg wDb4).mem = wSettleS0.mem := rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [hM]

private theorem wSettle_pre_ep (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
    (serializeLinked wSettleTx wLayout3 wCoreProg wDb4).readU64 ((wSettleSlot 1).dataPtr + off) =
      dbWord wDb3 wEpKey off :=
  (wSettle_pre_readU64 _).trans (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide)
    (wSettle_nd (by decide)) off (hFit ho wSettle_S1))

private theorem wSettle_pre_cfg (off : UInt64) (ho : off.toNat + 8 ≤ 400) :
    (serializeLinked wSettleTx wLayout3 wCoreProg wDb4).readU64 ((wSettleSlot 0).dataPtr + off) =
      dbWord wDb2 wCfgKey off := by
  rw [wSettle_pre_readU64, txSlot_u64 (L := wLayout3) wSettle_bounds (j := 0) (by decide)
    (wSettle_nd (by decide)) off (hFit ho wSettle_S0)]
  change dbWord wDb3 wCfgKey off = dbWord wDb2 wCfgKey off
  unfold dbWord dbData
  rw [wDb3_cfg]

theorem wDb5_ep_settled : dbByte wDb5 wEpKey EpochOff.settled = 1 := by
  unfold dbByte dbData
  rw [wDb5_slot_acct (j := 1) (k := wEpKey) (by decide) rfl (by decide)]
  have hL := (wSettle_len_toNat (j := 1) (by decide)).trans wSettle_S1
  have hLt : EpochOff.settled.toNat < (wSettleState.readU64 (wSettleSlot 1 + ABI.accDataLenOffset)).toNat := by
    rw [hL]
    decide
  rw [readChainAcctFromSlot_byte _ _ _ _ EpochOff.settled.toNat hLt]
  exact wSettle_post.1

theorem wDb5_ep_quotePaid : dbWord wDb5 wEpKey EpochOff.quotePaid = 255 := by
  have hP := wSettle_post.2.1
  rw [wSettle_pre_ep EpochOff.quotePot (by decide), wSettle_pre_ep EpochOff.totalBids (by decide),
    wSettle_pre_ep EpochOff.virtBids (by decide), wDb3_ep_quotePot, wDb3_ep_totalBids, wDb3_ep_virtBids] at hP
  exact (wDb5_cw (j := 1) (by decide) rfl (by decide) (hFit (by decide) wSettle_S1)).trans
    (UInt64.toNat_inj.mp (hP.trans (by decide)))

theorem wDb5_cfg_activeQuote : dbWord wDb5 wCfgKey RewOff.activeQuote = 0 :=
  (wDb5_cw (j := 0) (by decide) rfl (by decide) (hFit (by decide) wSettle_S0)).trans
    (UInt64.toNat_inj.mp wSettle_post.2.2.1)

theorem wDb5_cfg_rolloverQuote : dbWord wDb5 wCfgKey RewOff.rolloverQuote = 255 := by
  have hP := wSettle_post.2.2.2.1
  rw [wSettle_pre_cfg RewOff.rolloverQuote (by decide), wDb2_cfg_rolloverQuote,
    wSettle_pre_ep EpochOff.quotePot (by decide), wSettle_pre_ep EpochOff.totalBids (by decide),
    wSettle_pre_ep EpochOff.virtBids (by decide), wDb3_ep_quotePot, wDb3_ep_totalBids, wDb3_ep_virtBids] at hP
  exact (wDb5_cw (j := 0) (by decide) rfl (by decide) (hFit (by decide) wSettle_S0)).trans
    (UInt64.toNat_inj.mp (hP.trans (by decide)))

theorem wDb5_cfg_pendingClaims : dbWord wDb5 wCfgKey RewOff.pendingClaims = 255 := by
  have hP := wSettle_post.2.2.2.2.1
  have hPend0 : dbWord wDb2 wCfgKey RewOff.pendingClaims = 0 := by
    unfold dbWord
    have hEq : byteArrayReadU64 (dbData wDb2 wCfgKey) 376 = byteArrayReadU64 wCfgData 376 :=
      byteArrayReadU64_eq_of_bytes fun i hi => wDb2_cfg_byte (Or.inr (by omega))
    change byteArrayReadU64 (dbData wDb2 wCfgKey) 376 = 0
    rw [hEq, show wCfgData = baOfFn 400 wCfgFn from rfl, baOfFn_readU64 400 wCfgFn 376 (by decide)]
    decide
  rw [wSettle_pre_cfg RewOff.pendingClaims (by decide), hPend0,
    wSettle_pre_ep EpochOff.quotePot (by decide), wSettle_pre_ep EpochOff.totalBids (by decide),
    wSettle_pre_ep EpochOff.virtBids (by decide), wDb3_ep_quotePot, wDb3_ep_totalBids, wDb3_ep_virtBids] at hP
  exact (wDb5_cw (j := 0) (by decide) rfl (by decide) (hFit (by decide) wSettle_S0)).trans
    (UInt64.toNat_inj.mp (hP.trans (by decide)))

theorem wDb5_ep_claimedQuote : dbWord wDb5 wEpKey EpochOff.claimedQuote = 0 := by
  have hP := wSettle_post.2.2.2.2.2.2.2.2.1
  rw [wSettle_pre_ep EpochOff.claimedQuote (by decide),
    wDb3_ep_word_eq (by decide) (Or.inr (by decide)), wDb2_ep_claimedQuote] at hP
  exact (wDb5_cw (j := 1) (by decide) rfl (by decide) (hFit (by decide) wSettle_S1)).trans hP

theorem wDb5_ep_claimedBids : dbWord wDb5 wEpKey EpochOff.claimedBids = 0 := by
  have hP := wSettle_post.2.2.2.2.2.2.2.2.2.1
  rw [wSettle_pre_ep EpochOff.claimedBids (by decide),
    wDb3_ep_word_eq (by decide) (Or.inr (by decide)), wDb2_ep_claimedBids] at hP
  exact (wDb5_cw (j := 1) (by decide) rfl (by decide) (hFit (by decide) wSettle_S1)).trans hP

/-- Concrete per-receipt quote-pot backing and bidder payout safety at `wDb5`. -/
theorem wDb5_receipt_safety :
    let e := dbEpoch wDb5 wEpKey [wBidRec]
    let b := (dbWord wDb5 wBidRec BidOff.amount).toNat
    e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
    e.payout b ≤ (dbWord wDb5 wCfgKey RewOff.pendingClaims).toNat ∧
    e.payout b ≤ (dbWord wDb5 wQuoteVault SPL_TOKEN_AMOUNT_OFF).toNat := by
  have hSafe := openRewardDbTrace_quote_and_escrow_safety wInitialInv wIdsDistinct wDb5_trace
  exact hSafe.2.2.1 (ep := wEpKey) (rc := wBidRec) (rs := [wBidRec]) List.mem_cons_self List.mem_cons_self

end Percolator.Verify.AbstractRewardOpenWitnessPost5

#print axioms Percolator.Verify.AbstractRewardOpenWitnessPost5.wDb5_trace
#print axioms Percolator.Verify.AbstractRewardOpenWitnessPost5.wDb5_receipt_safety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessPost5."
