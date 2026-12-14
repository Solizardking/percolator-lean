import Percolator.Verify.TypedRewardOpenWitnessBid

/-!
Executes and commits compiled `RewardModule.dispatch` Op 2 (`SubmitBid`, `amount = 510`)
on `wDb2 → wDb3` under `SucceedsLinked`, proves `OpenRewardDbTrace` and `CompleteRewardDbInv`
on `wDb3`, and exports the complete persistent `AccountDb` field inventory of `wDb3`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessPost3

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedOp2
open Percolator.Verify.TypedRewardOpenTrace
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessBidFwd
open Percolator.Verify.TypedRewardOpenWitnessBidTx
open Percolator.Verify.TypedRewardOpenWitnessBid

theorem wBid_exec :
    ∃ sPost, RewardModule.dispatch ACC_MEM_LO wBidS0 = .ok () sPost ∧
      MemStackOr wBidS0 sPost (fun x => inSpan (wBidSlot 2).dataPtr 120 x ∨
        inSpan ((wBidSlot 1).dataPtr + EpochOff.totalBids) 8 x ∨
        transferBalanceWrites (wBidSlot 4) (wBidSlot 5) x) ∧
      splBalance sPost (wBidSlot 4) = splBalance wBidS0 (wBidSlot 4) - 510 ∧
      splBalance sPost (wBidSlot 5) = splBalance wBidS0 (wBidSlot 5) + 510 ∧
      sPost.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) =
        wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) + 510 ∧
      sPost.readU32 ((wBidSlot 2).dataPtr + BidOff.magic) = MAGIC_BID ∧
      readPubkey sPost ((wBidSlot 2).dataPtr + BidOff.cfg) = accKey wBidS0 (wBidSlot 0) ∧
      readPubkey sPost ((wBidSlot 2).dataPtr + BidOff.epochAcc) = accKey wBidS0 (wBidSlot 1) ∧
      readPubkey sPost ((wBidSlot 2).dataPtr + BidOff.bidder) = accKey wBidS0 (wBidSlot 3) ∧
      sPost.readU64 ((wBidSlot 2).dataPtr + BidOff.epochId) =
        wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.epochId) ∧
      sPost.readU64 ((wBidSlot 2).dataPtr + BidOff.amount) = 510 :=
  bid_dispatch_fresh_exists wBid_pre

noncomputable def wBidState : SvmState := Classical.choose wBid_exec
noncomputable def wBidStateL : SvmState :=
  setLink (rewardLinkedCpi wCoreProg) [pubkeyToBytes wCoreProg] wBidState
noncomputable def wDb3 : AccountDb := commitTx wDb2 wBidTx.metas wBidTx.signers wBidStateL
def wLayout3 : RewardDbLayout := wLayout2.bid wBidRec

theorem wBidStateL_mem : wBidStateL.mem = wBidState.mem := rfl

theorem wBid_dispatch_linked :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked wBidTx wLayout2 wCoreProg wDb2) =
      .ok () wBidStateL := by
  have hEq := dispatch_linked_eq_op2 wDb2_inv wIdsDistinct wBid_bound (by decide)
  rw [hEq, (Classical.choose_spec wBid_exec).1]
  rfl

theorem wBid_succeeds : SucceedsLinked wBidTx wLayout2 wCoreProg wDb2 wDb3 :=
  ⟨rfl, wBidStateL, wBid_dispatch_linked, rfl⟩

theorem wDb3_trace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout3 wDb3 :=
  .step wDb2_trace (.submitBid wEpKey wBidRec (by decide) rfl rfl rfl (by decide)
    wBid_bound wBid_succeeds)

theorem wDb3_inv : CompleteRewardDbInv wRewAuth wLayout3 wDb3 :=
  (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb3_trace).1

theorem wDb3_slot : wDb3.slot = 10 := rfl

theorem wDb3_unwritten {k : Pubkey} (h : metaIsWritable wBidTx.metas k = false) :
    wDb3.acctOrEmpty k = wDb2.acctOrEmpty k := by
  unfold Chain.acctOrEmpty wDb3
  rw [commitTx_not_writable_eq wDb2 wBidTx.metas wBidTx.signers wBidStateL h]

theorem wDb3_cfg : wDb3.acctOrEmpty wCfgKey = wDb2.acctOrEmpty wCfgKey := wDb3_unwritten (by decide)
theorem wDb3_qv : wDb3.acctOrEmpty wQuoteVault = wDb2.acctOrEmpty wQuoteVault := wDb3_unwritten (by decide)
theorem wDb3_tMint : wDb3.acctOrEmpty wTargetMint = wDb2.acctOrEmpty wTargetMint := wDb3_unwritten (by decide)
theorem wDb3_qMint : wDb3.acctOrEmpty wQuoteMint = wDb2.acctOrEmpty wQuoteMint := wDb3_unwritten (by decide)
theorem wDb3_bQT : wDb3.acctOrEmpty wBidderQuoteTok = wDb2.acctOrEmpty wBidderQuoteTok := wDb3_unwritten (by decide)
theorem wDb3_bidder : wDb3.acctOrEmpty wBidder = wDb2.acctOrEmpty wBidder := wDb3_unwritten (by decide)
theorem wDb3_rewAuth : wDb3.acctOrEmpty wRewAuth = wDb2.acctOrEmpty wRewAuth := wDb3_unwritten (by decide)
theorem wDb3_splTok : wDb3.acctOrEmpty splTokenProgId = wDb2.acctOrEmpty splTokenProgId := wDb3_unwritten (by decide)

theorem wBid_mem_outside {x : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ x.toNat)
    (h2 : ¬ inSpan (wBidSlot 2).dataPtr 120 x)
    (h1 : ¬ inSpan ((wBidSlot 1).dataPtr + EpochOff.totalBids) 8 x)
    (h4 : ¬ inSpan ((wBidSlot 4).dataPtr + 64) 8 x)
    (h5 : ¬ inSpan ((wBidSlot 5).dataPtr + 64) 8 x) :
    wBidStateL.mem x = wBidS0.mem x := by
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact (Classical.choose_spec wBid_exec).2.1 x fun h => by
    rcases h with hLo | hA | hB | (hC | hD)
    · omega
    · exact h2 hA
    · exact h1 hB
    · exact h4 hC
    · exact h5 hD

private theorem hFitS {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem wBid_hdr_unchanged {j : Nat} (hj : j < 8) (off : UInt64) (ho : off.toNat + 8 ≤ 88) :
    wBidStateL.readU64 (wBidSlot j + off) = wBidS0.readU64 (wBidSlot j + off) := by
  dsimp only [wBidSlot]
  have hIj := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hP : (V wBidTx wDb2 j + off).toNat = (V wBidTx wDb2 j).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
  unfold inSpanNat at hx
  have hDisj (k : Nat) (hk : k < 8) (dOff w : UInt64)
      (hInK : dOff.toNat + w.toNat ≤ (wDb2.acctOrEmpty (wBidTx.metas[k]'hk).key).data.size) :
      ¬ inSpan ((wBidSlot k).dataPtr + dOff) w x := by
    intro hIn
    dsimp only [wBidSlot] at hIn
    have hIk := txSlot_info (L := wLayout2) wBid_bounds hk (wBid_nd hk)
    have hDk : (V wBidTx wDb2 k).dataPtr.toNat = (V wBidTx wDb2 k).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hAk : ((V wBidTx wDb2 k).dataPtr + dOff).toNat = (V wBidTx wDb2 k).dataPtr.toNat + dOff.toNat :=
      u64_add_toNat_noWrap (by omega)
    unfold inSpan at hIn
    by_cases hEq : j = k
    · subst hEq
      omega
    · have hD := txSlot_disj wBid_bounds hj hk hEq (wBid_nd hj) (wBid_nd hk)
      omega
  have hD2 : ¬ inSpan (wBidSlot 2).dataPtr 120 x := by
    rw [← u64_add_0 (wBidSlot 2).dataPtr]
    exact hDisj 2 (by decide) 0 120 (hFitS (by decide) wBid_S2)
  exact wBid_mem_outside (by omega) hD2
    (hDisj 1 (by decide) EpochOff.totalBids 8 (hFitS (by decide) wBid_S1))
    (hDisj 4 (by decide) 64 8 (hFitS (by decide) wBid_S4))
    (hDisj 5 (by decide) 64 8 (hFitS (by decide) wBid_S5))

private theorem wBid_len_eq {j : Nat} (hj : j < 8) :
    wBidStateL.readU64 (wBidSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size :=
  (wBid_hdr_unchanged hj ABI.accDataLenOffset (by decide)).trans
    (txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)).2.2.2.2.2.2.1

theorem wDb3_bTT_amount : dbWord wDb3 wBidderTargetTok 64 = 0 := by
  have h := txSlot_commit_word (L := wLayout2) (sPost := wBidStateL) wBid_bounds (j := 4)
    (by decide) (wBid_nd (by decide)) rfl (by decide) (wBid_len_eq (j := 4) (by decide)) 64
    (hFitS (by decide) wBid_S4)
  have hBal : wBidStateL.readU64 ((wBidSlot 4).dataPtr + 64) = splBalance wBidS0 (wBidSlot 4) - 510 :=
    (Classical.choose_spec wBid_exec).2.2.1
  have hD4 : dbData wDb2 wBidderTargetTok = wSplAcctData wTargetMint wBidder 510 := by
    unfold dbData
    rw [wDb2_bTT]
    rfl
  have hPre : splBalance wBidS0 (wBidSlot 4) = 510 := by
    unfold splBalance
    rw [txSlot_u64 (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide))
      SPL_TOKEN_AMOUNT_OFF (hFitS (by decide) wBid_S4)]
    exact wDb_word_eq hD4 SPL_TOKEN_AMOUNT_OFF (by decide) 510 (by decide)
  exact h.trans (hBal.trans (congrArg (· - 510) hPre))

theorem wDb3_esc_amount : dbWord wDb3 wTargetEscrow 64 = 510 := by
  have h := txSlot_commit_word (L := wLayout2) (sPost := wBidStateL) wBid_bounds (j := 5)
    (by decide) (wBid_nd (by decide)) rfl (by decide) (wBid_len_eq (j := 5) (by decide)) 64
    (hFitS (by decide) wBid_S5)
  have hBal : wBidStateL.readU64 ((wBidSlot 5).dataPtr + 64) = splBalance wBidS0 (wBidSlot 5) + 510 :=
    (Classical.choose_spec wBid_exec).2.2.2.1
  have hD5 : dbData wDb2 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
    unfold dbData
    rw [wDb2_esc]
    rfl
  have hPre : splBalance wBidS0 (wBidSlot 5) = 0 := by
    unfold splBalance
    rw [txSlot_u64 (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
      SPL_TOKEN_AMOUNT_OFF (hFitS (by decide) wBid_S5)]
    exact wDb_word_eq hD5 SPL_TOKEN_AMOUNT_OFF (by decide) 0 (by decide)
  exact h.trans (hBal.trans ((congrArg (· + 510) hPre).trans (by decide)))

theorem wDb3_ep_totalBids : dbWord wDb3 wEpKey EpochOff.totalBids = 510 := by
  have h := txSlot_commit_word (L := wLayout2) (sPost := wBidStateL) wBid_bounds (j := 1)
    (by decide) (wBid_nd (by decide)) rfl (by decide) (wBid_len_eq (j := 1) (by decide))
    EpochOff.totalBids (hFitS (by decide) wBid_S1)
  have hTot : wBidStateL.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) =
      wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) + 510 :=
    (Classical.choose_spec wBid_exec).2.2.2.2.1
  have hPre : wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) = 0 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
      EpochOff.totalBids (hFitS (by decide) wBid_S1)).trans wDb2_ep_totalBids
  exact h.trans (hTot.trans ((congrArg (· + 510) hPre).trans (by decide)))

theorem wDb3_bidRec_amount : dbWord wDb3 wBidRec BidOff.amount = 510 :=
  (txSlot_commit_word (L := wLayout2) (sPost := wBidStateL) wBid_bounds (j := 2)
    (by decide) (wBid_nd (by decide)) rfl (by decide) (wBid_len_eq (j := 2) (by decide))
    BidOff.amount (hFitS (by decide) wBid_S2)).trans (Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.2.2.2

theorem wDb3_bidRec_epochId : dbWord wDb3 wBidRec BidOff.epochId = 1 := by
  have h := txSlot_commit_word (L := wLayout2) (sPost := wBidStateL) wBid_bounds (j := 2)
    (by decide) (wBid_nd (by decide)) rfl (by decide) (wBid_len_eq (j := 2) (by decide))
    BidOff.epochId (hFitS (by decide) wBid_S2)
  have hId : wBidStateL.readU64 ((wBidSlot 2).dataPtr + BidOff.epochId) =
      wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.epochId) :=
    (Classical.choose_spec wBid_exec).2.2.2.2.2.2.2.2.2.1
  have hEp1 : wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.epochId) = 1 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
      EpochOff.epochId (hFitS (by decide) wBid_S1)).trans wDb2_ep_epochId
  exact h.trans (hId.trans hEp1)

theorem wDb3_slot_acct {j : Nat} {k : Pubkey} (hj : j < 8)
    (hk : (wBidTx.metas[j]'hj).key = k) (hw : metaIsWritable wBidTx.metas k = true) :
    wDb3.acctOrEmpty k =
      readChainAcctFromSlot wBidStateL k (wBidSlot j) (wDb2.acctOrEmpty k).executable := by
  unfold Chain.acctOrEmpty wDb3
  rw [commitTx_writable_at_slot wDb2 wBidTx.metas wBidTx.signers wBidStateL hw
    (j := j) hj hk (wBid_nd hj)]
  rfl

theorem wBid_len_toNat {j : Nat} (hj : j < 8) :
    (wBidStateL.readU64 (wBidSlot j + ABI.accDataLenOffset)).toNat =
      (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size := by
  rw [wBid_len_eq hj]
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hU : UInt64.size = 2 ^ 64 := rfl
  exact UInt64.toNat_ofNat_of_lt (by omega)

private theorem wDb3_slot_owner {j : Nat} {k : Pubkey} (hj : j < 8)
    (hk : (wBidTx.metas[j]'hj).key = k) (hw : metaIsWritable wBidTx.metas k = true) :
    (wDb3.acctOrEmpty k).owner = (wDb2.acctOrEmpty k).owner := by
  rw [wDb3_slot_acct hj hk hw, readChainAcctFromSlot_owner]
  unfold readPubkey
  have hO (kOff : UInt64) (hK : kOff.toNat + 8 ≤ 32) :
      wBidStateL.readU64 ((wBidSlot j).ownerPtr + kOff) = wBidS0.readU64 ((wBidSlot j).ownerPtr + kOff) := by
    have h40 : (wBidSlot j).ownerPtr + kOff = wBidSlot j + (40 + kOff) := by
      unfold AccountView.ownerPtr
      rw [u64_add_assoc]
    rw [h40]
    exact wBid_hdr_unchanged hj (40 + kOff) (by
      have h40' : (40 : UInt64).toNat = 40 := rfl
      have hA : ((40 : UInt64) + kOff).toNat = 40 + kOff.toNat := u64_add_toNat_noWrap (by omega)
      omega)
  have hO0 : wBidStateL.readU64 (wBidSlot j).ownerPtr = wBidS0.readU64 (wBidSlot j).ownerPtr := by
    rw [← u64_add_0 (wBidSlot j).ownerPtr]
    exact hO 0 (by decide)
  rw [hO0, hO 8 (by decide), hO 16 (by decide), hO 24 (by decide)]
  have hOw := (txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)).2.2.2.2.1
  rw [hk] at hOw
  exact hOw

theorem wDb3_bidRec_lamports : (wDb3.acctOrEmpty wBidRec).lamports = 100 := by
  rw [wDb3_slot_acct (j := 2) (k := wBidRec) (by decide) rfl (by decide), readChainAcctFromSlot_lamports,
    wBid_hdr_unchanged (j := 2) (by decide) ABI.accLamportsOffset (by decide),
    (txSlot_info (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide))).2.2.2.2.2.1]
  change (wDb2.acctOrEmpty wBidRec).lamports = 100
  rw [wDb2_bidRec]
  rfl

theorem wDb3_ep_owner : (wDb3.acctOrEmpty wEpKey).owner = wProgId :=
  (wDb3_slot_owner (j := 1) (k := wEpKey) (by decide) rfl (by decide)).trans wDb2_ep_owner

theorem wDb3_ep_size : (wDb3.acctOrEmpty wEpKey).data.size = 112 := by
  rw [wDb3_slot_acct (j := 1) (k := wEpKey) (by decide) rfl (by decide), readChainAcctFromSlot_size,
    wBid_len_toNat (j := 1) (by decide)]
  exact wBid_S1

theorem wDb3_esc_owner : (wDb3.acctOrEmpty wTargetEscrow).owner = splTokenProgId :=
  (wDb3_slot_owner (j := 5) (k := wTargetEscrow) (by decide) rfl (by decide)).trans (by
    change (wDb2.acctOrEmpty wTargetEscrow).owner = splTokenProgId
    rw [wDb2_esc]
    rfl)

theorem wDb3_esc_size : (wDb3.acctOrEmpty wTargetEscrow).data.size = 165 := by
  rw [wDb3_slot_acct (j := 5) (k := wTargetEscrow) (by decide) rfl (by decide), readChainAcctFromSlot_size,
    wBid_len_toNat (j := 5) (by decide)]
  exact wBid_S5

theorem wDb3_bidRec_owner : (wDb3.acctOrEmpty wBidRec).owner = wProgId :=
  (wDb3_slot_owner (j := 2) (k := wBidRec) (by decide) rfl (by decide)).trans (by
    change (wDb2.acctOrEmpty wBidRec).owner = wProgId
    rw [wDb2_bidRec]
    rfl)

theorem wDb3_bidRec_size : (wDb3.acctOrEmpty wBidRec).data.size = 120 := by
  rw [wDb3_slot_acct (j := 2) (k := wBidRec) (by decide) rfl (by decide), readChainAcctFromSlot_size,
    wBid_len_toNat (j := 2) (by decide)]
  exact wBid_S2

end Percolator.Verify.TypedRewardOpenWitnessPost3

#print axioms Percolator.Verify.TypedRewardOpenWitnessPost3.wDb3_trace
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost3.wDb3_esc_amount
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessPost3."
