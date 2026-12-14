import Percolator.Verify.TypedRewardOpenWitness

/-!
Exact persistent `AccountDb` field inventory for `wDb2` (after real Core Op 11 `Trade` +
linked `StartEpoch` Op 1 / Core Op 21 `ClaimReward`), supplying every readback needed by
the downstream `SubmitBid` (Op 2), `SettleEpoch` (Op 3), and `ClaimQuote` (Op 4) witnesses.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessPost2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedOp1Slots
open Percolator.Verify.TypedRewardLinkedOp1Mask
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessTrade
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitnessStart
open Percolator.Verify.TypedRewardOpenWitnessClaim
open Percolator.Verify.TypedRewardOpenWitnessInst
open Percolator.Verify.TypedRewardOpenWitnessSpans
open Percolator.Verify.TypedRewardOpenWitnessStartPre
open Percolator.Verify.TypedRewardOpenWitness

theorem wDb2_slot : wDb2.slot = 10 := rfl

theorem wDb1_inv : CompleteRewardDbInv wRewAuth wLayout0 wDb1 :=
  TypedRewardForeignPres.completeRewardDb_foreignStep_preserves_inv wInitialInv wForeignStep

theorem wDb2_frame_obs :
    Frame wDb1 wDb2 (edits1Linked wLayout0 wDb1 wEpKey) ∧ D1Linked wLayout0 wDb1 wDb2 wEpKey :=
  mask1_and_obs1_linked wDb1_inv wIdsDistinct wStart_bound (by decide) rfl
    (Classical.choose_spec wStart_exec).1 rfl

theorem wDb2_unwritten {k : Pubkey} (h : metaIsWritable wStartTx.metas k = false) :
    wDb2.acctOrEmpty k = wDb1.acctOrEmpty k := by
  unfold Chain.acctOrEmpty wDb2
  rw [commitTx_not_writable_eq wDb1 wStartTx.metas wStartTx.signers wStartState h]

private theorem wDb1_of_trade_unwritten {k : Pubkey} (h : metaIsWritable wTradeMetas k = false) :
    wDb1.acctOrEmpty k = wDb0.acctOrEmpty k := by
  unfold Chain.acctOrEmpty wDb1
  rw [commitTx_not_writable_eq wDb0 wTradeMetas wTradeSigners wTradeState h]

theorem wDb2_bidRec :
    wDb2.acctOrEmpty wBidRec = mkAcctLam wBidRec wProgId 100 wBidRecData :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_bidRec)

theorem wDb2_bidder :
    wDb2.acctOrEmpty wBidder = mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_bidder)

theorem wDb2_bTT :
    wDb2.acctOrEmpty wBidderTargetTok =
      mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510) :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_bTT)

theorem wDb2_bQT :
    wDb2.acctOrEmpty wBidderQuoteTok =
      mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0) :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_bQT)

theorem wDb2_esc :
    wDb2.acctOrEmpty wTargetEscrow =
      mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0) :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_te)

theorem wDb2_tMint :
    wDb2.acctOrEmpty wTargetMint = mkAcct wTargetMint splTokenProgId wTargetMintData :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_tMint)

theorem wDb2_qMint :
    wDb2.acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wQuoteMintData :=
  (wDb2_unwritten (by decide)).trans ((wDb1_of_trade_unwritten (by decide)).trans wDb0_acct_qMint)

theorem wDb2_rewAuth :
    wDb2.acctOrEmpty wRewAuth =
      { key := wRewAuth, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
  rw [wDb2_unwritten (by decide), wDb1_of_trade_unwritten (by decide)]
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem wDb2_splTok :
    wDb2.acctOrEmpty splTokenProgId =
      { key := splTokenProgId, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
  rw [wDb2_unwritten (by decide), wDb1_of_trade_unwritten (by decide)]
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem wStartState_extra :
    wStartState.readU64 ((wSlot 7).dataPtr + 64) = 510 ∧
    wStartState.readU64 ((wSlot 0).dataPtr + RewOff.activeQuote) = 510 ∧
    wStartState.readU64 ((wSlot 1).dataPtr + EpochOff.quotePot) = 510 ∧
    wStartState.readU64 ((wSlot 1).dataPtr + EpochOff.epochId) = 1 ∧
    wStartState.readU64 ((wSlot 1).dataPtr + EpochOff.virtBids) = 510 ∧
    wStartState.readU64 ((wSlot 1).dataPtr + EpochOff.endSlot) = 21 ∧
    wStartState.readU64 ((wSlot 1).dataPtr + EpochOff.quotePaid) = 0 ∧
    wStartState.readU64 ((wSlot 0).dataPtr + RewOff.rolloverQuote) = 0 ∧
    wStartState.readU64 (wSlot 0 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 0 + ABI.accDataLenOffset) ∧
    wStartState.readU64 (wSlot 1 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 1 + ABI.accDataLenOffset) ∧
    wStartState.readU64 (wSlot 7 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 7 + ABI.accDataLenOffset) := by
  obtain ⟨s', hD', hQV, hAct, hPot, _, _, hL0, hL1, _, _, hL7, hId, hVirt, hEnd, hPaid, hRoll⟩ :=
    startEpoch_linked_dispatch_full wStart_pre
  have hEq : s' = wStartState :=
    (SvmStep.ok.inj (hD'.symm.trans (Classical.choose_spec wStart_exec).1)).2
  subst hEq
  exact ⟨hQV, hAct, hPot, hId, hVirt, hEnd, hPaid, hRoll, hL0, hL1, hL7⟩

private theorem wDb2_commit_word (j : Nat) (hj : j < 10) (k : Pubkey)
    (hk : (wStartTx.metas[j]'hj).key = k) (hw : metaIsWritable wStartTx.metas k = true)
    (off : UInt64)
    (hLenP : wStartState.readU64 (wSlot j + ABI.accDataLenOffset) =
      wS0.readU64 (wSlot j + ABI.accDataLenOffset))
    (hFit : off.toNat + 8 ≤ (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) :
    dbWord wDb2 k off = wStartState.readU64 ((wSlot j).dataPtr + off) := by
  have hC := commitTx_writable_at_slot wDb1 wStartTx.metas wStartTx.signers wStartState hw hj hk
    (wStart_nd hj)
  have hLb := (wSlot_lenBound hj).1
  have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  have hLenP' : (wStartState.readU64 (wSlot j + ABI.accDataLenOffset)).toNat =
      (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat := congrArg UInt64.toNat hLenP
  have hR := readChainAcctFromSlot_readU64 wStartState k (wSlot j) (wDb1.acctOrEmpty k).executable
    off.toNat (by omega) (by omega)
  rw [hEq] at hR
  unfold dbWord dbData Chain.acctOrEmpty
  dsimp only [wDb2]
  rw [hC]
  exact hR

theorem wDb2_cfg_owner : dbOwner wDb2 wCfgKey = wProgId := wDb2_inv.accounting.binding.cfgOwner
theorem wDb2_cfg_size : (dbData wDb2 wCfgKey).size = 400 := by
  rw [wDb2_frame_obs.1.size wCfgKey]
  unfold dbData
  rw [wDb1_cfg]
  exact baOfFn_size 400 wCfgFn

theorem wDb2_cfg_byte {i : Nat} (hi : i < 296 ∨ 376 ≤ i) :
    byteArrayRead (dbData wDb2 wCfgKey) i = byteArrayRead wCfgData i := by
  have hF := wDb2_frame_obs.1.byte (k := wCfgKey) (i := i) fun hw => by
    rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, a1, a2⟩ | hE
    · exact h1 wDb1_inv.accounting.binding.cfgOwner
    · exact (by decide : wCfgKey ≠ wQuoteVault) h1
    · exact (by decide : wCfgKey ≠ wTargetEscrow) h1
    · omega
    · exact (by decide : wCfgKey ≠ wEpKey) hE
  rw [hF]
  unfold dbData
  rw [wDb1_cfg]
  rfl

theorem wDb2_cfg_activeEpochAcc : dbPubkey wDb2 wCfgKey RewOff.activeEpochAcc = wEpKey :=
  wDb2_frame_obs.2.2.2.2.2.2.1

theorem wDb2_cfg_activeQuote : dbWord wDb2 wCfgKey RewOff.activeQuote = 510 :=
  (wDb2_commit_word 0 (by decide) wCfgKey rfl (by decide) RewOff.activeQuote wStartState_extra.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.cfgLen]
        decide)).trans wStartState_extra.2.1

theorem wDb2_cfg_rolloverQuote : dbWord wDb2 wCfgKey RewOff.rolloverQuote = 0 :=
  (wDb2_commit_word 0 (by decide) wCfgKey rfl (by decide) RewOff.rolloverQuote wStartState_extra.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.cfgLen]
        decide)).trans wStartState_extra.2.2.2.2.2.2.2.1

theorem wDb2_ep_owner : dbOwner wDb2 wEpKey = wProgId :=
  (wDb2_inv.epochs.active wEpKey rfl).1

theorem wDb2_ep_size : (dbData wDb2 wEpKey).size = 112 := by
  rw [wDb2_frame_obs.1.size wEpKey]
  unfold dbData
  rw [wDb1_ep]
  exact baOfFn_size 112 (fun _ => 0)

theorem wDb2_ep_magic : (dbWord wDb2 wEpKey EpochOff.magic).toUInt32 = MAGIC_EPOCH :=
  (wDb2_inv.epochs.active wEpKey rfl).2.1

theorem wDb2_ep_settled : dbByte wDb2 wEpKey EpochOff.settled = 0 :=
  (wDb2_inv.epochs.active wEpKey rfl).2.2.2.1

theorem wDb2_ep_cfg : dbPubkey wDb2 wEpKey EpochOff.cfg = wCfgKey :=
  (wDb2_inv.epochs.active wEpKey rfl).2.2.1

theorem wDb2_ep_epochId : dbWord wDb2 wEpKey EpochOff.epochId = 1 :=
  (wDb2_commit_word 1 (by decide) wEpKey rfl (by decide) EpochOff.epochId wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.1

theorem wDb2_ep_quotePot : dbWord wDb2 wEpKey EpochOff.quotePot = 510 :=
  (wDb2_commit_word 1 (by decide) wEpKey rfl (by decide) EpochOff.quotePot wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.1

theorem wDb2_ep_virtBids : dbWord wDb2 wEpKey EpochOff.virtBids = 510 :=
  (wDb2_commit_word 1 (by decide) wEpKey rfl (by decide) EpochOff.virtBids wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.2.1

theorem wDb2_ep_endSlot : dbWord wDb2 wEpKey EpochOff.endSlot = 21 :=
  (wDb2_commit_word 1 (by decide) wEpKey rfl (by decide) EpochOff.endSlot wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.2.2.1

theorem wDb2_ep_quotePaid : dbWord wDb2 wEpKey EpochOff.quotePaid = 0 :=
  (wDb2_commit_word 1 (by decide) wEpKey rfl (by decide) EpochOff.quotePaid wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.2.2.2.1

theorem wDb2_ep_totalBids : dbWord wDb2 wEpKey EpochOff.totalBids = 0 :=
  UInt64.toNat_inj.mp wDb2_frame_obs.2.2.2.2.2.2.2.2.1

theorem wDb2_ep_claimedBids : dbWord wDb2 wEpKey EpochOff.claimedBids = 0 :=
  UInt64.toNat_inj.mp wDb2_frame_obs.2.2.2.2.2.2.2.2.2.1

theorem wDb2_ep_claimedQuote : dbWord wDb2 wEpKey EpochOff.claimedQuote = 0 :=
  UInt64.toNat_inj.mp wDb2_frame_obs.2.2.2.2.2.2.2.2.2.2.1

theorem wDb2_qv_owner : dbOwner wDb2 wQuoteVault = splTokenProgId := by
  rw [wDb2_frame_obs.1.owner wQuoteVault]
  unfold dbOwner
  rw [wDb1_qv]
  rfl

theorem wDb2_qv_size : (dbData wDb2 wQuoteVault).size = 165 := by
  rw [wDb2_frame_obs.1.size wQuoteVault]
  unfold dbData
  rw [wDb1_qv]
  unfold wSplAcctData
  exact baOfFn_size 165 _

theorem wDb2_qv_byte {i : Nat} (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData wDb2 wQuoteVault) i =
      byteArrayRead (wSplAcctData wQuoteMint wRewAuth 10) i := by
  have hF := wDb2_frame_obs.1.byte (k := wQuoteVault) (i := i) fun hw => by
    rcases hw with (⟨_, h1, _⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩) | ⟨h1, _⟩ | hE
    · exact h1 rfl
    · omega
    · omega
    · exact (by decide : wQuoteVault ≠ wCfgKey) h1
    · exact (by decide : wQuoteVault ≠ wEpKey) hE
  rw [hF]
  unfold dbData
  rw [wDb1_qv]
  rfl

theorem wDb2_qv_amount : dbWord wDb2 wQuoteVault 64 = 510 :=
  (wDb2_commit_word 7 (by decide) wQuoteVault rfl (by decide) 64 wStartState_extra.2.2.2.2.2.2.2.2.2.2
    (by rw [wStart_claimPre.destSz]
        decide)).trans wStartState_extra.1

end Percolator.Verify.TypedRewardOpenWitnessPost2

#print axioms Percolator.Verify.TypedRewardOpenWitnessPost2.wDb2_ep_endSlot
#print axioms Percolator.Verify.TypedRewardOpenWitnessPost2.wDb2_qv_amount
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessPost2."
