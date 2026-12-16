import Percolator.Verify.AbstractRewardOpenWitnessStartStep
import Percolator.Verify.AbstractRewardOpenWitnessStartInst

/-!
Concrete real-funding witness (`openRewardDbTrace_real_funding_witness`, Issue `#151`) and full
post-state persistent `AccountDb` inventory `wDb2` for downstream Steps 3–6.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStart

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenForeign
open Percolator.Verify.AbstractRewardOpenOp1Slots Percolator.Verify.AbstractRewardOpenOp1Mask
open Percolator.Verify.AbstractRewardOpenTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStartStep
open Percolator.Verify.AbstractRewardOpenWitnessStartTx
open Percolator.Verify.AbstractRewardOpenWitnessStartClaim
open Percolator.Verify.AbstractRewardOpenWitnessStartInst

theorem wStart_exec :
    ∃ sPost, RewardModule.dispatch ACC_MEM_LO wS0 = .ok () sPost ∧
      sPost.readU64 ((wSlot 7).dataPtr + 64) = 510 ∧
      sPost.readU64 ((wSlot 0).dataPtr + RewOff.activeQuote) = 510 ∧
      sPost.readU64 ((wSlot 1).dataPtr + EpochOff.quotePot) = 510 ∧
      sPost.readU64 ((wSlot 6).dataPtr + 64) = 500 ∧
      sPost.readU64 ((wSlot 3).dataPtr + MktOff.rewardAccrued) = 0 ∧
      sPost.readU64 (wSlot 0 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 0 + ABI.accDataLenOffset) ∧
      sPost.readU64 (wSlot 1 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 1 + ABI.accDataLenOffset) ∧
      sPost.readU64 (wSlot 3 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 3 + ABI.accDataLenOffset) ∧
      sPost.readU64 (wSlot 6 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 6 + ABI.accDataLenOffset) ∧
      sPost.readU64 (wSlot 7 + ABI.accDataLenOffset) = wS0.readU64 (wSlot 7 + ABI.accDataLenOffset) :=
  startEpoch_linked_dispatch wStart_pre

noncomputable def wStartState : SvmState := Classical.choose wStart_exec
noncomputable def wDb2 : AccountDb := commitTx wDb1 wStartTx.metas wStartTx.signers wStartState
def wLayout2 : RewardDbLayout := wLayout0.start wEpKey

theorem wStart_succeeds : SucceedsLinked wStartTx wLayout0 wCoreProg wDb1 wDb2 :=
  ⟨rfl, wStartState, (Classical.choose_spec wStart_exec).1, rfl⟩

theorem wDb2_trace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout2 wDb2 :=
  .step (.step (.refl _ _) (.foreign wForeignStep))
    (.startEpoch wEpKey (by simp [wStartTx]) rfl (by simp [wLayout0]) rfl (by decide)
      wStart_bound wStart_succeeds)

theorem wDb2_inv : CompleteRewardDbInv wRewAuth wLayout2 wDb2 :=
  (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb2_trace).1

theorem wDb2_slot : wDb2.slot = 10 := rfl

theorem wDb1_inv : CompleteRewardDbInv wRewAuth wLayout0 wDb1 :=
  completeRewardDb_foreignStep_preserves_inv wInitialInv wForeignStep

theorem wDb2_frame_obs :
    Frame wDb1 wDb2 (edits1Linked wLayout0 wDb1 wEpKey) ∧
      Percolator.Verify.AbstractRewardOpenOp1Slots.D1Linked wLayout0 wDb1 wDb2 wEpKey :=
  mask1_and_obs1_linked wDb1_inv wIdsDistinct wStart_bound (by decide) rfl
    (Classical.choose_spec wStart_exec).1 rfl

theorem wDb2_unwritten {k : Pubkey} (h : metaIsWritable wStartTx.metas k = false) :
    wDb2.acctOrEmpty k = wDb1.acctOrEmpty k := by
  unfold Chain.acctOrEmpty wDb2
  rw [commitTx_not_writable_eq wDb1 wStartTx.metas wStartTx.signers wStartState h]

private theorem wDb2_unwritten2 {k : Pubkey} (h1 : metaIsWritable wStartTx.metas k = false)
    (h2 : metaIsWritable wTradeMetas k = false) : wDb2.acctOrEmpty k = wDb0.acctOrEmpty k := by
  rw [wDb2_unwritten h1]
  unfold Chain.acctOrEmpty wDb1
  rw [commitTx_not_writable_eq wDb0 wTradeMetas wTradeSigners wTradeState h2]

theorem wDb2_bidRec : wDb2.acctOrEmpty wBidRec = mkAcctLam wBidRec wProgId 100 wBidRecData :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_bidRec
theorem wDb2_bidder : wDb2.acctOrEmpty wBidder = mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_bidder
theorem wDb2_bTT : wDb2.acctOrEmpty wBidderTargetTok =
    mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510) :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_bTT
theorem wDb2_bQT : wDb2.acctOrEmpty wBidderQuoteTok =
    mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0) :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_bQT
theorem wDb2_esc : wDb2.acctOrEmpty wTargetEscrow =
    mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0) :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_te
theorem wDb2_tMint : wDb2.acctOrEmpty wTargetMint = mkAcct wTargetMint splTokenProgId wTargetMintData :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_tMint
theorem wDb2_qMint : wDb2.acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wQuoteMintData :=
  (wDb2_unwritten2 (by decide) (by decide)).trans wDb0_acct_qMint
theorem wDb2_rewAuth : wDb2.acctOrEmpty wRewAuth =
    { key := wRewAuth, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
  rw [wDb2_unwritten2 (by decide) (by decide)]
  rfl
theorem wDb2_splTok : wDb2.acctOrEmpty splTokenProgId =
    { key := splTokenProgId, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
  rw [wDb2_unwritten2 (by decide) (by decide)]
  rfl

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
  have hEq : s' = wStartState := (SvmStep.ok.inj (hD'.symm.trans (Classical.choose_spec wStart_exec).1)).2
  subst hEq
  exact ⟨hQV, hAct, hPot, hId, hVirt, hEnd, hPaid, hRoll, hL0, hL1, hL7⟩

private theorem wDb2_cw {j : Nat} (hj : j < 10) {k : Pubkey} (hk : (wStartTx.metas[j]'hj).key = k)
    (hw : metaIsWritable wStartTx.metas k = true)
    (hLenP : wStartState.readU64 (wSlot j + ABI.accDataLenOffset) = wS0.readU64 (wSlot j + ABI.accDataLenOffset))
    {off : UInt64} (hFit : off.toNat + 8 ≤ (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) :
    dbWord wDb2 k off = wStartState.readU64 ((wSlot j).dataPtr + off) := by
  have hLenK : wS0.readU64 (wSlot j + ABI.accDataLenOffset) = UInt64.ofNat (wDb1.acctOrEmpty k).data.size :=
    hk ▸ wSlot_len hj
  have hFitK : off.toNat + 8 ≤ (wDb1.acctOrEmpty k).data.size := by
    have hI := hk ▸ (wSlot_info hj).2.1
    have hU : UInt64.size = 2 ^ 64 := rfl
    rw [hLenK, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hFit
    exact hFit
  exact txSlot_commit_word (L := wLayout0) (c := wDb1) (tx := wStartTx) wStart_bounds
    hj (wStart_nd hj) hk hw (hLenP.trans hLenK) off hFitK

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
  (wDb2_cw (j := 0) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.cfgLen]
        decide)).trans wStartState_extra.2.1
theorem wDb2_cfg_rolloverQuote : dbWord wDb2 wCfgKey RewOff.rolloverQuote = 0 :=
  (wDb2_cw (j := 0) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.cfgLen]
        decide)).trans wStartState_extra.2.2.2.2.2.2.2.1

theorem wDb2_ep_owner : dbOwner wDb2 wEpKey = wProgId := (wDb2_inv.epochs.active wEpKey rfl).1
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
  (wDb2_cw (j := 1) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.1
theorem wDb2_ep_quotePot : dbWord wDb2 wEpKey EpochOff.quotePot = 510 :=
  (wDb2_cw (j := 1) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.1
theorem wDb2_ep_virtBids : dbWord wDb2 wEpKey EpochOff.virtBids = 510 :=
  (wDb2_cw (j := 1) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.2.1
theorem wDb2_ep_endSlot : dbWord wDb2 wEpKey EpochOff.endSlot = 21 :=
  (wDb2_cw (j := 1) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.1
    (by rw [wStart_pre.epLen]
        decide)).trans wStartState_extra.2.2.2.2.2.1
theorem wDb2_ep_quotePaid : dbWord wDb2 wEpKey EpochOff.quotePaid = 0 :=
  (wDb2_cw (j := 1) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.1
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
    byteArrayRead (dbData wDb2 wQuoteVault) i = byteArrayRead (wSplAcctData wQuoteMint wRewAuth 10) i := by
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
  (wDb2_cw (j := 7) (by decide) rfl (by decide) wStartState_extra.2.2.2.2.2.2.2.2.2.2
    (by rw [wStart_claimPre.destSz]
        decide)).trans wStartState_extra.1

theorem openRewardDbTrace_real_funding_witness :
    ∃ wDb2 : AccountDb,
      CompleteRewardDbInv wRewAuth wLayout0 wDb0 ∧
      wForeignKey ≠ wLayout0.quoteVaultKey ∧
      wForeignKey ≠ wLayout0.targetEscrowKey ∧
      wForeignKey ≠ wLayout0.cfgKey ∧
      wForeignKey ≠ wEpKey ∧
      dbData wDb1 wForeignKey ≠ dbData wDb0 wForeignKey ∧
      OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 (wLayout0.start wEpKey) wDb2 ∧
      CompleteRewardDbInv wRewAuth (wLayout0.start wEpKey) wDb2 ∧
      (dbWord wDb2 wQuoteVault SPL_TOKEN_AMOUNT_OFF).toNat =
        (dbWord wDb1 wQuoteVault SPL_TOKEN_AMOUNT_OFF).toNat + 500 ∧
      (dbWord wDb2 wCfgKey RewOff.activeQuote).toNat =
        (dbWord wDb1 wCfgKey RewOff.rolloverQuote).toNat + 500 ∧
      (dbWord wDb2 wEpKey EpochOff.quotePot).toNat = 510 ∧
      (dbWord wDb2 wDexVault SPL_TOKEN_AMOUNT_OFF).toNat + 500 =
        (dbWord wDb1 wDexVault SPL_TOKEN_AMOUNT_OFF).toNat ∧
      dbWord wDb2 wMktKey MktOff.rewardAccrued = 0 := by
  obtain ⟨_, hQV, hAct, hPot, hDV, hMkt, hL0, hL1, hL3, hL6, hL7⟩ := Classical.choose_spec wStart_exec
  have hDb1QV : dbWord wDb1 wQuoteVault SPL_TOKEN_AMOUNT_OFF = 10 :=
    wDb_word_eq (by
      unfold dbData
      rw [wDb1_qv]
      rfl) SPL_TOKEN_AMOUNT_OFF (by decide) 10 (by decide)
  have hDb1Roll : dbWord wDb1 wCfgKey RewOff.rolloverQuote = 10 :=
    wDb_word_eq (by
      unfold dbData
      rw [wDb1_cfg]
      rfl) RewOff.rolloverQuote (by decide) 10 (by decide)
  have hDb1DV : dbWord wDb1 wDexVault SPL_TOKEN_AMOUNT_OFF = 1000 :=
    wDb_word_eq (by
      unfold dbData
      rw [wDb1_dv]
      rfl) SPL_TOKEN_AMOUNT_OFF (by decide) 1000 (by decide)
  have hWDV := (wDb2_cw (j := 6) (by decide) rfl (by decide) hL6 (by
    rw [wStart_claimPre.vaultSz]
    decide)).trans hDV
  have hWMkt := (wDb2_cw (j := 3) (by decide) rfl (by decide) hL3 (by
    rw [wStart_claimPre.mktLen]
    decide)).trans hMkt
  refine ⟨wDb2, wInitialInv, by decide, by decide, by decide, by decide,
    wForeignMutated, wDb2_trace, wDb2_inv, ?_, ?_, ?_, ?_, hWMkt⟩
  · change (dbWord wDb2 wQuoteVault 64).toNat = _
    rw [wDb2_qv_amount, hDb1QV]
    decide
  · rw [wDb2_cfg_activeQuote, hDb1Roll]
    decide
  · rw [wDb2_ep_quotePot]
    decide
  · change (dbWord wDb2 wDexVault 64).toNat + 500 = _
    have hWDV' : dbWord wDb2 wDexVault 64 = 500 := hWDV
    rw [hWDV', hDb1DV]
    decide

end Percolator.Verify.AbstractRewardOpenWitnessStart

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStart.openRewardDbTrace_real_funding_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStart."
