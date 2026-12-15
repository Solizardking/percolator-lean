import Percolator.Verify.AbstractRewardOpenWitnessPost6

/-!
Full end-to-end 6-step concrete non-vacuity witness for Percolator Issue `#151`:
1. `wDb0 → wDb1`: Real compiled Percolator Core Op 11 (`Trade`, `tradeFeeBps = 500`) executed
   via `Core.dispatch` and `ProgramAgaveStep` on a `DexBucketsConserved`-consistent world,
   debiting trader capital (`1000 → 500`), accruing `500` real trading fees
   (`mkt.rewardAccrued = 500`, `dex.totalRewards = 500`, `wDexVault = 1000` unchanged,
   `DexBucketsConserved` preserved), and satisfying `RewardDbForeignStep`.
2. `wDb1 → wDb2`: Compiled `RewardModule.dispatch` Op 1 (`StartEpoch`) invoking linked compiled
   `Percolator.Core.dispatch` Op 21 (`ClaimReward`) + SPL `TransferChecked`, pulling `500` real
   trading fees from `wDexVault` (`1000 → 500`) into `wQuoteVault` (`10 → 510`), setting
   `activeQuote = 510`, `rolloverQuote = 0`, `ep.quotePot = 510`, and draining
   `mkt.rewardAccrued` (`500 → 0`).
3. `wDb2 → wDb3`: Compiled `RewardModule.dispatch` Op 2 (`SubmitBid`, `amount = 510`), debiting
   `wBidderTargetTok` (`510 → 0`), crediting `wTargetEscrow` (`0 → 510`), advancing
   `ep.totalBids` (`0 → 510`), and writing `wBidRec.amount = 510`.
4. `wDb3 → wDb4`: Monotonic slot advance `slot := 21` (`≥ ep.endSlot = 21`).
5. `wDb4 → wDb5`: Compiled `RewardModule.dispatch` Op 3 (`SettleEpoch`, `burnMode = 0`, SPL Burn),
   setting `ep.settled = 1`, `ep.quotePaid = 255`, `cfg.activeQuote = 0`, `cfg.rolloverQuote = 255`,
   `cfg.pendingClaims = 255`, committing SPL burn escrow debit (`wTargetEscrow: 510 → 0`) and
   target mint supply reduction (`wTargetMint: 1000 → 490`), and certifying concrete per-receipt
   payout safety on `wDb5`.
6. `wDb5 → wDb6`: Compiled `RewardModule.dispatch` Op 4 (`ClaimQuote`), committing bidder quote
   SPL payout credit (`wBidderQuoteTok: 0 → 255`), Reward quote vault debit
   (`wQuoteVault: 510 → 255`), receipt closure (`MAGIC_CLOSED`, lamports `0`), bidder rent refund
   (`1000 → 1100`), `cfg.pendingClaims = 0`, `cfg.rolloverQuote = 255`, `ep.claimedBids = 510`,
   and `ep.claimedQuote = 255`, with `OpenRewardDbTrace` and `CompleteRewardDbInv` at `wDb6`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessFull

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.RewardModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenTrace
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessStartPre
open Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx
open Percolator.Verify.AbstractRewardOpenWitnessPost5
open Percolator.Verify.AbstractRewardOpenWitnessSettleBurn
open Percolator.Verify.AbstractRewardOpenWitnessClaimQExec
open Percolator.Verify.AbstractRewardOpenWitnessPost6

/-- **Full 6-Step Real-Funding + Bidder Lifecycle Witness (Issue `#151`)**:
Combines real compiled Core Op 11 trading-fee accrual (`DexBucketsConserved` preserved), linked
`StartEpoch` (Core Op 21 `ClaimReward` pull), compiled `SubmitBid`, slot advance, compiled
`SettleEpoch` (SPL Burn with committed escrow & mint-supply debits), and compiled `ClaimQuote`
(committed bidder quote SPL payout credit, vault debit, receipt closure, and rent refund) into
a single concrete `OpenRewardDbTrace` preserving `CompleteRewardDbInv` end-to-end. -/
theorem openRewardDbTrace_full_lifecycle_witness :
    CompleteRewardDbInv wRewAuth wLayout0 wDb0 ∧
    CoreProgramIdsDistinct wLayout0 wCoreProg ∧
    DexBucketsConserved wDexRec0 ∧
    -- Step 1: Real compiled Core Op 11 Trade accruing 500 fees & preserving DexBucketsConserved
    Core.dispatch ACC_MEM_LO
      (serializeTx wDb0 wTradeMetas wTradeSigners wTradeIx wCoreProg) = .ok () wTradeState ∧
    (∃ d', wDb1.accts wDexKey = some d' ∧ DexBucketsConserved (dexOf d') ∧
      (Dex.readBytes d'.data).totalCapital = 500 ∧
      (Dex.readBytes d'.data).totalRewards = 500 ∧
      (Dex.readBytes d'.data).vaultBalance = 1000) ∧
    (∃ m', wDb1.accts wMktKey = some m' ∧ (Market.readBytes m'.data).rewardAccrued = 500) ∧
    dbWord wDb1 wDexVault SPL_TOKEN_AMOUNT_OFF = 1000 ∧
    RewardDbForeignStep wLayout0 wDb0 wDb1 ∧
    -- Step 2: Linked StartEpoch (Op 1 + Core Op 21 ClaimReward) pulling 500 fees
    dbWord wDb2 wQuoteVault SPL_TOKEN_AMOUNT_OFF = 510 ∧
    dbWord wDb2 wCfgKey RewOff.activeQuote = 510 ∧
    dbWord wDb2 wCfgKey RewOff.rolloverQuote = 0 ∧
    dbWord wDb2 wEpKey EpochOff.quotePot = 510 ∧
    -- Step 3: Compiled SubmitBid (Op 2, bid = 510)
    dbWord wDb3 wBidderTargetTok SPL_TOKEN_AMOUNT_OFF = 0 ∧
    dbWord wDb3 wTargetEscrow SPL_TOKEN_AMOUNT_OFF = 510 ∧
    dbWord wDb3 wEpKey EpochOff.totalBids = 510 ∧
    dbWord wDb3 wBidRec BidOff.amount = 510 ∧
    -- Step 4 & 5: Slot advance + Compiled SettleEpoch (Op 3, SPL Burn)
    wDb4.slot = 21 ∧
    dbByte wDb5 wEpKey EpochOff.settled = 1 ∧
    dbWord wDb5 wEpKey EpochOff.quotePaid = 255 ∧
    dbWord wDb5 wCfgKey RewOff.activeQuote = 0 ∧
    dbWord wDb5 wCfgKey RewOff.rolloverQuote = 255 ∧
    dbWord wDb5 wCfgKey RewOff.pendingClaims = 255 ∧
    dbWord wDb5 wTargetEscrow SPL_TOKEN_AMOUNT_OFF = 0 ∧
    dbWord wDb5 wTargetMint 36 = 490 ∧
    -- Step 6: Compiled ClaimQuote (Op 4) committed bidder payout, vault debit, closure & rent refund
    dbWord wDb6 wBidderQuoteTok SPL_TOKEN_AMOUNT_OFF = 255 ∧
    dbWord wDb6 wQuoteVault SPL_TOKEN_AMOUNT_OFF = 255 ∧
    byteArrayReadU32 (dbData wDb6 wBidRec) BidOff.magic.toNat = MAGIC_CLOSED ∧
    (wDb6.acctOrEmpty wBidRec).lamports = 0 ∧
    (wDb6.acctOrEmpty wBidder).lamports = 1100 ∧
    dbWord wDb6 wCfgKey RewOff.pendingClaims = 0 ∧
    dbWord wDb6 wCfgKey RewOff.rolloverQuote = 255 ∧
    dbWord wDb6 wEpKey EpochOff.claimedBids = 510 ∧
    dbWord wDb6 wEpKey EpochOff.claimedQuote = 255 ∧
    -- End-to-end open-world trace & invariant closure
    OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout6 wDb6 ∧
    CompleteRewardDbInv wRewAuth wLayout6 wDb6 := by
  have hDex0 : DexBucketsConserved wDexRec0 := by
    unfold DexBucketsConserved
    decide
  have hDex1 : ∃ d', wDb1.accts wDexKey = some d' ∧ DexBucketsConserved (dexOf d') ∧
      (Dex.readBytes d'.data).totalCapital = 500 ∧
      (Dex.readBytes d'.data).totalRewards = 500 ∧
      (Dex.readBytes d'.data).vaultBalance = 1000 := by
    obtain ⟨d', hd', _, _, rD', hB⟩ := wDb1_dex_ex
    refine ⟨d', hd', hB, ?_, ?_, ?_⟩
    · rw [rD']
      decide
    · rw [rD']
      decide
    · rw [rD']
      decide
  have hMkt1 : ∃ m', wDb1.accts wMktKey = some m' ∧
      (Market.readBytes m'.data).rewardAccrued = 500 := by
    obtain ⟨m', hm', _, _, rM'⟩ := wDb1_mkt_ex
    refine ⟨m', hm', ?_⟩
    rw [rM']
    decide
  have hDv1 : dbWord wDb1 wDexVault SPL_TOKEN_AMOUNT_OFF = 1000 := by
    have hD : dbData wDb1 wDexVault = baOfFn 165 (wSplFn wQuoteMint wDexVault 1000) := by
      unfold dbData
      rw [wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide), wDb0_acct_dv]
      rfl
    exact wDb_word_eq hD SPL_TOKEN_AMOUNT_OFF (by decide) 1000 (by decide)
  exact ⟨wInitialInv, wIdsDistinct, hDex0, wTrade_dispatch_ok, hDex1, hMkt1, hDv1, wForeignStep,
    wDb2_qv_amount, wDb2_cfg_activeQuote, wDb2_cfg_rolloverQuote, wDb2_ep_quotePot,
    wDb3_bTT_amount, wDb3_esc_amount, wDb3_ep_totalBids, wDb3_bidRec_amount,
    wDb4_slot, wDb5_ep_settled, wDb5_ep_quotePaid, wDb5_cfg_activeQuote, wDb5_cfg_rolloverQuote,
    wDb5_cfg_pendingClaims, wDb5_esc_amount, wDb5_tMint_supply,
    wDb6_bQT_amount, wDb6_qv_amount, wDb6_bidRec_magic, wDb6_bidRec_lamports, wDb6_bidder_lamports,
    wDb6_cfg_pendingClaims, wDb6_cfg_rolloverQuote, wDb6_ep_claimedBids, wDb6_ep_claimedQuote,
    wDb6_trace, wDb6_inv⟩

end Percolator.Verify.AbstractRewardOpenWitnessFull

#print axioms Percolator.Verify.AbstractRewardOpenWitnessFull.openRewardDbTrace_full_lifecycle_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessFull."
