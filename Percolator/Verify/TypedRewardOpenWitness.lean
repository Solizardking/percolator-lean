import Percolator.Verify.TypedRewardOpenTrace
import Percolator.Verify.TypedRewardOpenWitnessStartPre

/-!
Concrete multi-step non-vacuity witness for Percolator Issue `#151`:
1. Starts from a valid persistent `AccountDb` (`wDb0`) satisfying `CompleteRewardDbInv`.
2. Executes a real `OpenRewardDbStep.foreign` step (`wDb0 → wDb1`) mutating an unrelated foreign
   account (`wForeignKey`) and accruing `500` trading-fee rewards in Percolator Core.
3. Executes a real compiled `RewardModule.dispatch` Op 1 (`StartEpoch`) transaction (`wDb1 → wDb2`)
   via `calleeLinkedProgramCpiHandler` invoking compiled `Percolator.Core.dispatch` Op 12
   (`handleClaimReward`) + SPL Token `TransferChecked`, pulling `pulled = 500 > 0` real trading
   fees from `wDexVault` into `wQuoteVault` and funding `wEpKey` with `quotePot = 510`.
4. Proves `CompleteRewardDbInv` holds on `wDb2` with exact persistent `AccountDb` balances.
-/

namespace Percolator.Verify.TypedRewardOpenWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenTrace
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitnessStart
open Percolator.Verify.TypedRewardOpenWitnessClaim
open Percolator.Verify.TypedRewardOpenWitnessInst
open Percolator.Verify.TypedRewardOpenWitnessStartPre

/-- **Concrete Real-Funding Non-Vacuity Witness (Issue `#151`)**:
Executes a concrete multi-step open-world trace
`wDb0 →[foreign] wDb1 →[StartEpoch + Core Op 12] wDb2` where:
1. A real foreign step mutates unrelated account `wForeignKey` (distinct from all reward accounts)
   and accrues `500` real trading-fee rewards in Percolator Core (`wMktKey`/`wDexKey`/`wDexVault`).
2. `StartEpoch` executes compiled `RewardModule.dispatch` + linked `Percolator.Core.dispatch` Op 12
   (`handleClaimReward`) + SPL Token `TransferChecked` via `calleeLinkedProgramCpiHandler`, pulling
   `pulled = 500 > 0` from `wDexVault` (`1000 → 500`) into `wQuoteVault` (`10 → 510`), draining
   `wMktKey.rewardAccrued` (`500 → 0`), and funding `wEpKey.quotePot = wCfgKey.activeQuote = 510`.
3. `CompleteRewardDbInv` holds on the initial state `wDb0` and is preserved on `wDb2`. -/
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
  obtain ⟨sPost, hDisp, hQV, hAct, hPot, hDV, hMkt, hL0, hL1, hL3, hL6, hL7⟩ :=
    startEpoch_linked_dispatch wStart_pre
  let wDb2 : AccountDb := commitTx wDb1 wStartTx.metas wStartTx.signers sPost
  have hSucc : SucceedsLinked wStartTx wLayout0 wCoreProg wDb1 wDb2 := ⟨rfl, sPost, hDisp, rfl⟩
  have hStep1 : OpenRewardDbStep wRewAuth wCoreProg wLayout0 wDb0 wLayout0 wDb1 :=
    .foreign wForeignStep
  have hStep2 : OpenRewardDbStep wRewAuth wCoreProg wLayout0 wDb1 (wLayout0.start wEpKey) wDb2 :=
    .startEpoch wEpKey (by simp [wStartTx]) rfl (by simp [wLayout0]) rfl (by decide)
      wStart_bound hSucc
  have hTrace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 (wLayout0.start wEpKey) wDb2 :=
    .step (.step (.refl _ _) hStep1) hStep2
  have hInv2 : CompleteRewardDbInv wRewAuth (wLayout0.start wEpKey) wDb2 :=
    (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct hTrace).1
  have hCommitWord (j : Nat) (hj : j < 10) (k : Pubkey) (hk : (wStartTx.metas[j]'hj).key = k)
      (hw : metaIsWritable wStartTx.metas k = true) (off : UInt64)
      (hLenP : sPost.readU64 (wSlot j + ABI.accDataLenOffset) =
        wS0.readU64 (wSlot j + ABI.accDataLenOffset))
      (hFit : off.toNat + 8 ≤ (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) :
      dbWord wDb2 k off = sPost.readU64 ((wSlot j).dataPtr + off) := by
    have hC := commitTx_writable_at_slot wDb1 wStartTx.metas wStartTx.signers sPost hw hj hk
      (wStart_nd hj)
    have hLb := (wSlot_lenBound hj).1
    have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
    have hLenP' : (sPost.readU64 (wSlot j + ABI.accDataLenOffset)).toNat =
        (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat := congrArg UInt64.toNat hLenP
    have hR := readChainAcctFromSlot_readU64 sPost k (wSlot j) (wDb1.acctOrEmpty k).executable
      off.toNat (by omega) (by omega)
    rw [hEq] at hR
    unfold dbWord dbData Chain.acctOrEmpty
    dsimp only [wDb2]
    rw [hC]
    exact hR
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
  have hWQV := (hCommitWord 7 (by decide) wQuoteVault rfl (by decide) 64 hL7 (by
    rw [wStart_claimPre.destSz]
    decide)).trans hQV
  have hWAct := (hCommitWord 0 (by decide) wCfgKey rfl (by decide) RewOff.activeQuote hL0 (by
    rw [wStart_pre.cfgLen]
    decide)).trans hAct
  have hWPot := (hCommitWord 1 (by decide) wEpKey rfl (by decide) EpochOff.quotePot hL1 (by
    rw [wStart_pre.epLen]
    decide)).trans hPot
  have hWDV := (hCommitWord 6 (by decide) wDexVault rfl (by decide) 64 hL6 (by
    rw [wStart_claimPre.vaultSz]
    decide)).trans hDV
  have hWMkt := (hCommitWord 3 (by decide) wMktKey rfl (by decide) MktOff.rewardAccrued hL3 (by
    rw [wStart_claimPre.mktLen]
    decide)).trans hMkt
  refine ⟨wDb2, wInitialInv, by decide, by decide, by decide, by decide,
    wForeignMutated, hTrace, hInv2, ?_, ?_, ?_, ?_, hWMkt⟩
  · change (dbWord wDb2 wQuoteVault 64).toNat = _
    rw [hWQV, hDb1QV]
    decide
  · rw [hWAct, hDb1Roll]
    decide
  · rw [hWPot]
    decide
  · change (dbWord wDb2 wDexVault 64).toNat + 500 = _
    rw [hWDV, hDb1DV]
    decide

end Percolator.Verify.TypedRewardOpenWitness

#print axioms Percolator.Verify.TypedRewardOpenWitness.openRewardDbTrace_real_funding_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitness."
