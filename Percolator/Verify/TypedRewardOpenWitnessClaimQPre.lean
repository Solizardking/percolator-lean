import Percolator.Verify.TypedRewardOpenWitnessClaimQGeom

/-!
Assembles `CompiledClaimInput` on `wClaimTx` (`wDb5`) for Step 6 (`ClaimQuote`, Op 4).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessClaimQPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessPost3
open Percolator.Verify.TypedRewardOpenWitnessPost5
open Percolator.Verify.TypedRewardOpenWitnessSettleBurn
open Percolator.Verify.TypedRewardOpenWitnessClaimQTx
open Percolator.Verify.TypedRewardOpenWitnessClaimQGuards
open Percolator.Verify.TypedRewardOpenWitnessClaimQSpl
open Percolator.Verify.TypedRewardOpenWitnessClaimQGeom

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

noncomputable def wClaim_input :
    CompiledClaimInput wClaimS0 (wLayout5.atViews wClaimView) (wClaimSlot 1) (wClaimSlot 2)
      (wClaimSlot 3) (wClaimSlot 4) (wClaimSlot 6) (wClaimSlot 7) (wClaimSlot 8) [] [] [] [] := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  have hLen10 : (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers).length = 10 :=
    txAccSpecs_length wDb5 wClaimTx.metas wClaimTx.signers
  have hI0 := txSlot_info (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide))
  have hI2 := txSlot_info (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
  have hI3 := txSlot_info (L := wLayout5) wClaim_bounds (j := 3) (by decide) (wClaim_nd (by decide))
  have hI4 := txSlot_info (L := wLayout5) wClaim_bounds (j := 4) (by decide) (wClaim_nd (by decide))
  refine
    { accs := txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers
      ixLen := UInt64.ofNat wClaimTx.ix.size
      valid := txValid (L := wLayout5) wClaim_bounds
      len := by
        rw [hLen10]
        decide
      h0 := hVc
      h1 := rfl
      h2 := rfl
      h3 := rfl
      h4 := rfl
      h5 := hVq
      h6 := rfl
      h7 := rfl
      h8 := rfl
      G := by
        change ClaimGuards wClaimS0
          (UInt64.ofNat (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers).length)
          (wClaimView wLayout5.cfgKey) _ _ _ _ (wClaimView wLayout5.quoteVaultKey) _ _ _ _
        rw [hLen10, hVc, hVq]
        exact wClaim_guards
      room := ⟨by decide, by decide⟩
      lam := by
        have hBd : wClaimS0.readU64 (wClaimSlot 3 + ABI.accLamportsOffset) = 1000 :=
          hI3.2.2.2.2.2.1.trans (by
            change (wDb5.acctOrEmpty wBidder).lamports = 1000
            rw [wDb5_bidder, wDb3_bidder, wDb2_bidder]
            rfl)
        have hRc : wClaimS0.readU64 (wClaimSlot 2 + ABI.accLamportsOffset) = 100 :=
          hI2.2.2.2.2.2.1.trans (by
            change (wDb5.acctOrEmpty wBidRec).lamports = 100
            rw [wDb5_bidRec]
            exact wDb3_bidRec_lamports)
        rw [hBd, hRc]
        decide
      denomFit := by
        rw [txSlot_u64 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.totalBids (hFit (by decide) wClaim_S1),
          txSlot_u64 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.virtBids (hFit (by decide) wClaim_S1)]
        change (dbWord wDb5 wEpKey EpochOff.totalBids).toNat +
          (dbWord wDb5 wEpKey EpochOff.virtBids).toNat < 2 ^ 64
        rw [wDb5_ep_totalBids, wDb5_ep_virtBids]
        decide
      credit := by
        have hDt : splBalance wClaimS0 (wClaimSlot 6) = 0 := by
          unfold splBalance
          rw [txSlot_u64 (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
            64 (hFit (by decide) wClaim_S6)]
          change byteArrayReadU64 (dbData wDb5 wBidderQuoteTok) 64 = 0
          have hBqtD : dbData wDb5 wBidderQuoteTok = wSplAcctData wQuoteMint wBidder 0 := by
            unfold dbData
            rw [wDb5_bQT, wDb3_bQT, wDb2_bQT]
            rfl
          rw [hBqtD]
          unfold wSplAcctData
          rw [baOfFn_readU64 165 _ 64 (by decide)]
          decide
        have hEp : readEpoch wClaimS0 (wClaimSlot 1) [wClaimSlot 2] = dbEpoch wDb5 wEpKey [wBidRec] := by
          have hS := wClaim_reads.settledData (wEpKey, [wBidRec]) List.mem_cons_self
          change readEpoch wClaimS0 (wClaimView wEpKey) [wClaimView wBidRec] = _ at hS
          rw [wClaimView_ep, wClaimView_rc] at hS
          exact hS
        have hB : wClaimS0.readU64 ((wClaimSlot 2).dataPtr + BidOff.amount) = 510 := by
          rw [txSlot_u64 (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
            BidOff.amount (hFit (by decide) wClaim_S2)]
          change dbWord wDb5 wBidRec BidOff.amount = 510
          unfold dbWord dbData
          rw [wDb5_bidRec]
          exact wDb3_bidRec_amount
        rw [hDt, hB, show ([] ++ wClaimSlot 2 :: []) = [wClaimSlot 2] from rfl, hEp]
        have hP : (dbEpoch wDb5 wEpKey [wBidRec]).payout 510 ≤ 510 := by
          have hS := wDb5_receipt_safety
          have hB5 : (dbWord wDb5 wBidRec BidOff.amount).toNat = 510 := by
            unfold dbWord dbData
            rw [wDb5_bidRec]
            exact congrArg UInt64.toNat wDb3_bidRec_amount
          have hQ5 : (dbWord wDb5 wQuoteVault SPL_TOKEN_AMOUNT_OFF).toNat = 510 := by
            unfold dbWord dbData
            rw [wDb5_qv, wDb3_qv]
            exact congrArg UInt64.toNat wDb2_qv_amount
          dsimp only at hS
          rw [hB5, hQ5] at hS
          exact hS.2.2.2
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h510 : (510 : UInt64).toNat = 510 := rfl
        rw [h0, h510]
        omega
      spl0 := by
        change ConstructiveAuto.TransferInputsGeneral wClaimS0 _ (wClaimView wLayout5.quoteVaultKey) _ _ _ 0
          (wClaimS0.readU8 ((wClaimView wLayout5.cfgKey).dataPtr + RewOff.quoteDecimals))
        rw [hVc, hVq]
        exact wClaim_spl0
      base := rfl
      linked := rfl
      callerLen := by decide
      pda := by
        change pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey wClaimS0 (wClaimView wLayout5.cfgKey).keyPtr)
          (wClaimS0.readU8 ((wClaimView wLayout5.cfgKey).dataPtr + RewOff.pdaBump)))
          wClaimS0.callerProgramId = pubkeyToBytes (accKey wClaimS0 (wClaimSlot 4))
        rw [hVc]
        have hBump : wClaimS0.readU8 ((wClaimSlot 0).dataPtr + RewOff.pdaBump) = 0 := by
          unfold SvmState.readU8
          rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide))
            RewOff.pdaBump (hFit (by decide) wClaim_S0)]
          change byteArrayRead (dbData wDb5 wCfgKey) RewOff.pdaBump.toNat = 0
          rw [wDb5_cfg_byte_lo (by decide), show wCfgData = baOfFn 400 wCfgFn from rfl,
            baOfFn_read 400 wCfgFn RewOff.pdaBump.toNat (by decide)]
          decide
        have hK0 : readPubkey wClaimS0 (wClaimSlot 0).keyPtr = wCfgKey := hI0.2.2.2.1
        rw [hK0, hBump, show accKey wClaimS0 (wClaimSlot 4) = wRewAuth from hI4.2.2.2.1]
        exact wRewAuthPda
      off := by
        rw [show accKey wClaimS0 (wClaimSlot 4) = wRewAuth from hI4.2.2.2.1]
        exact wRewAuthOffCurve
      entry :=
        { n := wClaim_dispatchAt.n, ix := wClaim_dispatchAt.ix, pid := wClaim_dispatchAt.pid
          parse := by
            change parseIxOnly ACC_MEM_LO wClaimS0 = .ok (_, wClaimView wLayout5.cfgKey, _, _) wClaimS0
            rw [hVc]
            exact wClaim_dispatchAt.parse
          len := wClaim_dispatchAt.len
          op := wClaim_dispatchAt.op }
      accounts := wClaim_geom }

end Percolator.Verify.TypedRewardOpenWitnessClaimQPre

#print axioms Percolator.Verify.TypedRewardOpenWitnessClaimQPre.wClaim_input
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessClaimQPre."
