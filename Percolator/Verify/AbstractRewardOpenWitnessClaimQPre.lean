import Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl
import Percolator.Verify.TypedRewardCompiledTrace

/-!
`ClaimAccountGeometry` (`wClaim_geom`) and `CompiledClaimInput` (`wClaim_input`) on `wClaimTx`
(`wDb5`) for Step 6 (`ClaimQuote`, Op 4), merging legacy `ClaimQGeom` + `ClaimQPre`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessClaimQPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessPost5 Percolator.Verify.AbstractRewardOpenWitnessSettleBurn
open Percolator.Verify.AbstractRewardOpenWitnessClaimQTx
open Percolator.Verify.AbstractRewardOpenWitnessClaimQGuards
open Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1
private theorem sp_of_inSpan8 {p x : Ptr} (h : inSpan p 8 x) : Sp p 8 x := h

private theorem claimReadOut {j : Nat} (hj : j < 10) {off : UInt64} {sz : Nat}
    (hData : off.toNat + sz ≤ (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size)
    (hCfg : j = 0 → off.toNat + sz ≤ 368 ∨ 384 ≤ off.toNat) (hEp : j = 1 → off.toNat + sz ≤ 96)
    (hNe2 : j ≠ 2) (hNe3 : j ≠ 3) (hNe5 : j ≠ 5) (hNe6 : j ≠ 6) :
    ReadOutside (Wclaim (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3)
      (wClaimSlot 5) (wClaimSlot 6)) ((wClaimSlot j).dataPtr + off) sz := by
  have hIj := txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)
  have hDj : (V wClaimTx wDb5 j).dataPtr.toNat = (V wClaimTx wDb5 j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPj : ((V wClaimTx wDb5 j).dataPtr + off).toNat = (V wClaimTx wDb5 j).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDj]
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSameData {o : UInt64} {w : Nat} (hE : off.toNat + sz ≤ o.toNat)
      (hNW : (V wClaimTx wDb5 j).dataPtr.toNat + o.toNat < 2 ^ 64)
      {x : Ptr} (hx : Sp ((V wClaimTx wDb5 j).dataPtr + off) sz x)
      (hp : Sp ((V wClaimTx wDb5 j).dataPtr + o) w x) : False := by
    have hPo : ((V wClaimTx wDb5 j).dataPtr + o).toNat = (V wClaimTx wDb5 j).dataPtr.toNat + o.toNat :=
      u64_add_toNat_noWrap (by omega)
    unfold Sp at hx hp
    omega
  dsimp only [wClaimSlot]
  refine ⟨by omega, fun x hx hW => ?_⟩
  have hNotD (k : Nat) (hk : k < 10) (hne : j ≠ k) (o w : UInt64)
      (ho : o.toNat + w.toNat ≤ (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size) :
      ¬ Sp ((V wClaimTx wDb5 k).dataPtr + o) w.toNat x := fun hp => by
    unfold Sp at hx
    exact txSlot_not_in_other_data wClaim_bounds hj hk hne (wClaim_nd hj) (wClaim_nd hk) o w ho
      (by omega) (by omega) hp
  have hNotL (k : Nat) (hk : k < 10) (hne : j ≠ k) :
      ¬ Sp (V wClaimTx wDb5 k + ABI.accLamportsOffset) 8 x := fun hp => by
    unfold Sp at hx
    exact txSlot_not_in_other_lam wClaim_bounds hj hk hne (wClaim_nd hj) (wClaim_nd hk)
      (by omega) (by omega) hp
  rcases hW with hSt | hEpW | hTr
  · unfold Sp at hx
    omega
  · rcases hEpW with hCl | hCB | hCQ | hPend | hRoll
    · rcases hCl with hRcD | hBdL | hRcL
      · rw [← u64_add_0 (V wClaimTx wDb5 2).dataPtr] at hRcD
        exact hNotD 2 (by decide) hNe2 0 120 (hFit (by decide) wClaim_S2) hRcD
      · exact hNotL 3 (by decide) hNe3 hBdL
      · exact hNotL 2 (by decide) hNe2 hRcL
    · by_cases h1 : j = 1
      · subst h1
        have hS1 := wClaim_S1
        have hC : EpochOff.claimedBids.toNat = 104 := rfl
        have := hEp rfl
        exact hSameData (o := EpochOff.claimedBids) (by omega) (by omega) hx hCB
      · exact hNotD 1 (by decide) h1 EpochOff.claimedBids 8 (hFit (by decide) wClaim_S1) hCB
    · by_cases h1 : j = 1
      · subst h1
        have hS1 := wClaim_S1
        have hC : EpochOff.claimedQuote.toNat = 96 := rfl
        have := hEp rfl
        exact hSameData (o := EpochOff.claimedQuote) (by omega) (by omega) hx hCQ
      · exact hNotD 1 (by decide) h1 EpochOff.claimedQuote 8 (hFit (by decide) wClaim_S1) hCQ
    · by_cases h0 : j = 0
      · subst h0
        have hS0 := wClaim_S0
        have hC : RewOff.pendingClaims.toNat = 376 := rfl
        have hP : ((V wClaimTx wDb5 0).dataPtr + RewOff.pendingClaims).toNat =
            (V wClaimTx wDb5 0).dataPtr.toNat + 376 := by
          rw [u64_add_toNat_noWrap (by omega), hC]
        have := hCfg rfl
        unfold Sp at hx hPend
        omega
      · exact hNotD 0 (by decide) h0 RewOff.pendingClaims 8 (hFit (by decide) wClaim_S0) hPend
    · by_cases h0 : j = 0
      · subst h0
        have hS0 := wClaim_S0
        have hC : RewOff.rolloverQuote.toNat = 368 := rfl
        have hP : ((V wClaimTx wDb5 0).dataPtr + RewOff.rolloverQuote).toNat =
            (V wClaimTx wDb5 0).dataPtr.toNat + 368 := by
          rw [u64_add_toNat_noWrap (by omega), hC]
        have := hCfg rfl
        unfold Sp at hx hRoll
        omega
      · exact hNotD 0 (by decide) h0 RewOff.rolloverQuote 8 (hFit (by decide) wClaim_S0) hRoll
  · rcases hTr with hQv | hDt
    · exact hNotD 5 (by decide) hNe5 64 8 (hFit (by decide) wClaim_S5) (sp_of_inSpan8 hQv)
    · exact hNotD 6 (by decide) hNe6 64 8 (hFit (by decide) wClaim_S6) (sp_of_inSpan8 hDt)

theorem wClaim_geom :
    ClaimAccountGeometry (wLayout5.atViews wClaimView) (wClaimSlot 1) (wClaimSlot 2)
      (wClaimSlot 3) (wClaimSlot 6) [] [] [] [] := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  have hVe : wClaimView wLayout5.targetEscrowKey = wClaimSlot 9 :=
    (congrArg wClaimView (rfl : wLayout5.targetEscrowKey = wTargetEscrow)).trans wClaimView_esc
  have hEpOut {off : UInt64} {sz : Nat} (ho : off.toNat + sz ≤ 96) :
      ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3)
        (wClaimView wLayout5.quoteVaultKey) (wClaimSlot 6)) ((wClaimSlot 1).dataPtr + off) sz := by
    rw [hVc, hVq]
    exact claimReadOut (j := 1) (by decide) (hFit (by omega) wClaim_S1)
      (fun h => absurd h (by decide)) (fun _ => ho) (by decide) (by decide) (by decide) (by decide)
  refine
    { split := by
        change [(wClaimView wEpKey, [wClaimView wBidRec])] = _
        rw [wClaimView_ep, wClaimView_rc]
        rfl
      activeQuote := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _)
          ((wClaimView wLayout5.cfgKey).dataPtr + RewOff.activeQuote) 8
        rw [hVc, hVq]
        exact claimReadOut (j := 0) (by decide) (hFit (by decide) wClaim_S0) (fun _ => Or.inl (by decide))
          (fun h => absurd h (by decide)) (by decide) (by decide) (by decide) (by decide)
      target := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _)
          ((wClaimView wLayout5.targetEscrowKey).dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
        rw [hVc, hVq, hVe]
        exact claimReadOut (j := 9) (by decide) (hFit (by decide) wClaim_S9) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) (by decide) (by decide) (by decide) (by decide)
      activeData := fun _ h => nomatch h
      activeFlag := fun _ h => nomatch h
      others := fun _ h => nomatch h
      flags := fun _ h => nomatch h
      pot := hEpOut (by decide)
      total := hEpOut (by decide)
      virt := hEpOut (by decide)
      paid := hEpOut (by decide)
      flag := hEpOut (by decide)
      receipts := fun _ h => nomatch h }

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
      h0 := hVc, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := hVq, h6 := rfl, h7 := rfl, h8 := rfl
      G := by
        change ClaimGuards wClaimS0 (UInt64.ofNat (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers).length)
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
        change (dbWord wDb5 wEpKey EpochOff.totalBids).toNat + (dbWord wDb5 wEpKey EpochOff.virtBids).toNat < 2 ^ 64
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
      base := rfl, linked := rfl, callerLen := by decide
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
          len := wClaim_dispatchAt.len, op := wClaim_dispatchAt.op }
      accounts := wClaim_geom }

end Percolator.Verify.AbstractRewardOpenWitnessClaimQPre

#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQPre.wClaim_geom
#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQPre.wClaim_input
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessClaimQPre."
