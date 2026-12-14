import Percolator.Verify.TypedRewardOpenWitnessClaimQSpl
import Percolator.Verify.TypedRewardCompiledTrace

/-!
`ClaimAccountGeometry` on `wClaimTx` (`wDb5`) for Step 6 (`ClaimQuote`, Op 4).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessClaimQGeom

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessPost5
open Percolator.Verify.TypedRewardOpenWitnessClaimQTx

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem sp_of_inSpan8 {p x : Ptr} (h : inSpan p 8 x) : Sp p 8 x := h

private theorem claimReadOut {j : Nat} (hj : j < 10) {off : UInt64} {sz : Nat}
    (hData : off.toNat + sz ≤ (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size)
    (hCfg : j = 0 → off.toNat + sz ≤ 368 ∨ 384 ≤ off.toNat)
    (hEp : j = 1 → off.toNat + sz ≤ 96)
    (hNe2 : j ≠ 2) (hNe3 : j ≠ 3) (hNe5 : j ≠ 5) (hNe6 : j ≠ 6) :
    ReadOutside (Wclaim (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3)
      (wClaimSlot 5) (wClaimSlot 6)) ((wClaimSlot j).dataPtr + off) sz := by
  have hIj := txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)
  have hDj : (V wClaimTx wDb5 j).dataPtr.toNat = (V wClaimTx wDb5 j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPj : ((V wClaimTx wDb5 j).dataPtr + off).toNat =
      (V wClaimTx wDb5 j).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDj]
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDisjSlot (k : Nat) (hk : k < 10) (hne : j ≠ k) (p : Ptr) (w : Nat)
      (hIn : (V wClaimTx wDb5 k).toNat ≤ p.toNat ∧
        p.toNat + w ≤ (V wClaimTx wDb5 k).toNat + 88 +
          (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size)
      {x : Ptr} (hx : Sp ((V wClaimTx wDb5 j).dataPtr + off) sz x) (hp : Sp p w x) : False := by
    have hD := txSlot_disj wClaim_bounds hj hk hne (wClaim_nd hj) (wClaim_nd hk)
    unfold Sp at hx hp
    omega
  have hSpSlot (k : Nat) (hk : k < 10) (o : UInt64) (w : Nat)
      (ho : o.toNat + w ≤ (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size) :
      (V wClaimTx wDb5 k).toNat ≤ ((V wClaimTx wDb5 k).dataPtr + o).toNat ∧
      ((V wClaimTx wDb5 k).dataPtr + o).toNat + w ≤ (V wClaimTx wDb5 k).toNat + 88 +
        (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size := by
    have hIk := txSlot_info (L := wLayout5) wClaim_bounds hk (wClaim_nd hk)
    have hDk : (V wClaimTx wDb5 k).dataPtr.toNat = (V wClaimTx wDb5 k).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hPk : ((V wClaimTx wDb5 k).dataPtr + o).toNat =
        (V wClaimTx wDb5 k).toNat + 88 + o.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDk]
    omega
  dsimp only [wClaimSlot]
  refine ⟨by omega, fun x hx hW => ?_⟩
  rcases hW with hSt | hEpW | hTr
  · unfold Sp at hx
    omega
  · rcases hEpW with hCl | hCB | hCQ | hPend | hRoll
    · rcases hCl with hRcD | hBdL | hRcL
      · have hI2 := txSlot_info (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
        have hD2 : (V wClaimTx wDb5 2).dataPtr.toNat = (V wClaimTx wDb5 2).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have hS2 := wClaim_S2
        exact hDisjSlot 2 (by decide) hNe2 _ 120 ⟨by omega, by omega⟩ hx hRcD
      · have hI3 := txSlot_info (L := wLayout5) wClaim_bounds (j := 3) (by decide) (wClaim_nd (by decide))
        have hL3 : (V wClaimTx wDb5 3 + ABI.accLamportsOffset).toNat = (V wClaimTx wDb5 3).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        exact hDisjSlot 3 (by decide) hNe3 _ 8 ⟨by omega, by omega⟩ hx hBdL
      · have hI2 := txSlot_info (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
        have hL2 : (V wClaimTx wDb5 2 + ABI.accLamportsOffset).toNat = (V wClaimTx wDb5 2).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        exact hDisjSlot 2 (by decide) hNe2 _ 8 ⟨by omega, by omega⟩ hx hRcL
    · by_cases h1 : j = 1
      · subst h1
        have hS1 := wClaim_S1
        have hC : EpochOff.claimedBids.toNat = 104 := rfl
        have h104 : ((V wClaimTx wDb5 1).dataPtr + EpochOff.claimedBids).toNat =
            (V wClaimTx wDb5 1).toNat + 88 + 104 := by
          rw [u64_add_toNat_noWrap (by omega), hDj, hC]
        have := hEp rfl
        unfold Sp at hx hCB
        omega
      · exact hDisjSlot 1 (by decide) h1 _ 8 (hSpSlot 1 (by decide) EpochOff.claimedBids 8
          (hFit (by decide) wClaim_S1)) hx hCB
    · by_cases h1 : j = 1
      · subst h1
        have hS1 := wClaim_S1
        have hC : EpochOff.claimedQuote.toNat = 96 := rfl
        have h96 : ((V wClaimTx wDb5 1).dataPtr + EpochOff.claimedQuote).toNat =
            (V wClaimTx wDb5 1).toNat + 88 + 96 := by
          rw [u64_add_toNat_noWrap (by omega), hDj, hC]
        have := hEp rfl
        unfold Sp at hx hCQ
        omega
      · exact hDisjSlot 1 (by decide) h1 _ 8 (hSpSlot 1 (by decide) EpochOff.claimedQuote 8
          (hFit (by decide) wClaim_S1)) hx hCQ
    · by_cases h0 : j = 0
      · subst h0
        have hS0 := wClaim_S0
        have hC : RewOff.pendingClaims.toNat = 376 := rfl
        have h376 : ((V wClaimTx wDb5 0).dataPtr + RewOff.pendingClaims).toNat =
            (V wClaimTx wDb5 0).toNat + 88 + 376 := by
          rw [u64_add_toNat_noWrap (by omega), hDj, hC]
        have := hCfg rfl
        unfold Sp at hx hPend
        omega
      · exact hDisjSlot 0 (by decide) h0 _ 8 (hSpSlot 0 (by decide) RewOff.pendingClaims 8
          (hFit (by decide) wClaim_S0)) hx hPend
    · by_cases h0 : j = 0
      · subst h0
        have hS0 := wClaim_S0
        have hC : RewOff.rolloverQuote.toNat = 368 := rfl
        have h368 : ((V wClaimTx wDb5 0).dataPtr + RewOff.rolloverQuote).toNat =
            (V wClaimTx wDb5 0).toNat + 88 + 368 := by
          rw [u64_add_toNat_noWrap (by omega), hDj, hC]
        have := hCfg rfl
        unfold Sp at hx hRoll
        omega
      · exact hDisjSlot 0 (by decide) h0 _ 8 (hSpSlot 0 (by decide) RewOff.rolloverQuote 8
          (hFit (by decide) wClaim_S0)) hx hRoll
  · rcases hTr with hQv | hDt
    · exact hDisjSlot 5 (by decide) hNe5 _ 8 (hSpSlot 5 (by decide) 64 8 (hFit (by decide) wClaim_S5))
        hx (sp_of_inSpan8 hQv)
    · exact hDisjSlot 6 (by decide) hNe6 _ 8 (hSpSlot 6 (by decide) 64 8 (hFit (by decide) wClaim_S6))
        hx (sp_of_inSpan8 hDt)

theorem wClaim_geom :
    ClaimAccountGeometry (wLayout5.atViews wClaimView) (wClaimSlot 1) (wClaimSlot 2)
      (wClaimSlot 3) (wClaimSlot 6) [] [] [] [] := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  have hVe : wClaimView wLayout5.targetEscrowKey = wClaimSlot 9 :=
    (congrArg wClaimView (rfl : wLayout5.targetEscrowKey = wTargetEscrow)).trans wClaimView_esc
  refine
    { split := by
        change [(wClaimView wEpKey, [wClaimView wBidRec])] = _
        rw [wClaimView_ep, wClaimView_rc]
        rfl
      activeQuote := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _)
          ((wClaimView wLayout5.cfgKey).dataPtr + RewOff.activeQuote) 8
        rw [hVc, hVq]
        exact claimReadOut (j := 0) (by decide) (hFit (by decide) wClaim_S0)
          (fun _ => Or.inl (by decide)) (fun h => absurd h (by decide))
          (by decide) (by decide) (by decide) (by decide)
      target := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _)
          ((wClaimView wLayout5.targetEscrowKey).dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
        rw [hVc, hVq, hVe]
        exact claimReadOut (j := 9) (by decide) (hFit (by decide) wClaim_S9)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (by decide) (by decide) (by decide) (by decide)
      activeData := fun _ h => nomatch h
      activeFlag := fun _ h => nomatch h
      others := fun _ h => nomatch h
      flags := fun _ h => nomatch h
      pot := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _) _ _
        rw [hVc, hVq]
        exact claimReadOut (j := 1) (by decide) (hFit (by decide) wClaim_S1)
          (fun h => absurd h (by decide)) (fun _ => by decide)
          (by decide) (by decide) (by decide) (by decide)
      total := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _) _ _
        rw [hVc, hVq]
        exact claimReadOut (j := 1) (by decide) (hFit (by decide) wClaim_S1)
          (fun h => absurd h (by decide)) (fun _ => by decide)
          (by decide) (by decide) (by decide) (by decide)
      virt := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _) _ _
        rw [hVc, hVq]
        exact claimReadOut (j := 1) (by decide) (hFit (by decide) wClaim_S1)
          (fun h => absurd h (by decide)) (fun _ => by decide)
          (by decide) (by decide) (by decide) (by decide)
      paid := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _) _ _
        rw [hVc, hVq]
        exact claimReadOut (j := 1) (by decide) (hFit (by decide) wClaim_S1)
          (fun h => absurd h (by decide)) (fun _ => by decide)
          (by decide) (by decide) (by decide) (by decide)
      flag := by
        change ReadOutside (Wclaim (wClaimView wLayout5.cfgKey) _ _ _ (wClaimView wLayout5.quoteVaultKey) _) _ _
        rw [hVc, hVq]
        exact claimReadOut (j := 1) (by decide) (hFit (by decide) wClaim_S1)
          (fun h => absurd h (by decide)) (fun _ => by decide)
          (by decide) (by decide) (by decide) (by decide)
      receipts := fun _ h => nomatch h }

end Percolator.Verify.TypedRewardOpenWitnessClaimQGeom

#print axioms Percolator.Verify.TypedRewardOpenWitnessClaimQGeom.wClaim_geom
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessClaimQGeom."
