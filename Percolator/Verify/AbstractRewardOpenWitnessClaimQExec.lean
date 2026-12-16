import Percolator.Verify.AbstractRewardOpenWitnessClaimQPre
import Percolator.Verify.AbstractRewardOpenOp4
import Percolator.Verify.AbstractRewardOpenTrace

/-!
Executes and commits Step 6 (`ClaimQuote`, Op 4) via `openRewardDbTrace_claimQuote_liveness`
on `wDb5 → wDb6`, proves `OpenRewardDbTrace`, `CompleteRewardDbInv`, exact `Wclaim` frame,
and account data-length preservation on `wClaimState`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessClaimQExec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenOp4
open Percolator.Verify.AbstractRewardOpenTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessPost5
open Percolator.Verify.AbstractRewardOpenWitnessClaimQTx
open Percolator.Verify.AbstractRewardOpenWitnessClaimQPre

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem sp_of_inSpan8 {p x : Ptr} (h : inSpan p 8 x) : Sp p 8 x := h

theorem wClaim_exec :
    ∃ postL, RewardModule.dispatch ACC_MEM_LO (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) =
        .ok () postL ∧
      SucceedsLinked wClaimTx wLayout5 wCoreProg wDb5
        (commitTx wDb5 wClaimTx.metas wClaimTx.signers postL) ∧
      ClaimPost (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3) (wClaimSlot 5)
        (wClaimSlot 6) (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) postL := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  obtain ⟨postL, hD, hS, _, hP⟩ := openRewardDbTrace_claimQuote_liveness wInitialInv wIdsDistinct
    wDb5_trace wClaim_bound (by decide) wClaim_reads rfl wClaim_input
  rw [hVc, hVq] at hP
  exact ⟨postL, hD, hS, hP⟩

noncomputable def wClaimState : SvmState := Classical.choose wClaim_exec
noncomputable def wDb6 : AccountDb := commitTx wDb5 wClaimTx.metas wClaimTx.signers wClaimState
def wLayout6 : RewardDbLayout := { wLayout5 with settledEpochs := [(wEpKey, [])] }

theorem wClaim_succeeds : SucceedsLinked wClaimTx wLayout5 wCoreProg wDb5 wDb6 :=
  (Classical.choose_spec wClaim_exec).2.1

theorem wClaim_post :
    ClaimPost (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3) (wClaimSlot 5)
      (wClaimSlot 6) (serializeLinked wClaimTx wLayout5 wCoreProg wDb5) wClaimState :=
  (Classical.choose_spec wClaim_exec).2.2

theorem wDb6_trace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout6 wDb6 :=
  .step wDb5_trace (.claimQuote wEpKey wBidRec [] [] [] [] (by decide) rfl rfl rfl (by decide)
    wClaim_bound wClaim_succeeds)

theorem wDb6_inv : CompleteRewardDbInv wRewAuth wLayout6 wDb6 :=
  (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb6_trace).1

theorem wClaimState_frame :
    FrW wClaimS0 wClaimState
      (Wclaim (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3) (wClaimSlot 5)
        (wClaimSlot 6)) := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  have hInv5 := openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb5_trace
  have hTInv : RewardTraceInv (wLayout5.atViews wClaimView) wClaimS0 :=
    hInv5.1.accounting.atViews wClaim_reads
  have hEpMem : (wClaimSlot 1, [] ++ wClaimSlot 2 :: []) ∈
      (wLayout5.atViews wClaimView).settledEpochs := by
    rw [wClaim_input.accounts.split]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨u, hH, _, hFr⟩ := handleClaimQuote_exists_from_inv_framed hTInv hEpMem
    (List.mem_append_right _ List.mem_cons_self) wClaim_input.valid wClaim_input.len
    wClaim_input.h0 wClaim_input.h1 wClaim_input.h2 wClaim_input.h3 wClaim_input.h4
    wClaim_input.h5 wClaim_input.h6 wClaim_input.h7 wClaim_input.h8 wClaim_input.G
    wClaim_input.room wClaim_input.lam wClaim_input.denomFit wClaim_input.credit wClaim_input.spl0
    wClaim_input.base wClaim_input.linked wClaim_input.callerLen wClaim_input.pda wClaim_input.off
  have hDispU : RewardModule.dispatch ACC_MEM_LO wClaimS0 = .ok () u :=
    (compiled_claim_iff wClaim_input.entry).mpr hH
  have hEq := dispatch_linked_eq_op4 hInv5.2 wClaim_bound (by decide)
  rw [(Classical.choose_spec wClaim_exec).1, hDispU] at hEq
  have hS := ((SvmStep.ok.injEq _ _ _ _).mp hEq).2
  have hMem : wClaimState.mem = u.mem := (congrArg SvmState.mem hS).trans rfl
  dsimp only [RewardDbLayout.atViews] at hFr
  rw [hVc, hVq] at hFr
  intro x hx
  rw [hMem]
  exact hFr x hx

theorem wClaim_len_eq {j : Nat} (hj : j < 10) :
    wClaimState.readU64 (wClaimSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size := by
  have hIj := txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)
  have hP : (V wClaimTx wDb5 j + ABI.accDataLenOffset).toNat = (V wClaimTx wDb5 j).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hEq : wClaimState.readU64 (wClaimSlot j + ABI.accDataLenOffset) =
      wClaimS0.readU64 (wClaimSlot j + ABI.accDataLenOffset) := by
    refine readU64_eq_of_mem_agree (by
      dsimp only [wClaimSlot]
      omega) fun x hx => ?_
    unfold inSpanNat at hx
    dsimp only [wClaimSlot] at hx
    have hData (k : Nat) (hk : k < 10) (o w : UInt64)
        (ho : o.toNat + w.toNat ≤ (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size)
        (hp : Sp ((wClaimSlot k).dataPtr + o) w.toNat x) : False := by
      by_cases hE : j = k
      · subst hE
        have hDk : (V wClaimTx wDb5 j).dataPtr.toNat = (V wClaimTx wDb5 j).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have hAk : ((V wClaimTx wDb5 j).dataPtr + o).toNat = (V wClaimTx wDb5 j).dataPtr.toNat + o.toNat :=
          u64_add_toNat_noWrap (by omega)
        unfold Sp at hp
        dsimp only [wClaimSlot] at hp
        omega
      · exact txSlot_not_in_other_data wClaim_bounds hj hk hE (wClaim_nd hj) (wClaim_nd hk) o w ho
          (by omega) (by omega) hp
    have hLam (k : Nat) (hk : k < 10) (hp : Sp (wClaimSlot k + ABI.accLamportsOffset) 8 x) : False := by
      by_cases hE : j = k
      · subst hE
        have hLk : (V wClaimTx wDb5 j + ABI.accLamportsOffset).toNat = (V wClaimTx wDb5 j).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        unfold Sp at hp
        dsimp only [wClaimSlot] at hp
        omega
      · exact txSlot_not_in_other_lam wClaim_bounds hj hk hE (wClaim_nd hj) (wClaim_nd hk)
          (by omega) (by omega) hp
    exact wClaimState_frame x fun hW => by
      rcases hW with hSt | hEpW | hTr
      · omega
      · rcases hEpW with hCl | hCB | hCQ | hPend | hRoll
        · rcases hCl with hRcD | hBdL | hRcL
          · rw [← u64_add_0 (wClaimSlot 2).dataPtr] at hRcD
            exact hData 2 (by decide) 0 120 (hFit (by decide) wClaim_S2) hRcD
          · exact hLam 3 (by decide) hBdL
          · exact hLam 2 (by decide) hRcL
        · exact hData 1 (by decide) EpochOff.claimedBids 8 (hFit (by decide) wClaim_S1) hCB
        · exact hData 1 (by decide) EpochOff.claimedQuote 8 (hFit (by decide) wClaim_S1) hCQ
        · exact hData 0 (by decide) RewOff.pendingClaims 8 (hFit (by decide) wClaim_S0) hPend
        · exact hData 0 (by decide) RewOff.rolloverQuote 8 (hFit (by decide) wClaim_S0) hRoll
      · rcases hTr with hQv | hDt
        · exact hData 5 (by decide) 64 8 (hFit (by decide) wClaim_S5) (sp_of_inSpan8 hQv)
        · exact hData 6 (by decide) 64 8 (hFit (by decide) wClaim_S6) (sp_of_inSpan8 hDt)
  exact hEq.trans hIj.2.2.2.2.2.2.1

end Percolator.Verify.AbstractRewardOpenWitnessClaimQExec

#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQExec.wDb6_trace
#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQExec.wClaim_len_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessClaimQExec."
