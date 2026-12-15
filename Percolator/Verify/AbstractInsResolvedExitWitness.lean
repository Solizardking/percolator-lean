import Percolator.Verify.TypedInsResolvedExitWitnessStepsA
import Percolator.Verify.TypedInsResolvedExitWitnessSteps3a
import Percolator.Verify.TypedInsResolvedExitWitnessSteps3b
import Percolator.Verify.TypedInsResolvedExitWitnessStepsB
import Percolator.Verify.TypedInsResolvedExitWitnessWd
import Percolator.Verify.TypedInsResolvedExitEndToEnd
import LeanSVM.Verify.Hygiene

/-!
# Closed Concrete 5-Stage Resolved-Market Delayed-Exit Witness (Issue #163)

Executes compiled `InsuranceModule.dispatch` + `Core.dispatch` + `commitTx` across all 5 stages:
`Init (DEAD_INS_SHARES=1000, totalShares=3000) -> Op 4 RequestWithdraw(1000) -> Op 1 Deposit(1000) ->
RefreshLeg/Liquidate/ClearDeadLeg (insFronted=51) -> Op 16 ResolveMarket -> slotTick -> Op 2 Withdraw(1000)`,
with post-`commitTx` readbacks (`1087`, `4533`) and `prorated_cap_le_resolved_payout_plus_loss`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractInsResolvedExitWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitMath Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessStepsA Percolator.Verify.TypedInsResolvedExitWitnessSteps3a
open Percolator.Verify.TypedInsResolvedExitWitnessSteps3b Percolator.Verify.TypedInsResolvedExitWitnessStepsB
open Percolator.Verify.TypedInsResolvedExitWitnessWd Percolator.Verify.TypedAdlSafety

/-- **Closed Compiled 5-Stage Non-Vacuity Witness (`ins_resolved_delayed_exit_5stage_witness`):**
    Executes all 5 stages end-to-end via compiled `InsuranceModule.dispatch`, `Core.dispatch`, and
    `commitTx` across `STATUS_ACTIVE -> STATUS_WINDDOWN -> STATUS_RESOLVED`, proving strictly positive
    SPL credit (`100 -> 1087`, `+987`), persistent `commitTx` readbacks, and exact equality with
    `xCap - ceilDivN (burn * uDebt) sPre`. -/
theorem ins_resolved_delayed_exit_5stage_witness :
    let sW := serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    let vW := accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd)
    let xCap := (byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.exitCapPayout.toNat).toNat
    let burn := (byteArrayReadU64 rIxWd 1).toNat
    let sPre := (byteArrayReadU64 (rChain5.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat).toNat
    let uDebt := (Market.readBytes (rChain5.acctOrEmpty fMktKey).data).insFronted.toNat
    ∃ s1 s2 s3 s4 s5 s6 s7,
      InsShareLedgerInv fModProg fInsPool [fRecA, fRecB] DEAD_INS_SHARES.toNat rChain0 ∧
      marketRules (Market.readBytes (rChain7.acctOrEmpty fMktKey).data) =
        marketRules (Market.readBytes (rChain0.acctOrEmpty fMktKey).data) ∧
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler) = .ok () s1 ∧
      commitTx rChain0 rMetasReq rSgReq s1 = rChain1 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.exitCapPayout.toNat = 1000 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
      commitTx rChain1 rMetasDep rSgDep s2 = rChain2 ∧
      byteArrayReadU64 (rChain2.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 4000 ∧
      (Market.readBytes (rChain2.acctOrEmpty fMktKey).data).insurance = 4000 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain2 rMetasRef [] rIxRef fCoreProg) = .ok () s3 ∧
      commitTx rChain2 rMetasRef [] s3 = rChain3 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg) = .ok () s4 ∧
      commitTx rChain3 rMetasLiq [] s4 = rChain4 ∧
      (Market.readBytes (rChain4.acctOrEmpty fMktKey).data).status = STATUS_WINDDOWN ∧
      (Market.readBytes (rChain4.acctOrEmpty fMktKey).data).insFronted = 51 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain4 rMetasClr [] rIxClr fCoreProg) = .ok () s5 ∧
      commitTx rChain4 rMetasClr [] s5 = rChain5 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain5 rMetasRes [] rIxRes fCoreProg) = .ok () s6 ∧
      commitTx rChain5 rMetasRes [] s6 = rChain6 ∧
      (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).status = STATUS_RESOLVED ∧
      (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).insFronted = 0 ∧
      rChain7.slot = 5700 ∧ rChain7.accts = rChain6.accts ∧
      (Market.readBytes (rChain7.acctOrEmpty fMktKey).data).status = STATUS_RESOLVED ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () s7 ∧
      splBalance sW (vW 5) = 100 ∧ splBalance s7 (vW 5) = 1087 ∧
      splBalance sW (vW 7) = 5520 ∧ splBalance s7 (vW 7) = 4533 ∧
      s7.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) = 2962 ∧
      s7.readU64 (AccountView.dataPtr (vW 0) + InsPoolOff.totalShares) = 3000 ∧
      s7.readU64 (AccountView.dataPtr (vW 1) + InsRecOff.shares) = 0 ∧
      (∃ destAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 1087)) ∧
      (∃ vaultAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 4533)) ∧
      let splPayout := (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat
      splPayout = 987 ∧ 0 < splPayout ∧
      xCap - ceilDivN (burn * uDebt) sPre ≤ splPayout ∧ splPayout = xCap - ceilDivN (burn * uDebt) sPre := by
  intro sW vW xCap burn sPre uDebt
  obtain ⟨s1, hD1, hC1⟩ := stage1_request_withdraw
  obtain ⟨s2, hD2, hC2⟩ := stage2_lpB_deposit
  obtain ⟨s3, hD3, hC3⟩ := stage3a_refresh_winner
  obtain ⟨s4, hD4, hC4⟩ := stage3b_liquidate_bankrupt
  obtain ⟨s5, hD5, hC5⟩ := stage3c_clear_dead_leg
  obtain ⟨s6, hD6, hC6⟩ := stage4_resolve_market
  obtain ⟨s7, hD7, hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh, hCmtDest, hCmtVlt⟩ :=
    stage5_resolved_withdraw
  have hPay987 : (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat = 987 := by
    rw [hPostDest, hPreDest]
    decide
  have hGenBound : xCap - ceilDivN (burn * uDebt) sPre ≤
      (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat :=
    (prorated_cap_le_resolved_payout_plus_loss
      (burn := burn) (req := (byteArrayReadU64 rIxReq 1).toNat) (xCap := xCap)
      (I0 := (Market.readBytes (rChain0.acctOrEmpty fMktKey).data).insurance.toNat)
      (F0 := (Market.readBytes (rChain0.acctOrEmpty fMktKey).data).insFronted.toNat)
      (S0 := (byteArrayReadU64 (rChain0.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat).toNat)
      (I_res := (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).insurance.toNat) (U := uDebt) (S_pre := sPre)
      (I1 := (Market.readBytes (rChain7.acctOrEmpty fMktKey).data).insurance.toNat)
      (S1 := (byteArrayReadU64 (rChain7.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat).toNat)
      (pay := (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [hPay987]
          decide +kernel)).2.1 (by decide +kernel)
  refine ⟨s1, s2, s3, s4, s5, s6, s7, rChain0_insShareLedgerInv, rChain_marketRules_frozen.2,
    hD1, hC1, by decide +kernel, by decide +kernel, hD2, hC2, by decide +kernel, by decide +kernel,
    hD3, hC3, hD4, hC4, by decide +kernel, by decide +kernel, hD5, hC5, hD6, hC6, by decide +kernel, by decide +kernel,
    rfl, rfl, by decide +kernel, hD7, hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh,
    hCmtDest, hCmtVlt, hPay987, by omega, hGenBound, ?_⟩
  rw [hPay987]
  decide +kernel

#print axioms ins_resolved_delayed_exit_5stage_witness

end Percolator.Verify.AbstractInsResolvedExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitWitness."
