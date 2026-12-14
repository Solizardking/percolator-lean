import Percolator.Verify.TypedInsResolvedExitWitnessStepsA
import Percolator.Verify.TypedInsResolvedExitWitnessStepsB
import Percolator.Verify.TypedInsResolvedExitWitnessWd
import Percolator.Verify.TypedInsResolvedExitEndToEnd
import LeanSVM.Verify.Hygiene

/-!
# Closed Concrete 5-Stage Resolved-Market Delayed-Exit Witness (Issue #163)

Executes real compiled `InsuranceModule.dispatch` + `Core.dispatch` + `commitTx` across the
full 5-stage user story with ZERO `#eval` on `serializeTx` (using `WitnessAuto.fastSerializeMem`
and algebraic `ins_withdraw_dispatch_end_to_end`):
1. LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)` (`delay = 2800`, `xCap = 1000`)
2. LP B `InsuranceModule` Op 1 `Deposit(2000)` (`witPreProg`) + `Core.dispatch` Op 8
   `DepositInsurance(2000)` -> SPL `TransferChecked(2000)`
   (`I : 2000 → 4000`, `S : 2000 → 4000`, `vault : 3520 → 5520`, `srcB : 5000 → 3000`)
3. Bankruptcy & wind-down via `Core.dispatch` (`RefreshLeg` W -> `Liquidate mode=0` L ->
   `ClearDeadLeg` W: `I = 3949`, `insFronted = 51`, `status = STATUS_WINDDOWN`, uncovered debt `51`)
4. `Core.dispatch` Op 16 `ResolveMarket` (`insFronted : 51 → 0`, `status = STATUS_RESOLVED`)
5. `slotTick` (`2900 → 5700`) + LP A `InsuranceModule.dispatch` Op 2 `Withdraw(1000)` on the
   `STATUS_RESOLVED` market (`serializeLinkedInsTx` -> `Core.dispatch` Op 9 -> SPL
   `TransferChecked(987)`), crediting LP A's SPL destination account `100 → 1087` (`+987`),
   tightly matching `xCap - ceilDivN (burn * U) S_pre = 1000 - ceilDivN (1000 * 51) 4000 = 987`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitness

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessStepsA
open Percolator.Verify.TypedInsResolvedExitWitnessStepsB
open Percolator.Verify.TypedInsResolvedExitWitnessWd
open Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAdlSafety

/-- **Closed Compiled 5-Stage Non-Vacuity Witness (`ins_resolved_delayed_exit_5stage_witness`):**
    Executes all 5 stages end-to-end via real compiled `InsuranceModule.dispatch`, `Core.dispatch`,
    and `commitTx` on `STATUS_ACTIVE → STATUS_WINDDOWN → STATUS_RESOLVED`, proving strictly
    positive SPL token credit (`100 → 1087`, `+987`) tightly matching
    `xCap - ceilDivN (burn * U) S_pre = 1000 - ceilDivN (1000 * 51) 4000 = 987`. -/
theorem ins_resolved_delayed_exit_5stage_witness :
    let sW := serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    let vW := accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd)
    ∃ s1 s2c buf infos s2m s3 s4 s5 s6 s7,
      -- Stage 1: LP A RequestWithdraw(1000) with delay = 2800, xCap = 1000
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler) = .ok () s1 ∧
      commitTx rChain0 rMetasReq rSgReq s1 = rChain1 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.exitCapPayout.toNat = 1000 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
      -- Stage 2: LP B Deposit(2000) during delay (Core Op 8 + InsuranceModule Op 1 -> rChain2)
      Core.dispatch ACC_MEM_LO
        (serializeTx rChain1 rMetasCoreDep rSgDep rIxCoreDep fCoreProg) = .ok () s2c ∧
      (∀ k ∈ s2cDirty, (commitTx rChain1 rMetasCoreDep rSgDep s2c).accts k = rChain2.accts k) ∧
      witPreProg (serializeTxWithCpi rChain1 rMetasDep rSgDep rIxDep fModProg defaultCpiHandler) =
        .ok (buf, infos, 2000, 2000, 4000, 2000) s2m ∧
      (commitTx rChain1 rMetasDep rSgDep s2m).accts fInsPool = rChain2.accts fInsPool ∧
      (commitTx rChain1 rMetasDep rSgDep s2m).accts fRecB = rChain2.accts fRecB ∧
      byteArrayReadU64 (rChain2.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 4000 ∧
      (Market.readBytes (rChain2.acctOrEmpty fMktKey).data).insurance = 4000 ∧
      -- Stage 3: Bankruptcy / wind-down (RefreshLeg W -> Liquidate mode=0 L -> ClearDeadLeg W)
      Core.dispatch ACC_MEM_LO (serializeTx rChain2 rMetasRef [] rIxRef fCoreProg) = .ok () s3 ∧
      commitTx rChain2 rMetasRef [] s3 = rChain3 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg) = .ok () s4 ∧
      commitTx rChain3 rMetasLiq [] s4 = rChain4 ∧
      (Market.readBytes (rChain4.acctOrEmpty fMktKey).data).status = STATUS_WINDDOWN ∧
      (Market.readBytes (rChain4.acctOrEmpty fMktKey).data).insFronted = 51 ∧
      Core.dispatch ACC_MEM_LO (serializeTx rChain4 rMetasClr [] rIxClr fCoreProg) = .ok () s5 ∧
      commitTx rChain4 rMetasClr [] s5 = rChain5 ∧
      -- Stage 4: ResolveMarket Op 16 (STATUS_RESOLVED, insFronted: 51 -> 0)
      Core.dispatch ACC_MEM_LO (serializeTx rChain5 rMetasRes [] rIxRes fCoreProg) = .ok () s6 ∧
      commitTx rChain5 rMetasRes [] s6 = rChain6 ∧
      (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).status = STATUS_RESOLVED ∧
      (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).insFronted = 0 ∧
      -- Stage 5: slotTick (2900 -> 5700) + LP A Op 2 Withdraw(1000) on STATUS_RESOLVED market
      rChain7.slot = 5700 ∧
      rChain7.accts = rChain6.accts ∧
      (Market.readBytes (rChain7.acctOrEmpty fMktKey).data).status = STATUS_RESOLVED ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () s7 ∧
      splBalance sW (vW 5) = 100 ∧
      splBalance s7 (vW 5) = 1087 ∧
      splBalance sW (vW 7) = 5520 ∧
      splBalance s7 (vW 7) = 4533 ∧
      s7.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) = 2962 ∧
      s7.readU64 (AccountView.dataPtr (vW 0) + InsPoolOff.totalShares) = 3000 ∧
      s7.readU64 (AccountView.dataPtr (vW 1) + InsRecOff.shares) = 0 ∧
      let splPayout := (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat
      splPayout = 987 ∧ 0 < splPayout ∧
      1000 - ceilDivN (1000 * 51) 4000 ≤ splPayout := by
  obtain ⟨s1, hD1, hC1⟩ := stage1_request_withdraw
  obtain ⟨s2c, hD2c, hC2c⟩ := stage2a_core_deposit_insurance
  obtain ⟨buf, infos, s2m, hD2m, hP2m, hR2m⟩ := stage2b_lpB_deposit_mod
  obtain ⟨s3, hD3, hC3⟩ := stage3a_refresh_winner
  obtain ⟨s4, hD4, hC4⟩ := stage3b_liquidate_bankrupt
  obtain ⟨s5, hD5, hC5⟩ := stage3c_clear_dead_leg
  obtain ⟨s6, hD6, hC6⟩ := stage4_resolve_market
  obtain ⟨s7, hD7, hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh⟩ :=
    stage5_resolved_withdraw
  refine ⟨s1, s2c, buf, infos, s2m, s3, s4, s5, s6, s7,
    hD1, hC1, by decide +kernel, by decide +kernel,
    hD2c, hC2c, hD2m, hP2m, hR2m, by decide +kernel, by decide +kernel,
    hD3, hC3, hD4, hC4, by decide +kernel, by decide +kernel, hD5, hC5,
    hD6, hC6, by decide +kernel, by decide +kernel,
    rfl, rfl, by decide +kernel, hD7,
    hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh, ?_, ?_, ?_⟩
  · rw [hPostDest, hPreDest]
    decide
  · rw [hPostDest, hPreDest]
    decide
  · rw [hPostDest, hPreDest]
    decide

#print axioms ins_resolved_delayed_exit_5stage_witness

end Percolator.Verify.TypedInsResolvedExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitness."
