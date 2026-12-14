import Percolator.Verify.TypedInsResolvedExitWitnessStepsA
import Percolator.Verify.TypedInsResolvedExitWitnessSteps3a
import Percolator.Verify.TypedInsResolvedExitWitnessSteps3b
import Percolator.Verify.TypedInsResolvedExitWitnessStepsB
import Percolator.Verify.TypedInsResolvedExitWitnessWd
import Percolator.Verify.TypedInsResolvedExitEndToEnd
import LeanSVM.Verify.Hygiene

/-!
# Closed Concrete 5-Stage Resolved-Market Delayed-Exit Witness (Issue #163)

Executes real compiled `InsuranceModule.dispatch` + `Core.dispatch` + `commitTx` across the
full 5-stage user story with ZERO `#eval` on `serializeTx` (using `WitnessAuto.fastSerializeMem`
and algebraic `ins_withdraw_dispatch_end_to_end`):
0. Genesis-compatible `rChain0`: satisfies every `handleCreateMarket` creation guard
   (`minMm = 1 > 0`, `maxStaleness = 100 <= 9000`, `premiumEwma = PREM_ZERO`), frozen
   `marketRules`, and `InsShareLedgerInv` with permanently locked `DEAD_INS_SHARES = 1000`
   (`totalShares = 3000 = 1000 + 1000 + 1000`).
1. LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)` (`delay = 2800`, `xCap = 1000`)
2. ONE complete linked LP B `InsuranceModule.dispatch` Op 1 `Deposit(1000)` on
   `serializeLinkedInsTx` -> `Core.dispatch` Op 8 `DepositInsurance(1000)` -> SPL
   `TransferChecked(1000)` with full `commitTx = rChain2`
   (`I : 3000 -> 4000`, `S : 3000 -> 4000`, `vault : 4520 -> 5520`, `srcB : 5000 -> 4000`)
3. Bankruptcy & wind-down via `Core.dispatch` (`RefreshLeg` W -> `Liquidate mode=0` L ->
   `ClearDeadLeg` W: `I = 3949`, `insFronted = 51`, `status = STATUS_WINDDOWN`, uncovered debt `51`)
4. `Core.dispatch` Op 16 `ResolveMarket` (`insFronted : 51 -> 0`, `status = STATUS_RESOLVED`)
5. `slotTick` (`2900 -> 5700`) + LP A `InsuranceModule.dispatch` Op 2 `Withdraw(1000)` on the
   `STATUS_RESOLVED` market (`serializeLinkedInsTx` -> `Core.dispatch` Op 9 -> SPL
   `TransferChecked(987)`), with post-`commitTx` destination (`1087`) & vault (`4533`) SPL
   balance readbacks and direct application of `prorated_cap_le_resolved_payout_plus_loss` to
   the witness's serialized cap, burn, pre-resolution shares, and wind-down uncovered debt (`51`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitness

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitMath
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessStepsA
open Percolator.Verify.TypedInsResolvedExitWitnessSteps3a
open Percolator.Verify.TypedInsResolvedExitWitnessSteps3b
open Percolator.Verify.TypedInsResolvedExitWitnessStepsB
open Percolator.Verify.TypedInsResolvedExitWitnessWd
open Percolator.Verify.TypedAdlSafety

/-- **Closed Compiled 5-Stage Non-Vacuity Witness (`ins_resolved_delayed_exit_5stage_witness`):**
    Executes all 5 stages end-to-end via real compiled `InsuranceModule.dispatch`, `Core.dispatch`,
    and `commitTx` on a genesis-compatible `InsShareLedgerInv`-valid `rChain0` across
    `STATUS_ACTIVE -> STATUS_WINDDOWN -> STATUS_RESOLVED`, proving strictly positive SPL token
    credit (`100 -> 1087`, `+987`), post-`commitTx` persistent SPL destination & vault readbacks,
    and connecting the serialized witness quantities directly to
    `prorated_cap_le_resolved_payout_plus_loss`. -/
theorem ins_resolved_delayed_exit_5stage_witness :
    let sW := serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    let vW := accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd)
    let xCap := (byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data
      InsRecOff.exitCapPayout.toNat).toNat
    let burn := (byteArrayReadU64 rIxWd 1).toNat
    let sPre := (byteArrayReadU64 (rChain5.acctOrEmpty fInsPool).data
      InsPoolOff.totalShares.toNat).toNat
    let uDebt := (Market.readBytes (rChain5.acctOrEmpty fMktKey).data).insFronted.toNat
    ∃ s1 s2 s3 s4 s5 s6 s7,
      -- Stage 0: Genesis-compatible market params, frozen marketRules, and dead-share InsShareLedgerInv
      InsShareLedgerInv fModProg fInsPool [fRecA, fRecB] DEAD_INS_SHARES.toNat rChain0 ∧
      marketRules (Market.readBytes (rChain7.acctOrEmpty fMktKey).data) =
        marketRules (Market.readBytes (rChain0.acctOrEmpty fMktKey).data) ∧
      -- Stage 1: LP A RequestWithdraw(1000) with delay = 2800, xCap = 1000
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler) = .ok () s1 ∧
      commitTx rChain0 rMetasReq rSgReq s1 = rChain1 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.exitCapPayout.toNat = 1000 ∧
      byteArrayReadU64 (rChain1.acctOrEmpty fRecA).data InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
      -- Stage 2: ONE complete linked LP B Deposit(1000) -> Core Op 8 -> SPL TransferChecked -> rChain2
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
      commitTx rChain1 rMetasDep rSgDep s2 = rChain2 ∧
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
      (∃ destAcct,
        (commitTx rChain7 rMetasWd rSgWd s7).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 1087)) ∧
      (∃ vaultAcct,
        (commitTx rChain7 rMetasWd rSgWd s7).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 4533)) ∧
      let splPayout := (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat
      splPayout = 987 ∧ 0 < splPayout ∧
      xCap - ceilDivN (burn * uDebt) sPre ≤ splPayout ∧
      splPayout = xCap - ceilDivN (burn * uDebt) sPre := by
  intro sW vW xCap burn sPre uDebt
  obtain ⟨s1, hD1, hC1⟩ := stage1_request_withdraw
  obtain ⟨s2, hD2, hC2⟩ := stage2_lpB_deposit
  obtain ⟨s3, hD3, hC3⟩ := stage3a_refresh_winner
  obtain ⟨s4, hD4, hC4⟩ := stage3b_liquidate_bankrupt
  obtain ⟨s5, hD5, hC5⟩ := stage3c_clear_dead_leg
  obtain ⟨s6, hD6, hC6⟩ := stage4_resolve_market
  obtain ⟨s7, hD7, hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh,
    hCmtDest, hCmtVlt⟩ := stage5_resolved_withdraw
  have hPay987 : (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat = 987 := by
    rw [hPostDest, hPreDest]
    decide
  have hGenBound : xCap - ceilDivN (burn * uDebt) sPre ≤
      (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat := by
    let req := (byteArrayReadU64 rIxReq 1).toNat
    let i0 := (Market.readBytes (rChain0.acctOrEmpty fMktKey).data).insurance.toNat
    let f0 := (Market.readBytes (rChain0.acctOrEmpty fMktKey).data).insFronted.toNat
    let s0 := (byteArrayReadU64 (rChain0.acctOrEmpty fInsPool).data
      InsPoolOff.totalShares.toNat).toNat
    let iRes := (Market.readBytes (rChain6.acctOrEmpty fMktKey).data).insurance.toNat
    let i1 := (Market.readBytes (rChain7.acctOrEmpty fMktKey).data).insurance.toNat
    let s1Sh := (byteArrayReadU64 (rChain7.acctOrEmpty fInsPool).data
      InsPoolOff.totalShares.toNat).toNat
    have hThm := (prorated_cap_le_resolved_payout_plus_loss
      (burn := burn) (req := req) (xCap := xCap) (I0 := i0) (F0 := f0) (S0 := s0)
      (I_res := iRes) (U := uDebt) (S_pre := sPre) (I1 := i1) (S1 := s1Sh)
      (pay := (splBalance s7 (vW 5)).toNat - (splBalance sW (vW 5)).toNat)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [hPay987]
          decide +kernel)).2.1 (by decide +kernel)
    exact hThm
  refine ⟨s1, s2, s3, s4, s5, s6, s7,
    rChain0_insShareLedgerInv, rChain_marketRules_frozen.2,
    hD1, hC1, by decide +kernel, by decide +kernel,
    hD2, hC2, by decide +kernel, by decide +kernel,
    hD3, hC3, hD4, hC4, by decide +kernel, by decide +kernel, hD5, hC5,
    hD6, hC6, by decide +kernel, by decide +kernel,
    rfl, rfl, by decide +kernel, hD7,
    hPreDest, hPostDest, hPreVlt, hPostVlt, hMktIns, hTotSh, hRecSh,
    hCmtDest, hCmtVlt, hPay987, by omega, hGenBound, ?_⟩
  rw [hPay987]
  decide +kernel

#print axioms ins_resolved_delayed_exit_5stage_witness

end Percolator.Verify.TypedInsResolvedExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitness."
