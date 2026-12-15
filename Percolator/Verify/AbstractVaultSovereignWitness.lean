import Percolator.Verify.AbstractVaultSovereignWitnessBase

/-!
Concrete non-vacuity and `decide +kernel` witness for the #191 Sovereign Exit framework:
- Exhibits `vaultInitConc : VaultConcState 2000` (`userPending = 500 > 0`, `vaultNav = 1000`)
- Proves `vault_concrete_nonvacuous_exit` constructively via `vault_readySim` (real compiled
  `PercolatorVault.dispatch` Op 3)
- Proves `vault_sovereign_exit_witness` (`decide +kernel`) for Op 8 blocking/clearing & locks
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitness

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core
open Percolator.PercolatorVault Percolator.OracleAmmMatcher Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignConcState Percolator.Verify.AbstractVaultSovereignExit
open Percolator.Verify.AbstractVaultSovereignWitnessHdr Percolator.Verify.AbstractVaultSovereignWitnessBase

private theorem absInit_eq : absOfConc vaultInitRaw =
    { slot := 20, totalShares := 2002, pendingShares := 1002, userShares := 500,
      userPending := 500, unlockSlot := 20, depositCap := 2000, vaultNav := 1000, coalitionWealth := 0 } := by
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hSl : s3Cap.slot.toNat = 20 := by
    change wWdS0Flat.slot.toNat = 20
    decide
  have hUn : (s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.withdrawUnlockSlot)).toNat = 20 := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.withdrawUnlockSlot) 8)
        (s3Cap_av_ge (by decide +kernel))]
    dsimp only [wdAccs]
    rw [wd_readU64 1 (by decide) hL1 PvRecOff.withdrawUnlockSlot (by decide +kernel)]
    decide +kernel
  have hDc : (s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.depositCap)).toNat = 2000 := by
    change ((wWdS0Flat.writeU64 (dataPtr wdAccs.vault + PvOff.depositCap) 2000).readU64
      (dataPtr wdAccs.vault + PvOff.depositCap)).toNat = 2000
    rw [SvmState.readU64_writeU64_same _ _ _]
    decide
  have hNav : (capOf wdAccs s3Cap).toNat = 1000 := by
    unfold capOf
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.capital) 8)
        (s3Cap_av_ge (by decide +kernel)),
      s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.totalLockedMm) 8)
        (s3Cap_av_ge (by decide +kernel))]
    dsimp only [wdAccs]
    rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
      wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
    decide +kernel
  simp only [absOfConc, vaultInitRaw, hSl, s3Cap_totSh, s3Cap_totPend, s3Cap_recSh, s3Cap_pendRec, hUn, hDc, hNav,
    UInt64.reduceToNat]

def vaultInitConc : VaultConcState 2000 :=
  ⟨vaultInitRaw,
    ⟨⟨by change s8Init.slot = wWdS0Flat.slot
         decide,
      by change s8Init.readU64 (dataPtr op8Accs[0]! + PvOff.totalPendingShares) =
           s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.totalPendingShares)
         have h8 : s8Init.readU64 (dataPtr op8Accs[0]! + PvOff.totalPendingShares) = 1002 := by decide +kernel
         rw [h8, s3Cap_totPend]⟩,
     by rw [absInit_eq]
        exact ⟨by decide, rfl, by decide, by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩,
     fun _ => ⟨s8_concOp8Valid, s3Cap_concOp3Base⟩⟩⟩

/-- **Concrete Non-Vacuity Theorem**: exhibits an inhabited synchronized `VaultConcState 2000`
    with `userPending = 500 > 0` (`vaultInitConc`) that executes a real compiled `PercolatorVault.dispatch`
    Op 3 `withdrawPending` step via `vault_readySim` (closing Astra P1-1 without vacuity). -/
theorem vault_concrete_nonvacuous_exit :
    ∃ c : VaultConcState 2000, 0 < (absOfConc c.raw).userPending ∧
      ∃ c', VaultConcStep 2000 1 c (mkVaultAct 1 .withdrawPending) c' := by
  have hPos : 0 < (absOfConc vaultInitConc.raw).userPending := by
    change 0 < (absOfConc vaultInitRaw).userPending
    rw [absInit_eq]
    decide
  have hStep : (VaultAbsLts 1).step (absOfConc vaultInitConc.raw) (mkVaultAct 1 .withdrawPending)
      (wdNext 249 0 (absOfConc vaultInitConc.raw)) := by
    change VaultAbsStep 1 (absOfConc vaultInitRaw) (mkVaultAct 1 .withdrawPending)
      (wdNext 249 0 (absOfConc vaultInitRaw))
    rw [absInit_eq]
    exact VaultAbsStep.wd 249 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => rfl)
  obtain ⟨c', hc'⟩ := (vault_readySim 2000 1).bwd_enabled vaultInitConc (absOfConc vaultInitConc.raw)
    (mkVaultAct 1 .withdrawPending) rfl rfl ⟨_, hStep⟩
  exact ⟨vaultInitConc, hPos, c', hc'⟩

/-- Kernel-decidable non-vacuity witness for the #191 Sovereign Exit framework. -/
theorem vault_sovereign_exit_witness :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 2002 1002 1000 0 20) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true ∧
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 2002 0 1000 0 20) with
     | .ok () p => p.readU64 (op8Accs[4]! + 88 + AmmOff.exitRequestSlot) == 0 &&
       p.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true ∧
    decide (Interferes (mkVaultAct 2 .cancelAmmExit) (mkVaultAct 1 .withdrawPending)) = true ∧
    decide (Interferes (mkVaultAct 2 (.deposit 100)) (mkVaultAct 1 .withdrawPending)) = true ∧
    decide (Interferes (mkVaultAct 2 .advanceSlot) (mkVaultAct 1 .withdrawPending)) = false ∧
    exitBound 2 2000 1 1000 = 9003 := by
  decide +kernel

end Percolator.Verify.AbstractVaultSovereignWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignWitness."
