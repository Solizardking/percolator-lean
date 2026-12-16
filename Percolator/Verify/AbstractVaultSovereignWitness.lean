import Percolator.Verify.AbstractVaultSovereignWitnessBase
import Percolator.Verify.AbstractVaultSovereignTrace

/-!
Concrete non-vacuity and `decide +kernel` witness for the #191 Sovereign Exit framework:
- Exhibits the flat `vaultInitConc : VaultConcState 2000` (`userPending = 500 > 0`, `vaultNav = 1000`)
- Proves `vault_concrete_nonvacuous_exit` constructively via `vault_concrete_wd_step` (real compiled
  `PercolatorVault.dispatch` Op 3). The non-flat witness is `AbstractVaultSovereignOpenWitness`.
- Proves `vault_sovereign_exit_witness` (`decide +kernel`) for Op 8 blocking/clearing & locks
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitness

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core
open Percolator.PercolatorVault Percolator.OracleAmmMatcher Percolator.Verify.AbstractVaultQueueNiFixture
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignConcState Percolator.Verify.AbstractVaultSovereignExit
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultSovereignTrace
open Percolator.Verify.AbstractVaultSovereignNav Percolator.Verify.AbstractVaultSovereignWitnessCore
open Percolator.Verify.AbstractVaultSovereignWitnessHdr Percolator.Verify.AbstractVaultSovereignWitnessBase

private theorem absInit_fields :
    (absOfConc vaultInitRaw).slot = 20 ∧ (absOfConc vaultInitRaw).totalShares = 2002 ∧
    (absOfConc vaultInitRaw).pendingShares = 1002 ∧ (absOfConc vaultInitRaw).userShares = 500 ∧
    (absOfConc vaultInitRaw).userPending = 500 ∧ (absOfConc vaultInitRaw).unlockSlot = 20 ∧
    (absOfConc vaultInitRaw).depositCap = 2000 ∧ (absOfConc vaultInitRaw).vaultNav = 1000 ∧
    (absOfConc vaultInitRaw).totalIm = 0 := by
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
  have hIm : (s3Cap.readU64 (dataPtr wdAccs.vaultPfl + PflOff.totalIm)).toNat = 0 := by
    rw [s3Cap_fresh.flat]
    rfl
  simp only [absOfConc, vaultInitRaw]
  refine ⟨hSl, ?_, ?_, ?_, ?_, hUn, hDc, hNav, hIm⟩
  · rw [s3Cap_totSh]
    rfl
  · rw [s3Cap_totPend]
    rfl
  · rw [s3Cap_recSh]
    rfl
  · rw [s3Cap_pendRec]
    rfl

/-- `armed` is read from `svm` at `vaultInitRaw.ammCtx`. The flat vault portfolio has NO matcher bound
    (zero `matcherCtx`) and the 11-account Op 3 input serializes no AMM context, so `ammCtx` is an
    all-zero slot past the input. `vaultInit_bound` is the unbound case of `AmmBinding`. -/
theorem vaultInit_amm : vaultInitRaw.exitReq = 0 ∧ (absOfConc vaultInitRaw).armed = false ∧
    AmmSep vaultInitRaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr, vaultInitRaw]
    decide +kernel
  · simp only [absOfConc, VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr, vaultInitRaw]
    decide +kernel
  · simp only [VaultConcRaw.exitReqPtr, vaultInitRaw]
    decide +kernel
  · simp only [absReads, VaultConcRaw.exitReqPtr, vaultInitRaw, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

/-- `ammCtx` binding of `VaultConcBase` for the flat witness: the slot is disjoint from the 11 Op 3
    accounts, the portfolio's `matcherCtx` is zero (no matcher bound) and the exit word is `0`. -/
theorem vaultInit_bound : AmmGeom vaultInitRaw.ammCtx vaultInitRaw.wdAccs ∧
    AmmBinding vaultInitRaw.svm vaultInitRaw.ammCtx vaultInitRaw.wdAccs := by
  refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
  · decide +kernel
  · simp only [opSpans, vaultInitRaw, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel
  all_goals decide +kernel

/-- `AmmSelf` (empty slot: zero data length and exit word `0`) and `AmmOut` for the flat witness. -/
theorem vaultInit_frame : AmmSelf vaultInitRaw.svm vaultInitRaw.ammCtx ∧
    AmmOut vaultInitRaw.svm vaultInitRaw.ammCtx vaultInitRaw.wdAccs vaultInitRaw.wdMkts := by
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [wallSpans, vaultInitRaw, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    decide +kernel
  · simp only [Percolator.Verify.AbstractVaultWithdrawFull.vtViewsTrail, vaultInitRaw, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel

/-- The flat witness state: ONE `SvmState` (`s3Cap`), `userPending = 500`, `totalIm = 0`. -/
def vaultInitConc : VaultConcState 2000 :=
  ⟨vaultInitRaw, by
    obtain ⟨hSl, hTs, hPs, hUs, hUp, hUn, hDc, _, hIm⟩ := absInit_fields
    refine inv_of_base ⟨⟨by omega, hDc, by
      rw [hUn]
      decide, fun _ => ⟨by omega, by omega, by omega⟩⟩,
      fun _ _ => s3Cap_concOp3Base, vaultInit_bound.1, vaultInit_frame.1,
      fun _ => ⟨vaultInit_bound.2, vaultInit_frame.2⟩⟩
      (fun hN => absurd hN.2.1 (by omega)) fun hC => absurd hC.2.1 (by omega)⟩

private theorem vaultInit_ready :
    0 < (absOfConc vaultInitConc.raw).userPending ∧
    (absOfConc vaultInitConc.raw).unlockSlot ≤ (absOfConc vaultInitConc.raw).slot ∧
    (absOfConc vaultInitConc.raw).totalIm = 0 ∧ (absOfConc vaultInitConc.raw).slot + 1 < UInt64.size := by
  obtain ⟨hSl, _, _, _, hUp, hUn, _, _, hIm⟩ := absInit_fields
  change 0 < (absOfConc vaultInitRaw).userPending ∧
    (absOfConc vaultInitRaw).unlockSlot ≤ (absOfConc vaultInitRaw).slot ∧
    (absOfConc vaultInitRaw).totalIm = 0 ∧ (absOfConc vaultInitRaw).slot + 1 < UInt64.size
  rw [hSl, hUp, hUn, hIm]
  decide

/-- **Concrete Non-Vacuity Theorem**: exhibits an inhabited unified `VaultConcState 2000`
    with `userPending = 500 > 0` (`vaultInitConc`) that executes a real compiled `PercolatorVault.dispatch`
    Op 3 `withdrawPending` step. -/
theorem vault_concrete_nonvacuous_exit :
    ∃ c : VaultConcState 2000, 0 < (absOfConc c.raw).userPending ∧
      ∃ c', VaultConcStep 2000 1 c (mkVaultAct 1 .withdrawPending) c' := by
  obtain ⟨hPos, hGe, hIm, _⟩ := vaultInit_ready
  obtain ⟨c', hc', _⟩ := vault_concrete_wd_step 1 vaultInitConc hPos hGe (Or.inl hIm)
  exact ⟨vaultInitConc, hPos, c', hc'⟩

/-- **Concrete `VanGlabbeekJust` + `ValidTrace` Non-Vacuity Theorem**: an infinite `1`-just execution
    from `vaultInitConc` (real compiled Op 3 withdrawal at `t = 0`, then slot advances and `idle` once
    `slot` saturates), so `vault_concrete_bounded_exit` is non-vacuous under `VanGlabbeekJust`. -/
theorem vault_concrete_just_trace_exists :
    ∃ tr act, VanGlabbeekJust (VaultConcLts 2000 1) (fun a => a.actor = 1) 1 tr act ∧
      tr 0 = vaultInitConc ∧ act 0 = mkVaultAct 1 .withdrawPending := by
  obtain ⟨hPos, hGe, hIm, hRoom⟩ := vaultInit_ready
  obtain ⟨tr, act, hJ, h0, hA0, _⟩ :=
    vault_concrete_just_trace_of_ready 1 vaultInitConc hPos hGe (Or.inl hIm) hRoom
  exact ⟨tr, act, hJ, h0, hA0⟩

/-- **Concrete Valid-Trace Non-Vacuity Theorem**: proves an infinite `ValidTrace (VaultConcLts 2000 1)`
    exists starting from `vaultInitConc` with compiled `withdrawPending` at step 0. -/
theorem vault_concrete_valid_trace_exists :
    ∃ tr act, ValidTrace (VaultConcLts 2000 1) tr act ∧ tr 0 = vaultInitConc ∧
      act 0 = mkVaultAct 1 .withdrawPending :=
  let ⟨tr, act, hJ, h0, hA0⟩ := vault_concrete_just_trace_exists
  ⟨tr, act, hJ.1, h0, hA0⟩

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
