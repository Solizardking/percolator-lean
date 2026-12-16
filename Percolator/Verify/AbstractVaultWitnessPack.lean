import Percolator.Verify.AbstractVaultQueueKernelWitness
import Percolator.Verify.AbstractVaultPackOpenWdBridge
import Percolator.Verify.AbstractVaultPackOpenWdPre
import Percolator.Verify.AbstractVaultPackCompiled
import Percolator.Verify.AbstractVaultPackLpSteps
import Percolator.Verify.AbstractVaultPackLpWithdraw
import Percolator.Verify.AbstractVaultPackImFixture
import Percolator.Verify.AbstractVaultPackImWithdraw
import Percolator.Verify.AbstractVaultQueueNiTrace
import Percolator.Verify.AbstractVaultQueueNiDepCommit
import LeanSVM.Verify.Hygiene

/-! Non-vacuity witnesses for `VaultLpHistory`, `VaultLpNonNegPnlHistory`, nonzero-IM exit gates,
and compiled `PercolatorVault.dispatch` queue NI (`WithdrawVault`, `DepositVault`, `CancelWithdrawVault`). -/

set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultWitnessPack

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace

export Percolator.Verify.AbstractVaultPackOpenWdBridge
  (core_op7_trail_payment5x_core_dispatch vault_withdraw_open_lp_dispatch_core0
   sampleOpen_lay sampleOpen_headerClear sampleOpen_cpiAvoid)
export Percolator.Verify.AbstractVaultPackOpenWdPre
  (open_wd_pre_cpi_symbolic open_wd_dispatch_to_pre_cpi)
export Percolator.Verify.AbstractVaultPackLpSteps
  (witness_vaultDepositCpi_step witness_vaultCancelQueue_step)
export Percolator.Verify.AbstractVaultPackLpWithdraw (witness_vaultWithdrawCpi_positive_step)
export Percolator.Verify.AbstractVaultQueueKernelWitness (vWdDispatch_ok vChainWd_facts)

section LpHistoryWitnesses
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractVaultLpNavMath
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultLpDelta
open Percolator.Verify.AbstractVaultLpStep Percolator.Verify.AbstractVaultLpHistory
open Percolator.Verify.AbstractVaultLpWitnessFixture Percolator.Verify.AbstractVaultPackCompiled
open Percolator.Verify.AbstractVaultPackLpSteps Percolator.Verify.AbstractVaultPackLpWithdraw
open Percolator.Verify.AbstractVaultPackImWithdraw

private abbrev cfg := sampleVaultLpConfig
private theorem ext_stutter (c : AccountDb) :
    AgaveExternalIxStep sampleExtProgId (fun _ => False) (fun _ => False) (fun _ => False) c c where
  slotMono := Nat.le_refl _
  ownerRule := fun _ a ha _ => ⟨a.lamports, Nat.le_refl _, ha⟩
  assignZeroInit := fun _ _ _ _ hPre hPost hOwn => by
    rcases hPre with hNone | ⟨a, ha, hNe⟩
    · rw [hNone] at hPost
      cases hPost
    · rw [ha] at hPost
      cases Option.some.inj hPost
      exact (hNe hOwn).elim
  splTokenRule := fun h => absurd h (by decide)
private theorem sample_otherRec0 :
    vaultSharesOf sampleDb0 sampleOtherRecKey = 400000 ∧
      vaultPendingOf sampleDb0 sampleOtherRecKey = 50000 := by
  unfold vaultSharesOf vaultPendingOf Chain.acctOrEmpty
  rw [sample_otherRec_lk]
  decide +kernel
abbrev LpNiTail (cN : Chain) (postPfl postRec : ChainAcct) : Prop :=
  cN.accts cfg.lpPflKey = some postPfl ∧
  NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
    (vaultTotalShares sampleDb0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) ∧
  VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧ cN.accts sampleOtherRecKey = some postRec ∧
  vaultSharesOf cN sampleOtherRecKey = 400000 ∧ vaultPendingOf cN sampleOtherRecKey = 50000
private theorem history_ni_tail {cN : Chain}
    (hHist : VaultLpHistory cfg sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN) :
    ∃ postPfl postRec, OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      LpNiTail cN postPfl postRec := by
  obtain ⟨⟨postPfl, hPfl, hOpen, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨postPfl, postRec, hOpen, hPfl, hNav rfl, hLive, hRec,
    hSh.trans sample_otherRec0.1, hPend.trans sample_otherRec0.2⟩
/-- Closed 3-step `VaultLpHistory` (`vaultDepositCpi` → `tick` → `externalTx`) with derived
`NavPerShareNonDecreasing`, committed deposit deltas, and preserved `ProtectedVaultReceipt`. -/
theorem witness_history_deposit_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory cfg sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      vaultTotalShares cN sampleVaultKey = 1250000 ∧ VaultRealizedEquity postPfl = 1250000 ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      LpNiTail cN postPfl postRec := by
  obtain ⟨cDep, p1, sDep, hTotDep, hP1, hRealDep⟩ := witness_vaultDepositCpi_step
  have sTick : VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow cDep cDep :=
    .tick (Nat.le_refl _) rfl
  have sExt : VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow cDep cDep :=
    .externalTx sampleExtProgId (by decide) (by decide) (fun _ => False) (fun _ => False)
      (fun _ => False) (ext_stutter cDep)
  have hHist : VaultLpHistory cfg sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cDep :=
    .snocCapital (.snocCapital (.snocCapital (.refl true sampleDb0) sDep) sTick) sExt
  obtain ⟨postPfl, postRec, hOpen, hTail⟩ := history_ni_tail hHist
  exact ⟨cDep, postPfl, postRec, hHist, hTotDep,
    (Option.some.inj (hTail.1.symm.trans hP1)) ▸ hRealDep, hOpen, hTail⟩
/-- Closed multi-step `VaultLpNonNegPnlHistory` (positive-payout `vaultWithdrawCpi` → `tick`) with
derived `NavPerShareNonDecreasing` and committed withdraw deltas (`800000` shares/equity). -/
theorem witness_history_positive_withdraw_headline :
    ∃ cN postPfl postRec,
      VaultLpNonNegPnlHistory cfg sampleOtherRecKey sampleOtherLpOwner sampleDb0 cN ∧
      vaultTotalShares cN sampleVaultKey = 800000 ∧ VaultRealizedEquity postPfl = 800000 ∧
      LpNiTail cN postPfl postRec := by
  obtain ⟨cWdr, p1, sWdr, hTotWdr, hP1, hRealWdr⟩ := witness_vaultWithdrawCpi_positive_step
  have sTick : VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow cWdr cWdr :=
    .tick (Nat.le_refl _) rfl
  have hHist : VaultLpNonNegPnlHistory cfg sampleOtherRecKey sampleOtherLpOwner sampleDb0 cWdr :=
    .snocCapital (.snocCapital (.refl sampleDb0) sWdr) sTick
  obtain ⟨postPfl, hPfl, _, _, hNav, hLive, postRec, hRec, _, _, _, hSh, hPend⟩ :=
    vault_lp_nonNegPnl_history_nav_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨cWdr, postPfl, postRec, hHist, hTotWdr,
    (Option.some.inj (hPfl.symm.trans hP1)) ▸ hRealWdr, hPfl, hNav, hLive, hRec,
    hSh.trans sample_otherRec0.1, hPend.trans sample_otherRec0.2⟩
/-- Closed 2-step `VaultLpHistory` (`vaultCancelQueue` Op 6 → `tick`) with concrete cancel delta. -/
theorem witness_history_cancel_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory cfg sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      vaultPendingOf cN sampleUser2RecKey = 0 ∧ LpNiTail cN postPfl postRec := by
  obtain ⟨cCan, sCan, hPendU2⟩ := witness_vaultCancelQueue_step
  have sTick : VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow cCan cCan :=
    .tick (Nat.le_refl _) rfl
  have hHist : VaultLpHistory cfg sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cCan :=
    .snocCapital (.snocCapital (.refl true sampleDb0) sCan) sTick
  obtain ⟨postPfl, postRec, _, hTail⟩ := history_ni_tail hHist
  exact ⟨cCan, postPfl, postRec, hHist, hPendU2, hTail⟩
/-- Atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` witness with nonzero IM (`100000 ≤ 160000`). -/
theorem witness_positive_withdraw_nonzero_im_pass :
    ∃ c' postPfl,
      VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow (sampleDbIm 100000) c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧ c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 ∧ (pflOf postPfl).totalIm.toNat = 100000 ∧
      0 < (pflOf postPfl).totalIm.toNat ∧ (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 :=
  AbstractVaultPackImWithdraw.witness_nonzero_im_withdraw_pass
/-- Negative witness: `pvRequireExitGate` rejects over-cap nonzero IM (`170000 > 160000`). -/
theorem witness_positive_withdraw_nonzero_im_over_cap_rejected :
    ∃ tCore sErr,
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx cfg.w.progId) =
        .ok () tCore ∧
      pvRequireExitGate (AccountView.dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners) 1)) 200000 tCore =
        .err VErr.imCapExceeded sErr :=
  AbstractVaultPackLpWithdraw.witness_nonzero_im_over_cap_rejected
/-- Compiled matcher-ctx binding witness (`VaultLpStep.vaultSetMatcherCpi`). -/
theorem witness_vaultSetMatcherCpi_step :
    ∃ c' postPfl, VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧ (pflOf postPfl).matcherCtx = sampleAmmCtxKey :=
  AbstractVaultPackCompiled.witness_vaultSetMatcherCpi_step
/-- Compiled headline matcher-ctx binding + bounded NI witness (`VaultLpStep.vaultSetMatcherCpi`). -/
theorem witness_vaultSetMatcherCpi_headline :
    ∃ c' postPfl postRec,
      VaultLpStep cfg sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧ (pflOf postPfl).matcherCtx = sampleAmmCtxKey ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' sampleLpPflKey ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultKey) (vaultTotalShares c' sampleVaultKey) ∧
      VaultLiveAt sampleVaultProgId sampleVaultKey c' ∧
      c'.accts sampleOtherRecKey = some postRec ∧ postRec.data = sampleOtherRecAcct.data :=
  AbstractVaultPackCompiled.witness_vaultSetMatcherCpi_headline
/-- Active-AMM (`paused = 0`) takeover exclusion witness. -/
theorem witness_active_amm_takeover_rejected_exact :
    ∃ sErr, handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover = .err VErr.matcherNotAllowed sErr :=
  AbstractVaultPackCompiled.witness_active_amm_takeover_rejected_exact
/-- Active-AMM takeover cannot return `.ok () t`. -/
theorem witness_active_amm_takeover_excluded (t : SvmState) :
    handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover ≠ .ok () t :=
  AbstractVaultPackCompiled.witness_active_amm_takeover_excluded t
end LpHistoryWitnesses

section QueueNiWitnesses
open Percolator.Verify.TypedWithdrawQueueNi (Matured)
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.AbstractVaultQueueNiSteps
open Percolator.Verify.AbstractVaultQueueNiReadback Percolator.Verify.AbstractVaultQueueNiCommit
open Percolator.Verify.AbstractVaultQueueNiTrace Percolator.Verify.AbstractVaultQueueNiFixture
open Percolator.Verify.AbstractVaultQueueNiDepExec Percolator.Verify.AbstractVaultQueueNiDepSpec
open Percolator.Verify.AbstractVaultQueueNiDepCommit Percolator.Verify.AbstractVaultQueueKernelWitness

private theorem vDepS0_eq : serializeTxWithLinkedCpi vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg
    vDepCpi [pubkeyToBytes vPercProg] = vDepS0 := rfl
private theorem vChainDep_eq : executeChainTxnWithLinkedCpi vChain0 vVaultProg PercolatorVault.dispatch
    vDepMetas [vOtherOwn] vDepIx vDepCpi [pubkeyToBytes vPercProg] = vChainDep := rfl
private theorem meta_rw_ok (ms : List TxAccMeta)
    (h : ms.all (fun m => !m.isWritable || decide (m.key ≠ vProtRec)) = true) :
    ∀ m ∈ ms, m.isWritable = true → m.key ≠ vProtRec := by
  intro m hm hw
  have h1 := List.all_eq_true.mp h m hm
  simp [hw] at h1
  exact h1
abbrev QueueNiTail (c0 c1 : Chain) : Prop :=
  c1.accts vProtRec = c0.accts vProtRec ∧
  ProtectedVaultReceipt c1 vVaultProg vVaultKey vProtRec vProtOwn 500 500 10 800 0 ∧
  Matured 10 0 5 c1.slot.toNat ∧
  proratedClaimPayout 250 1000 1502 800 500 ≤
    proratedClaimPayout 250 (vaultCapNav c1 vPflKey) (vaultTotalShares c1 vVaultKey) 800 500
private theorem queue_ni_step_tail {c1 : Chain}
    (hStep : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec vChain0 c1) :
    CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec vChain0 c1 ∧
      QueueNiTail vChain0 c1 := by
  have hTr : CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec vChain0 c1 :=
    .snoc (.refl _) hStep
  have hMat0 : Matured 10 0 5 vChain0.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, hRecEq, hProt1, hMat1, hPay⟩ := compiled_vault_queue_ni (burn := 250) vLive0 vProt0 hMat0 hTr
  have hNav0 : vaultCapNav vChain0 vPflKey = 1000 := by decide +kernel
  have hSh0 : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
  rw [hNav0, hSh0] at hPay
  exact ⟨hTr, hRecEq, hProt1, hMat1, hPay⟩
/-- Compiled Op 3 (`WithdrawVault`) non-vacuity witness for `compiled_vault_queue_ni`. -/
theorem compiled_vault_queue_ni_witness :
    ∃ (c0 c1 : Chain) (postWd : SvmState),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧
      PercolatorVault.dispatch ACC_MEM_LO vWdS0 = .ok () postWd ∧ c1 ≠ c0 ∧
      byteArrayReadU64 (c0.acctOrEmpty vVaultKey).data PvOff.withdrawDelaySlots.toNat = 10 ∧
      byteArrayReadPubkey (c0.acctOrEmpty vVaultKey).data PvOff.vaultPortfolio.toNat = vPflKey ∧
      vaultTotalShares c0 vVaultKey = 1502 ∧ vaultTotalShares c1 vVaultKey = 1501 ∧
      vaultTotalPendingShares c0 vVaultKey = 502 ∧ vaultTotalPendingShares c1 vVaultKey = 501 ∧
      QueueNiTail c0 c1 := by
  obtain ⟨postWd, hWdOk, _⟩ := vWdDispatch_ok
  obtain ⟨hSh1, hPend1, hNe⟩ := vChainWd_facts
  obtain ⟨hTr, hTail⟩ := queue_ni_step_tail (.vaultWithdraw vWdMetas [vWdOwn] vWdIx rejectCpiHandler vBoundsWd
    (by decide +kernel) (by decide +kernel) (meta_rw_ok vWdMetas (by decide +kernel))
    rfl rfl rejectCpiHandler_withdraw_contract)
  exact ⟨vChain0, vChainWd, postWd, hTr, hWdOk, hNe, by decide +kernel, by decide +kernel,
    by decide +kernel, hSh1, by decide +kernel, hPend1, hTail⟩
/-- Compiled Op 2 (`DepositVault`) non-vacuity witness with committed Core Op 6 CPI. -/
theorem compiled_vault_deposit_ni_witness :
    ∃ (c0 c1 : Chain) (postDep : SvmState),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧
      PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () postDep ∧ c1 ≠ c0 ∧
      vaultTotalShares c0 vVaultKey = 1502 ∧ vaultTotalShares c1 vVaultKey = 3004 ∧
      2000 ≤ vaultCapNav c1 vPflKey ∧ QueueNiTail c0 c1 := by
  obtain ⟨postDep, hDepOk, _⟩ := vDepDispatch_ok
  obtain ⟨hSh1, hNav1, hNe⟩ := vChainDep_facts
  have hStepDep : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec vChain0 vChainDep := by
    rw [← vChainDep_eq]
    exact .vaultDeposit vDepMetas [vOtherOwn] vDepIx vDepCpi (meta_rw_ok vDepMetas (by decide +kernel))
      (fun post hRun =>
        vDepSpec post ((congrArg (PercolatorVault.dispatch ACC_MEM_LO) vDepS0_eq).symm.trans hRun))
  obtain ⟨hTr, hTail⟩ := queue_ni_step_tail hStepDep
  exact ⟨vChain0, vChainDep, postDep, hTr, hDepOk, hNe, by decide +kernel, hSh1, hNav1, hTail⟩
/-- Compiled Op 6 (`CancelWithdrawVault`) non-vacuity witness preserving the matured protected receipt. -/
theorem compiled_vault_cancel_ni_witness :
    ∃ (c0 c1 : Chain),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧ c1 ≠ c0 ∧
      vaultTotalPendingShares c0 vVaultKey = 502 ∧ vaultTotalPendingShares c1 vVaultKey = 501 ∧
      QueueNiTail c0 c1 := by
  obtain ⟨hTr, hTail⟩ := queue_ni_step_tail (.vaultQueueOp vCancelMetas [vOtherOwn] vCancelIx defaultCpiHandler
    (by decide +kernel) vBoundsCancel (Or.inr (Or.inr (Or.inl (by decide +kernel))))
    (meta_rw_ok vCancelMetas (by decide +kernel)))
  have hNe : vChainCancel ≠ vChain0 := fun hEq => by
    have h01 := congrArg (fun c => vaultTotalPendingShares c vVaultKey) hEq
    have hP0 : vaultTotalPendingShares vChain0 vVaultKey = 502 := by decide +kernel
    have hP1 : vaultTotalPendingShares vChainCancel vVaultKey = 501 := by decide +kernel
    omega
  exact ⟨vChain0, vChainCancel, hTr, hNe, by decide +kernel, by decide +kernel, hTail⟩
end QueueNiWitnesses

end Percolator.Verify.AbstractVaultWitnessPack
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWitnessPack."