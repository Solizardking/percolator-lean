import Percolator.Verify.TypedVaultLpDepositWitness
import Percolator.Verify.TypedVaultLpWithdrawWitness
import Percolator.Verify.TypedVaultLpRequestWitness
import Percolator.Verify.TypedVaultLpPosPnlWitness
import Percolator.Verify.TypedVaultLpCompiledWitness
import Percolator.Verify.TypedVaultLpOracleAmmWitness
import Percolator.Verify.TypedVaultLpWdNonZeroImWitness

/-!
Closed, non-vacuous multi-step `VaultLpHistory` & `VaultLpNonNegPnlHistory` witnesses
instantiating headline `vault_lp_history_rule_bounded_ni` and `vault_lp_nonNegPnl_history_nav_ni`
with **derived** `NavPerShareNonDecreasing` and operation-specific committed state deltas so
`.tick` cannot satisfy any witness (Issues #131, #150, Astra 6.3 P2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpNonVacuity

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpDepositWitness Percolator.Verify.TypedVaultLpWithdrawWitness
open Percolator.Verify.TypedVaultLpCompiledWitness
open Percolator.Verify.TypedVaultLpWdNonZeroImWitness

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

private theorem sample_otherRec_shares0 :
    vaultSharesOf sampleDb0 sampleOtherRecKey = 400000 := by
  unfold vaultSharesOf Chain.acctOrEmpty
  rw [sample_otherRec_lk]
  decide +kernel

private theorem sample_otherRec_pending0 :
    vaultPendingOf sampleDb0 sampleOtherRecKey = 50000 := by
  unfold vaultPendingOf Chain.acctOrEmpty
  rw [sample_otherRec_lk]
  decide +kernel

/-- Closed 3-step `VaultLpHistory` (compiled `vaultDepositCpi` with WRITABLE `lpPflKey` → `tick` →
`externalTx`) instantiating headline `vault_lp_history_rule_bounded_ni` with **derived**
`NavPerShareNonDecreasing`, concrete deposit state deltas (`totalShares = 1250000`,
`VaultRealizedEquity = 1250000`, impossible for `.tick`), and preserved `ProtectedVaultReceipt`! -/
theorem witness_history_deposit_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      vaultTotalShares cN sampleVaultKey = 1250000 ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 1250000 ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda cN sampleVaultLpConfig.lpPflKey ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cDep, p1, sDep, hTotDep, hP1, hRealDep⟩ := witness_vaultDepositCpi_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cDep cDep := .tick (Nat.le_refl _) rfl
  have sExt : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cDep cDep :=
    .externalTx sampleExtProgId (by decide) (by decide) (fun _ => False) (fun _ => False)
      (fun _ => False) (ext_stutter cDep)
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true
      sampleDb0 cDep :=
    .snocCapital (.snocCapital (.snocCapital (.refl true sampleDb0) sDep) sTick) sExt
  obtain ⟨⟨postPfl, hPfl, hOpen, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  have hEqP : postPfl = p1 := Option.some.inj (hPfl.symm.trans hP1)
  exact ⟨cDep, postPfl, postRec, hHist, hTotDep, hPfl, hEqP ▸ hRealDep, hOpen, hNav rfl, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

/-- Closed multi-step `VaultLpNonNegPnlHistory` (**POSITIVE-PAYOUT** `vaultWithdrawCpi`,
`payout = 200000 > 0` → `tick`) instantiating headline `vault_lp_nonNegPnl_history_nav_ni` with
**derived** `NavPerShareNonDecreasing` and concrete withdraw deltas (`totalShares = 800000`,
`VaultRealizedEquity = 800000`, impossible for `.tick`)! -/
theorem witness_history_positive_withdraw_headline :
    ∃ cN postPfl postRec,
      VaultLpNonNegPnlHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner sampleDb0 cN ∧
      vaultTotalShares cN sampleVaultKey = 800000 ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cWdr, p1, sWdr, hTotWdr, hP1, hRealWdr⟩ := witness_vaultWithdrawCpi_positive_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cWdr cWdr := .tick (Nat.le_refl _) rfl
  have hHist : VaultLpNonNegPnlHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner
      sampleDb0 cWdr := .snocCapital (.snocCapital (.refl sampleDb0) sWdr) sTick
  obtain ⟨postPfl, hPfl, _, _, hNav, hLive, postRec, hRec, _, _, _, hSh, hPend⟩ :=
    vault_lp_nonNegPnl_history_nav_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  have hEqP : postPfl = p1 := Option.some.inj (hPfl.symm.trans hP1)
  exact ⟨cWdr, postPfl, postRec, hHist, hTotWdr, hPfl, hEqP ▸ hRealWdr, hNav, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

/-- Closed 2-step `VaultLpHistory` (compiled `vaultCancelQueue` Op 6 → `tick`) instantiating
headline `vault_lp_history_rule_bounded_ni` with concrete queue-cancel delta
`vaultPendingOf cN sampleUser2RecKey = 0` (was `50000`, impossible for `.tick`)! -/
theorem witness_history_cancel_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true sampleDb0 cN ∧
      vaultPendingOf cN sampleUser2RecKey = 0 ∧
      cN.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey)
        (vaultTotalShares cN sampleVaultLpConfig.vaultKey) ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cCan, sCan, hPendU2⟩ := witness_vaultCancelQueue_step
  have sTick : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      cCan cCan := .tick (Nat.le_refl _) rfl
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true
      sampleDb0 cCan := .snocCapital (.snocCapital (.refl true sampleDb0) sCan) sTick
  obtain ⟨⟨postPfl, hPfl, _, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨cCan, postPfl, postRec, hHist, hPendU2, hPfl, hNav rfl, hLive, hRec,
    hSh.trans sample_otherRec_shares0, hPend.trans sample_otherRec_pending0⟩

/-- Concrete positive-payout withdrawal witness with **nonzero IM** (`capital = 1000000`,
`totalIm = 100000 > 0`, `payout = 200000` leaving `800000` with `100000 ≤ 800000 / 5 = 160000`),
demonstrating compiled `pvRequireExitGate` fires and passes on nonzero IM after Core Op 7! -/
theorem witness_positive_withdraw_nonzero_im_pass :
    ∃ a mk u tCore postPfl,
      TypedVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx
          sampleVaultLpConfig.vaultProgId
          TypedVaultLpDeferredCpi.deferredCoreCpiHandler) =
        .ok (a, (200000 : UInt64), mk, (1 : UInt64)) u ∧
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx
          sampleVaultLpConfig.w.progId) = .ok () tCore ∧
      pvRequireExitGate
        (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners) 1))
        200000 tCore = .ok () tCore ∧
      (commitTx (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners tCore).accts sampleLpPflKey =
        some postPfl ∧
      VaultRealizedEquity postPfl = 800000 ∧
      (pflOf postPfl).totalIm.toNat = 100000 ∧
      0 < (pflOf postPfl).totalIm.toNat ∧
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 :=
  TypedVaultLpWdNonZeroImWitness.witness_nonzero_im_withdraw_pass

/-- Negative witness demonstrating compiled `pvRequireExitGate` actively REJECTS over-cap nonzero IM
(`totalIm = 170000 > 160000 = 800000 / 5`) with `VErr.imCapExceeded` after Core Op 7! -/
theorem witness_positive_withdraw_nonzero_im_over_cap_rejected :
    ∃ tCore sErr,
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx
          sampleVaultLpConfig.w.progId) = .ok () tCore ∧
      pvRequireExitGate
        (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners) 1))
        200000 tCore = .err VErr.imCapExceeded sErr :=
  TypedVaultLpWdNonZeroImWitness.witness_nonzero_im_over_cap_rejected

#print axioms witness_history_deposit_headline
#print axioms witness_history_positive_withdraw_headline
#print axioms witness_history_cancel_headline
#print axioms witness_positive_withdraw_nonzero_im_pass
#print axioms witness_positive_withdraw_nonzero_im_over_cap_rejected

end Percolator.Verify.TypedVaultLpNonVacuity

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpNonVacuity."
