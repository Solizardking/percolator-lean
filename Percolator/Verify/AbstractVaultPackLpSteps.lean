import Percolator.Verify.AbstractVaultPackCompiled
import LeanSVM.Verify.Hygiene
/-!
Compiled non-vacuity steps for `VaultLpStep.vaultDepositCpi` (Op 2 + Core Op 6) and
`VaultLpStep.vaultCancelQueue` (Op 6) (#131, #150, #171).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultPackLpSteps
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open TypedChainComposition TypedCoreOwnerScopedNi AbstractOpenOwnerBase AbstractShareLedgerTrace
open AbstractVaultLpNavMath AbstractVaultLpDeferredCpi AbstractVaultLpDepositLink AbstractVaultLpCoreCpi
open AbstractVaultLpDelta AbstractVaultLpStep AbstractVaultLpWitnessFixture AbstractCpiWitnessKit
open AbstractVaultPackCompiled

def depPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩, ⟨sampleUser2TokKey, true⟩,
   ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleMintKey, false⟩,
   ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def depPvSigners : List Pubkey := [sampleUser2Key]
def depPvIx : ByteArray := ByteArray.mk #[2] ++ wWord 250000
def depCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleUser2Key, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩]
def depCoreSigners : List Pubkey := [sampleUser2Key]
def depCoreIx : ByteArray := ByteArray.mk #[6] ++ wWord 250000
private def depPvS0 : SvmState :=
  serializeTxWithCpi sampleDb0 depPvMetas depPvSigners depPvIx sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler
private def depCoreS0 : SvmState :=
  serializeTx sampleDb0 depCoreMetas depCoreSigners depCoreIx sampleVaultLpConfig.w.progId
private theorem depPv_run_ok : ∃ t, handleDepositVault ACC_MEM_LO depPvS0 = .ok () t := of_svm_ok (by decide +kernel)
private theorem depCore_run_ok : ∃ t, handleDepositCollateral ACC_MEM_LO depCoreS0 = .ok () t :=
  of_svm_ok (by decide +kernel)

theorem witness_vaultDepositCpi_step :
    ∃ c' postPfl, VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      vaultTotalShares c' sampleVaultKey = 1250000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧ VaultRealizedEquity postPfl = 1250000 := by
  have depPv_bounds : AgaveTxBounds sampleDb0 depPvMetas depPvSigners depPvIx :=
    ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
  have depCore_bounds0 : AgaveTxBounds sampleDb0 depCoreMetas depCoreSigners depCoreIx :=
    ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
  let bPv := mkNonDupBundle (progId := sampleVaultLpConfig.vaultProgId) (n := 10) depPv_bounds (by decide)
    (by decide +kernel : (txAccSpecs sampleDb0 depPvMetas depPvSigners).all (fun s => !s.isDup) = true)
  obtain ⟨depPvPost, hPvRun⟩ := depPv_run_ok
  obtain ⟨depCorePost, hCoreRun⟩ := depCore_run_ok
  let db1 := commitTx sampleDb0 depPvMetas depPvSigners depPvPost
  have hHw0 : TxCommitFrame.WritableSlot bPv 0 := ⟨rfl, by
    change metaIsWritable depPvMetas sampleVaultKey = true
    decide⟩
  obtain ⟨mintSh, hMintEq, hLive1, hTot1, _, hPfl1, hFrame⟩ := pv_deposit_commit_supply_and_nav bPv (fun _ => rfl)
    rfl rfl hHw0 (by decide) sample_vault_live.1 sample_pfl_lk (by decide +kernel)
    ⟨fun _ => by decide, by decide⟩ hPvRun
  have hInDb : depCoreMetas.all (fun x => x.key != sampleVaultKey && x.key != sampleUser2RecKey &&
      (sampleDb0.accts x.key).isSome) = true := by decide +kernel
  have hCoreEq : ∀ m ∈ depCoreMetas, db1.accts m.key = sampleDb0.accts m.key := fun m hm => by
    have hx := List.all_eq_true.mp hInDb m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hx
    exact hFrame m.key _ hx.2.choose_spec hx.1.1 hx.1.2
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := depCoreSigners) (coreIx := depCoreIx) hCoreEq
  have hCorePost : handleDepositCollateral ACC_MEM_LO
      (serializeTx db1 depCoreMetas depCoreSigners depCoreIx sampleVaultLpConfig.w.progId) = .ok () depCorePost := by
    rw [hSerEq]
    exact hCoreRun
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 (commitTx db1 depCoreMetas depCoreSigners depCorePost) :=
    .vaultDepositCpi depPvMetas depPvSigners depPvIx depPvPost bPv (fun _ => rfl) rfl rfl rfl hHw0 (by decide)
      (by change sampleUser2RecKey ≠ sampleOtherRecKey
          decide) (fun _ _ => ⟨fun _ => by decide, by decide⟩) hPvRun depCoreMetas depCoreSigners depCoreIx
      depCorePost (hBndLift depCore_bounds0) ⟨by
        change sampleUser2Key ∈ depCoreSigners
        decide, by decide, by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ hCorePost
  have hOpen1 := AbstractVaultLpStepProof.openPortfolio_of_owner_data sample_pfl_open sample_pfl_lk
    (hPfl1.trans sample_pfl_lk) rfl rfl
  obtain ⟨postPfl, hPostPfl, hCred, _, hFor⟩ := AbstractVaultLpCoreFrame.core_depositCollateral_signed_delta
    (by decide) hOpen1 (hPfl1.trans sample_pfl_lk) (hBndLift depCore_bounds0) hCorePost
  obtain ⟨⟨va1, hva1, vOwn1, _, _⟩, _⟩ := hLive1
  obtain ⟨va2, hva2, _, hVaData⟩ := hFor sampleVaultProgId sampleVaultKey va1
    sampleVaultLpConfig.hVaultNeCore sampleVaultLpConfig.hVaultNeSpl sampleVaultLpConfig.hVaultNe2022 hva1 vOwn1
  have hTot0 : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [sample_vault_lk]
    decide +kernel
  refine ⟨_, postPfl, hStep, ?_, hPostPfl, ?_⟩
  · rw [show vaultTotalShares (commitTx db1 depCoreMetas depCoreSigners depCorePost) sampleVaultKey =
        vaultTotalShares db1 (bPv.key 0) from by
          unfold vaultTotalShares Chain.acctOrEmpty
          rw [hva2, show sampleVaultKey = bPv.key 0 from rfl, hva1, hVaData],
      hTot1, show bPv.key 0 = sampleVaultKey from rfl, hTot0, hMintEq,
      (by decide +kernel : (byteArrayReadU64 depPvIx 1).toNat = 250000)]
    change 1000000 + 250000 * vaultTotalShares sampleDb0 sampleVaultKey / VaultRealizedEquity sampleLpPflAcct = 1250000
    rw [hTot0, (by decide +kernel : VaultRealizedEquity sampleLpPflAcct = 1000000)]
  · rcases hCred with ⟨hNo, _, _⟩ | hPos
    · exact absurd (fun _ => rfl) hNo
    · unfold VaultRealizedEquity
      rw [hPos.2.2.2.2.1, congrArg PortfolioHeader.totalLockedMm hPos.2.2.2.1,
        (by decide +kernel : (pflOf sampleLpPflAcct).capital.toNat = 1000000),
        (by decide +kernel : (pflOf sampleLpPflAcct).totalLockedMm.toNat = 0),
        (by decide +kernel : (byteArrayReadU64 depCoreIx 1).toNat = 250000)]

def cancelMetas : List TxAccMeta := [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩]
def cancelSigners : List Pubkey := [sampleUser2Key]
def cancelIx : ByteArray := ByteArray.mk #[6]
private def cancelS0 : SvmState :=
  serializeTx sampleDb0 cancelMetas cancelSigners cancelIx sampleVaultLpConfig.vaultProgId
private def cancelPost : SvmState := stepPost (handleCancelWithdrawVault ACC_MEM_LO cancelS0)
theorem witness_vaultCancelQueue_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      vaultPendingOf c' sampleUser2RecKey = 0 :=
  ⟨commitTx sampleDb0 cancelMetas cancelSigners cancelPost,
    .vaultCancelQueue cancelMetas cancelSigners cancelIx cancelPost
      ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩ (by decide)
      (ro_of_all (by decide : cancelMetas.all (fun m => !m.isWritable || m.key != sampleLpPflKey) = true))
      (of_stepOkVal (by decide +kernel : stepOkVal (handleCancelWithdrawVault ACC_MEM_LO cancelS0) () = true)),
    by decide +kernel⟩

end Percolator.Verify.AbstractVaultPackLpSteps
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultPackLpSteps."