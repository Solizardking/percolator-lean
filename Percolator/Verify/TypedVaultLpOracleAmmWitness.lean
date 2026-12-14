import Percolator.Verify.TypedVaultLpOracleAmmStep3
import Percolator.Verify.TypedVaultLpHistory

/-!
Closed, non-vacuous compiled witness for `VaultLpStep.coreOracleAmmFill` (Issues #131, #150,
Astra 6.3 P0 & P2 fix).

Executes REAL compiled Core Op 23 (`handleTradeWithMatcher`) with the real Agave-marshaling
`oracleAmmCpiHandler` (`marshalCpiCalleeState` + compiled `OracleAmmMatcher.handleOracleAmmQuote` +
`commitCpiCalleeWritable`) on an 8-account concrete `AccountDb`, closing a live 100,000-unit LP
short leg (`(legOf ammLpPflAcct 0).rawBasis = 100000` → `(legOf postPfl 0).rawBasis = 0`,
impossible for `.tick`) and instantiating `vault_lp_step_rule_bounded_ni` (extracting
`OracleAmmLpFillCert`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpOracleAmmFixture Percolator.Verify.TypedVaultLpOracleAmmStep3

/-- Closed compiled inhabitant of `VaultLpStep.coreOracleAmmFill` executing REAL Core Op 23 +
Agave-marshaling `oracleAmmCpiHandler` + compiled `OracleAmmMatcher.handleOracleAmmQuote`,
producing a concrete committed LP leg fill (`(legOf ammLpPflAcct 0).rawBasis = 100000` →
`(legOf postPfl 0).rawBasis = 0`, impossible for `.tick`) AND extracting `OracleAmmLpFillCert`
via `vault_lp_step_rule_bounded_ni`! -/
theorem witness_coreOracleAmmFill_headline :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .marketOrTakeover
        sampleDbAmm c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      (legOf ammLpPflAcct 0).rawBasis = 100000 ∧
      (legOf postPfl 0).rawBasis = 0 ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda c' sampleLpPflKey ∧
      VaultLpPortfolioDelta sampleVaultLpConfig .marketOrTakeover sampleDbAmm c' ammLpPflAcct postPfl ∧
      VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey c' ∧
      ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
        sampleOtherRecKey sampleOtherLpOwner c' := by
  obtain ⟨post, hRun, hPostRb⟩ := amm_core_run_ok
  let b : TxSlotBundle sampleDbAmm ammMetas ammSigners ammIx sampleVaultLpConfig.w.progId 6 :=
    { hB := amm_bounds, hLen := by decide, nonDup := fun _ => true,
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDbAmm ammMetas ammSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp amm_nonDup_all _ hMem }
  have hVRO : ammMetas.all (fun m => !m.isWritable || m.key != sampleVaultKey) = true := by decide
  have hRRO : ammMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true := by decide
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .marketOrTakeover
      sampleDbAmm (commitTx sampleDbAmm ammMetas ammSigners post) :=
    .coreOracleAmmFill ammMetas ammSigners ammIx 10 1000 post (by decide) amm_bounds b rfl
      (by change sampleMatcherProgId ≠ splTokenProgId
          decide)
      (by change sampleMatcherProgId ≠ systemProgId
          decide)
      (by decide +kernel) hRun
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hVRO m hm
        rw [hw] at h1
        change m.key ≠ sampleVaultKey
        simpa using h1)
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hRRO m hm
        rw [hw] at h1
        change m.key ≠ sampleOtherRecKey
        simpa using h1)
  have hOpen : OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDbAmm sampleLpPflKey :=
    ⟨ammLpPflAcct, amm_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩
  have hLive : VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDbAmm := by
    have hTot : vaultTotalShares sampleDbAmm sampleVaultKey = 1000000 := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [amm_vault_lk]
      decide +kernel
    exact ⟨⟨sampleVaultAcct, amm_vault_lk, rfl, by decide +kernel, by decide +kernel⟩,
      hTot.symm ▸ by decide⟩
  have hRec : ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
      sampleOtherRecKey sampleOtherLpOwner sampleDbAmm :=
    ⟨⟨sampleOtherRecAcct, amm_otherRec_lk, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, ⟨sampleOtherRecAcct, amm_otherRec_lk, by decide +kernel, by decide +kernel⟩⟩
  obtain ⟨⟨postPfl, hP', hOpen', hDelta, _⟩, hLive', ⟨_, _, _, _, hRec', _, _⟩⟩ :=
    vault_lp_step_rule_bounded_ni hStep hOpen amm_pfl_lk hLive hRec amm_otherRec_lk
  have hPreRb : (legOf ammLpPflAcct 0).rawBasis = 100000 := by decide +kernel
  have hPostRbEq : (legOf postPfl 0).rawBasis = 0 := by
    have hSz : postPfl.data.size = PflOff.size.toNat := by
      obtain ⟨p1, hP1, ⟨_, hS1, _⟩, _, _⟩ := hOpen'
      have hEqP : postPfl = p1 := Option.some.inj (hP'.symm.trans hP1)
      rw [hEqP]
      exact hS1
    have hRd := LeanSVM.Verify.commitTx_slot_readU64 sampleDbAmm ammMetas ammSigners post
      (j := 3) (by decide) rfl (by decide +kernel) (by decide +kernel) hP' 192
      (by rw [hSz]
          decide) (by decide +kernel)
    have hOffEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
        UInt64.ofNat 192 =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
          PortfolioHeader.size + Leg.rawBasisOff := by
      rw [u64_add_assoc]
      rfl
    have hLegEq : (legOf postPfl 0).rawBasis = byteArrayReadU64 postPfl.data 192 := by
      unfold legOf TypedStructArray.readSlotBytes TypedStructArray.slotOffNat
      change byteArrayReadU64 (sliceBytes postPfl.data 144 104) 48 = byteArrayReadU64 postPfl.data 192
      unfold byteArrayReadU64 byteArrayReadU32
      simp only [byteArrayRead_sliceBytes postPfl.data 144 104 48 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 49 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 50 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 51 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 52 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 53 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 54 (by decide),
        byteArrayRead_sliceBytes postPfl.data 144 104 55 (by decide)]
    rw [hLegEq, hRd, hOffEq]
    exact hPostRb
  exact ⟨commitTx sampleDbAmm ammMetas ammSigners post, postPfl, hStep, hP', hPreRb, hPostRbEq,
    hOpen', hDelta, hLive', hRec'⟩

#print axioms witness_coreOracleAmmFill_headline

end Percolator.Verify.TypedVaultLpOracleAmmWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmWitness."
