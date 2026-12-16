import Percolator.Verify.AbstractVaultLpOracleAmmFixture
import Percolator.Verify.AbstractVaultLpHistory
import LeanSVM.Verify.Hygiene

/-!
# Kernel-Checked Live-AMM Core Op 23 Run and `VaultLpStep.coreOracleAmmFill` Witness

`amm_core_run_ok` evaluates the REAL compiled `handleTradeWithMatcher` together with the
Agave-marshaling `oracleAmmCpiHandler` (compiled `OracleAmmMatcher.handleOracleAmmQuote`) on the
8-account `sampleDbAmm` fixture by pure kernel reduction (`decide +kernel`), replacing the staged
symbolic front / CPI / back / trade-core refinement chain. `witness_coreOracleAmmFill_headline`
instantiates `VaultLpStep.coreOracleAmmFill` on that run (LP short leg `rawBasis: 100000 -> 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueLiveAmmRun

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultLpOracleAmmHandler
open Percolator.Verify.AbstractVaultLpDelta Percolator.Verify.AbstractVaultLpStep
open Percolator.Verify.AbstractVaultLpHistory Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultLpOracleAmmFixture

/-- Slot-3 (LP portfolio) leg-0 `rawBasis` pointer in the serialized `ammS0` input. -/
def ammLpBasisPtr : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
    PortfolioHeader.size + Leg.rawBasisOff

/-- Kernel-evaluated compiled run check (isolated so the reduction owns the whole declaration). -/
theorem amm_run_check : WitnessAuto.stepOkU64 (handleTradeWithMatcher ACC_MEM_LO ammS0) ammLpBasisPtr 0 = true := by
  decide +kernel

/-- Real compiled Core Op 23 + `oracleAmmCpiHandler` run on `ammS0`, closing the LP leg. -/
theorem amm_core_run_ok : ∃ post, handleTradeWithMatcher ACC_MEM_LO ammS0 = .ok () post ∧
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
        PortfolioHeader.size + Leg.rawBasisOff) = 0 :=
  WitnessAuto.of_stepOkU64 amm_run_check

/-- Canonical 6-slot bundle for the live-AMM fill transaction. -/
def ammBundle : TxSlotBundle sampleDbAmm ammMetas ammSigners ammIx sampleVaultLpConfig.w.progId 6 where
  hB := amm_bounds
  hLen := by decide
  nonDup := fun _ => true
  hNonDup := fun i _ => by
    have hMem := List.getElem_mem (l := txAccSpecs sampleDbAmm ammMetas ammSigners) (n := i.val)
      (by rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le i.isLt (by decide))
    simpa using List.all_eq_true.mp amm_nonDup_all _ hMem

theorem amm_vaultMatcher (va : ChainAcct) (hva : sampleDbAmm.accts sampleVaultLpConfig.vaultKey = some va) :
    byteArrayReadPubkey va.data PvOff.allowedMatcherProg.toNat = sampleVaultLpConfig.allowedMatcherProg := by
  cases Option.some.inj (hva.symm.trans amm_vault_lk)
  decide +kernel

theorem amm_len5 : ((mkCanonBundle (progId := sampleVaultLpConfig.w.progId) amm_bounds ammBundle.hLen).acct
    5).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide +kernel

/-- No writable meta of the fill transaction targets `k` (decided on the concrete meta list). -/
theorem amm_ro {k : Pubkey} (h : ammMetas.all (fun m => !m.isWritable || m.key != k) = true) :
    ∀ m ∈ ammMetas, m.isWritable = true → m.key ≠ k := fun m hm hw => by
  have h1 := List.all_eq_true.mp h m hm
  rw [hw] at h1
  simpa using h1

theorem amm_open : OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
    sampleVaultLpConfig.vaultAuthPda sampleDbAmm sampleLpPflKey :=
  ⟨ammLpPflAcct, amm_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem amm_live : VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDbAmm := by
  have hTot : vaultTotalShares sampleDbAmm sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [amm_vault_lk]
    decide +kernel
  exact ⟨⟨sampleVaultAcct, amm_vault_lk, rfl, by decide +kernel, by decide +kernel⟩, hTot.symm ▸ by decide⟩

theorem amm_rec : ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
    sampleOtherRecKey sampleOtherLpOwner sampleDbAmm :=
  ⟨⟨sampleOtherRecAcct, amm_otherRec_lk, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨sampleOtherRecAcct, amm_otherRec_lk, by decide +kernel, by decide +kernel⟩⟩

/-- Closed compiled inhabitant of `VaultLpStep.coreOracleAmmFill` executing REAL Core Op 23 +
Agave-marshaling `oracleAmmCpiHandler` + compiled `OracleAmmMatcher.handleOracleAmmQuote`, producing a
concrete committed LP leg fill (`rawBasis = 100000` to `rawBasis = 0`, impossible for `.tick`) AND
extracting `OracleAmmLpFillCert` via `vault_lp_step_rule_bounded_ni`. -/
theorem witness_coreOracleAmmFill_headline : ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .marketOrTakeover sampleDbAmm c' ∧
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
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .marketOrTakeover
      sampleDbAmm (commitTx sampleDbAmm ammMetas ammSigners post) :=
    .coreOracleAmmFill ammMetas ammSigners ammIx post (by decide) amm_bounds ammBundle rfl rfl
      amm_vaultMatcher amm_len5 hRun (amm_ro (by decide)) (amm_ro (by decide))
  obtain ⟨⟨postPfl, hP', hOpen', hDelta, _⟩, hLive', ⟨_, _, _, _, hRec', _, _⟩⟩ :=
    vault_lp_step_rule_bounded_ni hStep amm_open amm_pfl_lk amm_live amm_rec amm_otherRec_lk
  have hPostRbEq : (legOf postPfl 0).rawBasis = 0 := by
    have hSz : postPfl.data.size = PflOff.size.toNat := by
      obtain ⟨p1, hP1, ⟨_, hS1, _⟩, _, _⟩ := hOpen'
      rw [Option.some.inj (hP'.symm.trans hP1)]
      exact hS1
    have hRd := LeanSVM.Verify.commitTx_slot_readU64 sampleDbAmm ammMetas ammSigners post
      (j := 3) (by decide) rfl (by decide +kernel) (by decide +kernel) hP' 192
      (by rw [hSz]
          decide) (by decide +kernel)
    have hOffEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
        UInt64.ofNat 192 = ammLpBasisPtr := by
      unfold ammLpBasisPtr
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
  exact ⟨commitTx sampleDbAmm ammMetas ammSigners post, postPfl, hStep, hP', by decide +kernel, hPostRbEq,
    hOpen', hDelta, hLive', hRec'⟩

end Percolator.Verify.AbstractVaultQueueLiveAmmRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveAmmRun."
