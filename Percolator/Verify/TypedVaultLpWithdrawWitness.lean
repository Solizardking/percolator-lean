import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed, non-vacuous compiled witnesses for `VaultLpStep.vaultCancelQueue` (Op 6) and
**POSITIVE-PAYOUT** `VaultLpStep.vaultWithdrawCpi` (`payout = 200000 > 0`, Op 3 + linked compiled
Core Op 7 `handleWithdrawCollateral` with WRITABLE `sampleLpPflKey`) — Issue #131, Astra 6.3
Findings #2, #3, #6.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawLink
open Percolator.Verify.TypedVaultLpCoreCpi Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpWitnessFixture

private theorem sampleAccts0_stride_all :
    sampleAccts0.all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDb0_stride_bound (k : Pubkey) :
    (sampleDb0.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDb0
  dsimp only
  cases h : sampleAccts0.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleAccts0_stride_all a (List.mem_of_find?_eq_some h))

/-! ### 1. Closed Compiled `VaultLpStep.vaultCancelQueue` Witness (Op 6) -/

def cancelMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩]
def cancelSigners : List Pubkey := [sampleUser2Key]
def cancelIx : ByteArray := ByteArray.mk #[6]

private theorem cancel_bounds : AgaveTxBounds sampleDb0 cancelMetas cancelSigners cancelIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem cancel_run_ok :
    ∃ t, handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) = .ok () t ∧
      vaultPendingOf (commitTx sampleDb0 cancelMetas cancelSigners t) sampleUser2RecKey = 0 := by
  have h : (match handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) with
    | .ok () t =>
      vaultPendingOf (commitTx sampleDb0 cancelMetas cancelSigners t) sampleUser2RecKey == 0
    | .err _ _ => false) = true := by
    decide +kernel
  cases hRun : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) with
  | err _ _ =>
    rw [hRun] at h
    cases h
  | ok u t =>
    cases u
    rw [hRun] at h
    exact ⟨t, rfl, beq_iff_eq.mp h⟩

/-- Closed inhabitant of `VaultLpStep.vaultCancelQueue` executing compiled Op 6 on `sampleDb0`
and clearing `sampleUser2RecKey`'s pending shares from `50000` to `0` (impossible for `.tick`). -/
theorem witness_vaultCancelQueue_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' ∧
      vaultPendingOf c' sampleUser2RecKey = 0 := by
  obtain ⟨t, hRun, hPend0⟩ := cancel_run_ok
  have hRO : cancelMetas.all (fun m => !m.isWritable || m.key != sampleLpPflKey) = true := by
    decide
  refine ⟨commitTx sampleDb0 cancelMetas cancelSigners t,
    .vaultCancelQueue cancelMetas cancelSigners cancelIx t cancel_bounds (by decide) ?_ hRun,
    hPend0⟩
  intro m hm hw
  have h1 := List.all_eq_true.mp hRO m hm
  rw [hw] at h1
  change m.key ≠ sampleLpPflKey
  simpa using h1

/-! ### 2. Closed Compiled POSITIVE-PAYOUT `VaultLpStep.vaultWithdrawCpi` Witness (Finding #2 & #3) -/

def wdrPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPvSigners : List Pubkey := [sampleUser2Key]
def wdrPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000

def wdrCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩]
def wdrCoreSigners : List Pubkey := [sampleVaultAuthPda]
def wdrCoreIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

private theorem wdrPv_bounds : AgaveTxBounds sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem wdrCore_bounds0 : AgaveTxBounds sampleDb0 wdrCoreMetas wdrCoreSigners wdrCoreIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩

private theorem wdrPv_nonDup_all :
    (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem wdrPv_run_ok :
    ∃ a mk nm u t,
      pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx
          sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) =
            .ok (a, (200000 : UInt64), mk, nm) u ∧
      TypedVaultWithdrawExists.hwCpi a 200000 mk nm u = .ok () t :=
  of_withdraw_pre_cpi (p := 200000) (by decide +kernel)

private theorem wdrCore_run_ok :
    ∃ t, handleWithdrawCollateral ACC_MEM_LO
      (serializeTx sampleDb0 wdrCoreMetas wdrCoreSigners wdrCoreIx
        sampleVaultLpConfig.w.progId) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem wdrCore_in_db0_all :
    wdrCoreMetas.all (fun x => x.key != sampleVaultKey &&
      ((wdrPvMetas[1]?).map TxAccMeta.key != some x.key) &&
      ((wdrPvMetas[2]?).map TxAccMeta.key != some x.key) &&
      (sampleDb0.accts x.key).isSome) = true := by
  decide +kernel

/-- Closed inhabitant of `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT `payout = 200000 > 0`**
executing BOTH compiled `pvWithdrawPreCpi` + `hwCpi` (with WRITABLE `sampleLpPflKey`) AND linked
compiled Core Op 7 `handleWithdrawCollateral` (`wdrCoreSigners = [sampleVaultAuthPda]` ONLY — real
SHA-256 PDA!), proving exact post-state `totalShares = 800000` & `VaultRealizedEquity = 800000`! -/
theorem witness_vaultWithdrawCpi_positive_step :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDb0 c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, nm, uB2, tPv, hPre, hCpi⟩ := wdrPv_run_ok
  obtain ⟨tCore, hCoreRun⟩ := wdrCore_run_ok
  let bPv : TxSlotBundle sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrPv_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrPv_nonDup_all _ hMem }
  have hLinkPv := pv_withdraw_commit_supply_and_nav wdrPv_bounds rfl rfl
    sample_vault_live.1 sample_pfl_lk (by decide +kernel) hPre hCpi
  obtain ⟨_, _, _, hLive1, hTot1, _, _, _, hPfl1, hFrame⟩ := hLinkPv
  have hCoreEq : ∀ m ∈ wdrCoreMetas,
      (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv).accts m.key = sampleDb0.accts m.key := by
    intro m hm
    have hx := List.all_eq_true.mp wdrCore_in_db0_all m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hx
    obtain ⟨⟨⟨hNe0, hNe1⟩, hNe2⟩, acct, hLk⟩ := hx
    exact hFrame m.key acct hLk hNe0 hNe1 hNe2
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := wdrCoreSigners) (coreIx := wdrCoreIx) hCoreEq
  have hCorePost : handleWithdrawCollateral ACC_MEM_LO
      (serializeTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners
        wdrCoreIx sampleVaultLpConfig.w.progId) = .ok () tCore := by
    rw [hSerEq]
    exact hCoreRun
  have hNe1 : bPv.key 1 ≠ sampleOtherRecKey := by
    change sampleUser2RecKey ≠ sampleOtherRecKey
    decide
  have hNe2 : bPv.key 2 ≠ sampleOtherRecKey := by
    change sampleUser2Key ≠ sampleOtherRecKey
    decide
  have hOpen1 := TypedVaultLpStepProof.openPortfolio_of_owner_data sample_pfl_open sample_pfl_lk
    (hPfl1.trans sample_pfl_lk) rfl rfl
  obtain ⟨postPfl, hPostPfl, hDeb, _, hFor⟩ :=
    core_withdrawCollateral_signed_delta (by decide) hOpen1 (hPfl1.trans sample_pfl_lk)
      (hBndLift wdrCore_bounds0) hCorePost
  have hIm0 : (pflOf postPfl).totalIm = 0 := by
    rcases hDeb with ⟨hNo, _, _⟩ | hNeg
    · exact absurd (fun _ => rfl) hNo
    · have h0 : (pflOf sampleLpPflAcct).totalIm = 0 := by decide +kernel
      exact (congrArg PortfolioHeader.totalIm hNeg.2.2.2.2.1).trans h0
  have hReal2 : VaultRealizedEquity postPfl = 800000 := by
    rcases hDeb with ⟨hNo, _, _⟩ | hNeg
    · exact absurd (fun _ => rfl) hNo
    · have hCap0 : (pflOf sampleLpPflAcct).capital.toNat = 1000000 := by decide +kernel
      have hMm0 : (pflOf sampleLpPflAcct).totalLockedMm.toNat = 0 := by decide +kernel
      have hAmt : (byteArrayReadU64 wdrCoreIx 1).toNat = 200000 := by decide +kernel
      unfold VaultRealizedEquity
      rw [hNeg.2.2.2.2.2.1, congrArg PortfolioHeader.totalLockedMm hNeg.2.2.2.2.1, hCap0, hMm0, hAmt]
  have hPostExit := TypedVaultLpAtomicRefinement.withdrawCollateral_postExitGate_of_zero_im
    (w := sampleVaultLpConfig.w) (payout := 200000) (hBndLift wdrCore_bounds0) hCorePost
    (fun _ => rfl) hPostPfl hIm0
    (by
      change VaultRealizedEquity postPfl < 2 ^ 64
      rw [hReal2]
      decide)
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 (commitTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners tCore) :=
    .vaultWithdrawCpi wdrPvMetas wdrPvSigners wdrPvIx a 200000 mk nm uB2 tPv bPv
      rfl rfl rfl rfl hNe1 hNe2 hPre hCpi
      (Or.inr ⟨by decide, wdrCoreMetas, wdrCoreSigners, wdrCoreIx, tCore,
        hBndLift wdrCore_bounds0, by decide, by decide, by decide,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hCorePost, hPostExit, rfl⟩)
  obtain ⟨⟨va1, hva1, vOwn1, _, _⟩, _⟩ := hLive1
  obtain ⟨va2, hva2, _, hVaData⟩ := hFor sampleVaultProgId sampleVaultKey va1
    sampleVaultLpConfig.hVaultNeCore sampleVaultLpConfig.hVaultNeSpl
    sampleVaultLpConfig.hVaultNe2022 hva1 vOwn1
  have hTot2 : vaultTotalShares
      (commitTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners tCore)
      sampleVaultKey = 800000 := by
    have hVeq : vaultTotalShares
        (commitTx (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) wdrCoreMetas wdrCoreSigners tCore)
        sampleVaultKey = vaultTotalShares (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) sampleVaultKey := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [hva2, hva1, hVaData]
    have hTot0 : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [sample_vault_lk]
      decide +kernel
    have hBurn : (byteArrayReadU64 wdrPvIx 1).toNat = 200000 := by decide +kernel
    rw [hVeq, hTot1]
    dsimp only
    rw [hTot0, hBurn]
  exact ⟨_, postPfl, hStep, hTot2, hPostPfl, hReal2⟩

#print axioms witness_vaultCancelQueue_step
#print axioms witness_vaultWithdrawCpi_positive_step

end Percolator.Verify.TypedVaultLpWithdrawWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawWitness."
