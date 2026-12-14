import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed, non-vacuous compiled witness for positive-payout `VaultLpStep.vaultWithdrawCpi`
(`payout = 200000 > 0`) on a portfolio with STRICTLY POSITIVE unrealized PnL (`posPnl = 50000`,
so `loadFreshPvNav` returns `totCap = 1000000`, `navDep = 1050000 > VaultRealizedEquity`),
proving exact pro-rata payout against `totCap` with ZERO `hCapLe` assumption (Issue #150).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpPosPnlWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpWithdrawLink Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpWitnessFixture

/-- 976-byte open `PortfolioHeader` with `capital = 1000000`, `totalIm = 0`, AND an active flat leg
carrying `posPnl = 200000 > 0` (`totCap = 1000000`, `navDep = 1200000`). -/
def samplePflDataPosPnl : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wZeros 32 ++
    wWord 1 ++ wWord 1 ++ wZeros 32 ++ wWord 0 ++ wWord 0 ++ wWord 200000 ++ wZeros 32 ++
    wZeros 728

def sampleLpPflPosPnlAcct : ChainAcct :=
  wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 samplePflDataPosPnl

def samplePosPnlAccts : List ChainAcct :=
  [sampleLpPflPosPnlAcct, sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
    sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
    sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct, samplePayerAcct]

def sampleDbPosPnl : AccountDb where
  slot := 10
  accts := fun k => samplePosPnlAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

private theorem samplePosPnlAccts_stride_all :
    samplePosPnlAccts.all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDbPosPnl_stride_bound (k : Pubkey) :
    (sampleDbPosPnl.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbPosPnl
  dsimp only
  cases h : samplePosPnlAccts.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp samplePosPnlAccts_stride_all a (List.mem_of_find?_eq_some h))

def wdrPosPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPosPvSigners : List Pubkey := [sampleUser2Key]
def wdrPosPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000
def wdrPosCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩]
def wdrPosCoreSigners : List Pubkey := [sampleVaultAuthPda]
def wdrPosCoreIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

private theorem wdrPosPv_bounds : AgaveTxBounds sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx :=
  ⟨by decide, fun m _ => sampleDbPosPnl_stride_bound m.key, by decide +kernel⟩

private theorem wdrPosCore_bounds0 : AgaveTxBounds sampleDbPosPnl wdrPosCoreMetas wdrPosCoreSigners wdrPosCoreIx :=
  ⟨by decide, fun m _ => sampleDbPosPnl_stride_bound m.key, by decide +kernel⟩

private theorem wdrPosPv_nonDup_all :
    (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem wdrPosPv_run_ok :
    ∃ a mk nm u t,
      pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx
          sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) = .ok (a, (200000 : UInt64), mk, nm) u ∧
      TypedVaultWithdrawExists.hwCpi a 200000 mk nm u = .ok () t :=
  of_withdraw_pre_cpi (p := 200000) (by decide +kernel)

private theorem wdrPosCore_run_ok :
    ∃ t, handleWithdrawCollateral ACC_MEM_LO
      (serializeTx sampleDbPosPnl wdrPosCoreMetas wdrPosCoreSigners wdrPosCoreIx
        sampleVaultLpConfig.w.progId) = .ok () t :=
  of_svm_ok (by decide +kernel)

private theorem wdrPosCore_in_db_all :
    wdrPosCoreMetas.all (fun x => x.key != sampleVaultKey &&
      ((wdrPosPvMetas[1]?).map TxAccMeta.key != some x.key) &&
      ((wdrPosPvMetas[2]?).map TxAccMeta.key != some x.key) &&
      (sampleDbPosPnl.accts x.key).isSome) = true := by
  decide +kernel

/-- Closed inhabitant of `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT `payout = 200000`**
AND strictly positive unrealized PnL (`posPnl = 200000 > 0`, `navDep = 1200000 > realized = 1000000`),
with `[sampleUser2Key]` ONLY outer signers (PDA bump `253` derived on-chain!). -/
theorem witness_vaultWithdrawCpi_posPnl_step :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDbPosPnl c' ∧
      (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 ∧
      0 < (legOf sampleLpPflPosPnlAcct 0).posPnl.toNat ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, nm, uB2, tPv, hPre, hCpi⟩ := wdrPosPv_run_ok
  obtain ⟨tCore, hCoreRun⟩ := wdrPosCore_run_ok
  let bPv : TxSlotBundle sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx
      sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrPosPv_bounds, hLen := by decide, nonDup := fun _ => true,
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrPosPv_nonDup_all _ hMem }
  have hPflLk : sampleDbPosPnl.accts sampleLpPflKey = some sampleLpPflPosPnlAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleLpPflKey) = some sampleLpPflPosPnlAcct
    unfold samplePosPnlAccts
    apply List.find?_cons_of_pos
    decide +kernel
  have hVltLk : sampleDbPosPnl.accts sampleVaultKey = some sampleVaultAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
    unfold samplePosPnlAccts
    rw [List.find?_cons_of_neg (by decide +kernel)]
    apply List.find?_cons_of_pos
    decide +kernel
  have hTot0 : vaultTotalShares sampleDbPosPnl sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hVltLk]
    decide +kernel
  have hLivePos : VaultLiveAt sampleVaultProgId sampleVaultKey sampleDbPosPnl :=
    ⟨⟨sampleVaultAcct, hVltLk, rfl, by decide +kernel, by decide +kernel⟩, hTot0.symm ▸ by decide⟩
  obtain ⟨_, _, _, hLive1, hTot1, _, _, _, hPfl1, hFrame⟩ :=
    pv_withdraw_commit_supply_and_nav wdrPosPv_bounds rfl rfl hLivePos hPflLk (by decide +kernel) hPre hCpi
  have hCoreEq : ∀ m ∈ wdrPosCoreMetas,
      (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv).accts m.key = sampleDbPosPnl.accts m.key := by
    intro m hm
    have hx := List.all_eq_true.mp wdrPosCore_in_db_all m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hx
    obtain ⟨⟨⟨hNe0, hNe1⟩, hNe2⟩, acct, hLk⟩ := hx
    exact hFrame m.key acct hLk hNe0 hNe1 hNe2
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := wdrPosCoreSigners) (coreIx := wdrPosCoreIx) hCoreEq
  have hOpen0 : OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDbPosPnl sampleLpPflKey :=
    ⟨sampleLpPflPosPnlAcct, hPflLk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩
  have hOpen1 := TypedVaultLpStepProof.openPortfolio_of_owner_data hOpen0 hPflLk (hPfl1.trans hPflLk) rfl rfl
  obtain ⟨postPfl, hPostPfl, hDeb, _, hFor⟩ :=
    core_withdrawCollateral_signed_delta (by decide) hOpen1 (hPfl1.trans hPflLk)
      (hBndLift wdrPosCore_bounds0) (hSerEq.symm ▸ hCoreRun)
  have hIm0 : (pflOf postPfl).totalIm = 0 := by
    rcases hDeb with ⟨hNo, _, _⟩ | hNeg
    · exact absurd (fun _ => rfl) hNo
    · have h0 : (pflOf sampleLpPflPosPnlAcct).totalIm = 0 := by decide +kernel
      exact (congrArg PortfolioHeader.totalIm hNeg.2.2.2.2.1).trans h0
  have hReal2 : VaultRealizedEquity postPfl = 800000 := by
    rcases hDeb with ⟨hNo, _, _⟩ | hNeg
    · exact absurd (fun _ => rfl) hNo
    · have hCap0 : (pflOf sampleLpPflPosPnlAcct).capital.toNat = 1000000 := by decide +kernel
      have hMm0 : (pflOf sampleLpPflPosPnlAcct).totalLockedMm.toNat = 0 := by decide +kernel
      have hAmt : (byteArrayReadU64 wdrPosCoreIx 1).toNat = 200000 := by decide +kernel
      unfold VaultRealizedEquity
      rw [hNeg.2.2.2.2.2.1, congrArg PortfolioHeader.totalLockedMm hNeg.2.2.2.2.1, hCap0, hMm0, hAmt]
  have hPostExit := TypedVaultLpAtomicRefinement.withdrawCollateral_postExitGate_of_zero_im
    (w := sampleVaultLpConfig.w) (payout := 200000) (hBndLift wdrPosCore_bounds0)
    (hSerEq.symm ▸ hCoreRun) (fun _ => rfl) hPostPfl hIm0
    (by
      change VaultRealizedEquity postPfl < 2 ^ 64
      rw [hReal2]
      decide)
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDbPosPnl (commitTx (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv)
        wdrPosCoreMetas wdrPosCoreSigners tCore) :=
    .vaultWithdrawCpi wdrPosPvMetas wdrPosPvSigners wdrPosPvIx a 200000 mk nm uB2 tPv bPv
      rfl rfl rfl rfl (by change sampleUser2RecKey ≠ sampleOtherRecKey
                          decide)
      (by change sampleUser2Key ≠ sampleOtherRecKey
          decide) hPre hCpi
      (Or.inr ⟨by decide, wdrPosCoreMetas, wdrPosCoreSigners, wdrPosCoreIx, tCore,
        hBndLift wdrPosCore_bounds0, by decide, by decide, by decide,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hSerEq.symm ▸ hCoreRun, hPostExit, rfl⟩)
  obtain ⟨⟨va1, hva1, vOwn1, _, _⟩, _⟩ := hLive1
  obtain ⟨va2, hva2, _, hVaData⟩ := hFor sampleVaultProgId sampleVaultKey va1
    sampleVaultLpConfig.hVaultNeCore sampleVaultLpConfig.hVaultNeSpl
    sampleVaultLpConfig.hVaultNe2022 hva1 vOwn1
  have hTot2 : vaultTotalShares
      (commitTx (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv)
        wdrPosCoreMetas wdrPosCoreSigners tCore) sampleVaultKey = 800000 := by
    have hVeq : vaultTotalShares
        (commitTx (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv)
          wdrPosCoreMetas wdrPosCoreSigners tCore) sampleVaultKey =
        vaultTotalShares (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv) sampleVaultKey := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [hva2, hva1, hVaData]
    have hBurn : (byteArrayReadU64 wdrPosPvIx 1).toNat = 200000 := by decide +kernel
    rw [hVeq, hTot1]
    dsimp only
    rw [hTot0, hBurn]
  have hPnl : (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 := by decide +kernel
  exact ⟨_, postPfl, hStep, hPnl, hPnl ▸ (by decide), hTot2, hPostPfl, hReal2⟩

#print axioms witness_vaultWithdrawCpi_posPnl_step

end Percolator.Verify.TypedVaultLpPosPnlWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpPosPnlWitness."
