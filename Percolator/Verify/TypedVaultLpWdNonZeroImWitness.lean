import Percolator.Verify.TypedVaultLpWdAuthGate
import Percolator.Verify.TypedVaultLpCompiledWitness
import LeanSVM.Verify.Hygiene

/-!
Closed concrete positive-payout withdrawal witnesses with **NONZERO IM** (`totalIm > 0`):
1. `witness_nonzero_im_withdraw_pass`: `capital = 1000000`, `totalIm = 100000 > 0`,
   `payout = 200000 > 0` leaving `800000` (`100000 ≤ 800000 / 5 = 160000`), executing compiled
   `pvWithdrawPreCpi` (14-account `STATUS_WINDDOWN` tx) + compiled Core Op 7
   `handleWithdrawCollateral` + compiled post-debit `pvRequireExitGate` = `.ok () tCore`.
2. `witness_nonzero_im_over_cap_rejected`: `capital = 1000000`, `totalIm = 170000 > 160000`,
   `payout = 200000 > 0`, executing compiled Core Op 7 `handleWithdrawCollateral` + compiled
   post-debit `pvRequireExitGate` = `.err VErr.imCapExceeded sErr`, proving the post-debit exit
   gate actively fires on nonzero IM (Issue #150, Astra 6.3 P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWdNonZeroImWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpCompiledWitness

/-- 976-byte open `PortfolioHeader` bound to `sampleAmmCtxKey` with **NONZERO IM**
(`capital = 1000000`, `totalLockedMm = 0`, `totalIm = imVal`). -/
def samplePflDataWithIm (imVal : UInt64) : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord imVal ++ wPub sampleAmmCtxKey ++ wZeros 832

/-- 464-byte live `Market` in `STATUS_WINDDOWN (1)` (`marketId = 1`, `dex = concreteTypedWorld.dexKey`). -/
def sampleMktWinddownData : ByteArray :=
  wWord (MAGIC_MARKET.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++
    wPub concreteTypedWorld.dexKey ++ wZeros 416

def sampleAcctsIm (imVal : UInt64) : List ChainAcct :=
  [wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm imVal),
   sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
   sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
   sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct,
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 sampleMktWinddownData,
   wAcct sampleFeedKey systemProgId 1000000 (wZeros 64)]

def sampleDbIm (imVal : UInt64) : AccountDb where
  slot := 10
  accts := fun k => (sampleAcctsIm imVal).find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

/-- 14-account withdrawal tx (`11` base + `1` market + `1` ammCtx + `1` feed) for nonzero IM. -/
def wdrImMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩,
   ⟨sampleMktKey, false⟩, ⟨sampleAmmCtxKey, false⟩, ⟨sampleFeedKey, false⟩]

def wdrImSigners : List Pubkey := [sampleUser2Key]
def wdrImIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000

def wdrCoreImMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨sampleMktKey, false⟩]

def wdrCoreImSigners : List Pubkey := [sampleVaultAuthPda]
def wdrCoreImIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

private theorem sampleAcctsIm100k_stride_all :
    (sampleAcctsIm 100000).all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDbIm100k_stride_bound (k : Pubkey) :
    ((sampleDbIm 100000).acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbIm
  dsimp only
  cases h : (sampleAcctsIm 100000).find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleAcctsIm100k_stride_all a (List.mem_of_find?_eq_some h))

private theorem wdrCoreIm_bounds0 :
    AgaveTxBounds (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx :=
  ⟨by decide, fun m _ => sampleDbIm100k_stride_bound m.key, by decide +kernel⟩

private theorem sampleDbIm100k_pfl_lk :
    (sampleDbIm 100000).accts sampleLpPflKey =
      some (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm 100000)) := by
  change (sampleAcctsIm 100000).find? (fun a => a.key == sampleLpPflKey) = _
  unfold sampleAcctsIm
  apply List.find?_cons_of_pos
  decide +kernel

private theorem of_pre_ok {s0 : SvmState} {p m : UInt64}
    (h : (match pvWithdrawPreCpi ACC_MEM_LO s0 with
      | .ok (_, pay, _, nm) _ => pay == p && nm == m
      | .err _ _ => false) = true) :
    ∃ a mk u, pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a, p, mk, m) u := by
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hPre] at h
    cases h
  | ok res u =>
    rcases res with ⟨a, pay, mk, nm⟩
    rw [hPre] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨a, mk, u, rfl⟩

private theorem of_core_and_gate_ok {s0 : SvmState} {fData p : UInt64}
    (h : (match handleWithdrawCollateral ACC_MEM_LO s0 with
      | .ok () t =>
        match pvRequireExitGate fData p t with
        | .ok () _ => true
        | .err _ _ => false
      | .err _ _ => false) = true) :
    ∃ tCore,
      handleWithdrawCollateral ACC_MEM_LO s0 = .ok () tCore ∧
      pvRequireExitGate fData p tCore = .ok () tCore := by
  cases hCore : handleWithdrawCollateral ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hCore] at h
    cases h
  | ok u tCore =>
    cases u
    rw [hCore] at h
    dsimp only at h
    cases hGate : pvRequireExitGate fData p tCore with
    | err _ _ =>
      rw [hGate] at h
      cases h
    | ok u2 t2 =>
      cases u2
      have hSame : t2 = tCore := by
        unfold pvRequireExitGate at hGate
        svm_symexec hGate
        exact hpost
      subst hSame
      exact ⟨t2, rfl, hGate⟩

private theorem of_core_and_gate_err {s0 : SvmState} {fData p code : UInt64}
    (h : (match handleWithdrawCollateral ACC_MEM_LO s0 with
      | .ok () t =>
        match pvRequireExitGate fData p t with
        | .err c _ => c == code
        | .ok () _ => false
      | .err _ _ => false) = true) :
    ∃ tCore sErr,
      handleWithdrawCollateral ACC_MEM_LO s0 = .ok () tCore ∧
      pvRequireExitGate fData p tCore = .err code sErr := by
  cases hCore : handleWithdrawCollateral ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hCore] at h
    cases h
  | ok u tCore =>
    cases u
    rw [hCore] at h
    dsimp only at h
    cases hGate : pvRequireExitGate fData p tCore with
    | ok u2 _ =>
      cases u2
      rw [hGate] at h
      cases h
    | err c sErr =>
      rw [hGate] at h
      dsimp only at h
      have hEq : c = code := beq_iff_eq.mp h
      subst hEq
      exact ⟨tCore, sErr, rfl, hGate⟩

private theorem wdrIm_pre_ok :
    ∃ a mk u,
      pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx
          sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) =
        .ok (a, (200000 : UInt64), mk, (1 : UInt64)) u :=
  of_pre_ok (by decide +kernel)

private theorem wdrIm_core_and_gate_ok :
    ∃ tCore,
      handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx
          sampleVaultLpConfig.w.progId) = .ok () tCore ∧
      pvRequireExitGate
        (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs (sampleDbIm 100000) wdrCoreImMetas wdrCoreImSigners) 1))
        200000 tCore = .ok () tCore :=
  of_core_and_gate_ok (by decide +kernel)

/-- Concrete positive-payout withdrawal witness with **NONZERO IM** (`totalIm = 100000 > 0`,
`capital = 1000000`, `payout = 200000 > 0`, leaving `800000` with `100000 ≤ 800000 / 5 = 160000`):
both compiled `pvWithdrawPreCpi` (under real linked `calleeLinkedProgramCpiHandler`) and compiled
Core Op 7 `handleWithdrawCollateral` + compiled post-debit `pvRequireExitGate` succeed and commit
exact post-debit `VaultRealizedEquity postPfl = 800000` and `(pflOf postPfl).totalIm = 100000`. -/
theorem witness_nonzero_im_withdraw_pass :
    ∃ a mk u tCore postPfl,
      pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx
          sampleVaultLpConfig.vaultProgId deferredCoreCpiHandler) =
        .ok (a, (200000 : UInt64), mk, (1 : UInt64)) u ∧
      handleWithdrawCollateral ACC_MEM_LO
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
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 := by
  obtain ⟨a, mk, u, hPre⟩ := wdrIm_pre_ok
  obtain ⟨tCore, hCoreRun, hGateCore⟩ := wdrIm_core_and_gate_ok
  have hOpen0 : OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda (sampleDbIm 100000) sampleLpPflKey :=
    ⟨_, sampleDbIm100k_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩
  obtain ⟨postPfl, hPostPfl, hDeb, _, _⟩ :=
    core_withdrawCollateral_signed_delta (by decide) hOpen0 sampleDbIm100k_pfl_lk
      wdrCoreIm_bounds0 hCoreRun
  rcases hDeb with ⟨hNo, _, _⟩ | hNeg
  · exact absurd (fun _ => rfl) hNo
  · have hIm0 : (pflOf (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
        (samplePflDataWithIm 100000))).totalIm.toNat = 100000 := by decide +kernel
    have hCap0 : (pflOf (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
        (samplePflDataWithIm 100000))).capital.toNat = 1000000 := by decide +kernel
    have hMm0 : (pflOf (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
        (samplePflDataWithIm 100000))).totalLockedMm.toNat = 0 := by decide +kernel
    have hAmt : (byteArrayReadU64 wdrCoreImIx 1).toNat = 200000 := by decide +kernel
    have hIm100k : (pflOf postPfl).totalIm.toNat = 100000 := by
      rw [congrArg PortfolioHeader.totalIm hNeg.2.2.2.2.1, hIm0]
    have hReal800 : VaultRealizedEquity postPfl = 800000 := by
      unfold VaultRealizedEquity
      rw [hNeg.2.2.2.2.2.1, congrArg PortfolioHeader.totalLockedMm hNeg.2.2.2.2.1, hCap0, hMm0, hAmt]
    exact ⟨a, mk, u, tCore, postPfl, hPre, hCoreRun, hGateCore, hPostPfl,
      hReal800, hIm100k, by omega, by omega⟩

/-- Negative witness proving compiled `pvRequireExitGate` actively REJECTS over-cap nonzero IM
(`totalIm = 170000 > 160000 = 800000 / 5`) with `VErr.imCapExceeded` after Core Op 7 debits! -/
theorem witness_nonzero_im_over_cap_rejected :
    ∃ tCore sErr,
      handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx
          sampleVaultLpConfig.w.progId) = .ok () tCore ∧
      pvRequireExitGate
        (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners) 1))
        200000 tCore = .err VErr.imCapExceeded sErr :=
  of_core_and_gate_err (by decide +kernel)

#print axioms witness_nonzero_im_withdraw_pass
#print axioms witness_nonzero_im_over_cap_rejected

end Percolator.Verify.TypedVaultLpWdNonZeroImWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdNonZeroImWitness."
