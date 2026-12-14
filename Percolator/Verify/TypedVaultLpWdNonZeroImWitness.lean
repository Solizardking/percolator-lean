import Percolator.Verify.TypedVaultLpWdAuthGate
import Percolator.Verify.TypedVaultLpWdNonZeroImPre
import Percolator.Verify.TypedVaultLpStep
import LeanSVM.Verify.Hygiene

/-!
Closed concrete positive-payout withdrawal witnesses with **NONZERO IM** (`totalIm > 0`):
1. `witness_nonzero_im_withdraw_pass`: closed, atomic linked-CPI `VaultLpStep.vaultWithdrawCpi`
   witness on `sampleDbIm 100000` (`slot = 10`, `capital = 1000000`, `totalIm = 100000 > 0`,
   `payout = 200000 > 0` leaving `800000` with `100000 ≤ 800000 / 5 = 160000`) under the real
   `vaultLinkedPre` / `vaultLinkedCpi` (ZERO `deferredCoreCpiHandler`!).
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
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpWdNonZeroImFixture
open Percolator.Verify.TypedVaultLpWdNonZeroImPre

private theorem wdrIm_nonDup_all :
    (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners).all (fun s => !s.isDup) = true := by
  decide +kernel

private theorem sampleDbIm100k_pfl_lk :
    (sampleDbIm 100000).accts sampleLpPflKey =
      some (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm 100000)) := by
  change (sampleAcctsIm 100000).find? (fun a => a.key == sampleLpPflKey) = _
  unfold sampleAcctsIm
  apply List.find?_cons_of_pos
  decide +kernel

private theorem sampleDbIm100k_vault_lk :
    (sampleDbIm 100000).accts sampleVaultKey = some sampleVaultAcct := by
  change (sampleAcctsIm 100000).find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
  unfold sampleAcctsIm
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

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

/-- Closed atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` witness with **NONZERO IM**
(`totalIm = 100000 > 0`, `slot = 10`, `capital = 1000000`, `payout = 200000 > 0`, leaving
`800000` with `100000 ≤ 800000 / 5 = 160000`) under the real `vaultLinkedPre` / `vaultLinkedCpi`
(ZERO `deferredCoreCpiHandler`!). -/
theorem witness_nonzero_im_withdraw_pass :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        (sampleDbIm 100000) c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 ∧
      (pflOf postPfl).totalIm.toNat = 100000 ∧
      0 < (pflOf postPfl).totalIm.toNat ∧
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hMk, hRoom, hCpi⟩ := wdrIm_run_ok
  let bPv : TxSlotBundle (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx
      sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrIm_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem
          (l := txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrIm_nonDup_all _ hMem }
  have hWr5 : ∀ m5, wdrImMetas[5]? = some m5 → m5.isWritable = true := by
    intro m5 hm
    cases Option.some.inj hm
    rfl
  have hRecRO : ∀ m ∈ wdrImMetas, m.isWritable = true → m.key ≠ sampleOtherRecKey := by
    have hAll : wdrImMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true := by
      decide +kernel
    intro m hm hw
    have h1 := List.all_eq_true.mp hAll m hm
    rw [hw] at h1
    simpa using h1
  have hTrailNd : ∀ j : Fin wdrImMetas.length, 11 ≤ j.val → j.val < 11 + (1 : UInt64).toNat →
      ((txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners)[j.val]'(by
        rw [txAccSpecs_length]
        exact j.isLt)).isDup = false := fun j _ _ => by
    have hMem := List.getElem_mem
      (l := txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners)
      (n := j.val) (by rw [txAccSpecs_length]
                       exact j.isLt)
    simpa using List.all_eq_true.mp wdrIm_nonDup_all _ hMem
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      (sampleDbIm 100000) (commitTx (sampleDbIm 100000) wdrImMetas wdrImSigners tPv) :=
    .vaultWithdrawCpi wdrImMetas wdrImSigners wdrImIx a 200000 mk 1 uB2 tPv bPv
      (by decide) (by decide) rfl rfl rfl hWr5 hRecRO hRoom (by decide) (by decide)
      hTrailNd (fun _ => hMk) hPre hCpi
  have hTot0 : vaultTotalShares (sampleDbIm 100000) sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [sampleDbIm100k_vault_lk]
    decide +kernel
  have hLiveIm : TypedVaultLpReceiptNi.VaultLiveAt sampleVaultProgId sampleVaultKey (sampleDbIm 100000) :=
    ⟨⟨sampleVaultAcct, sampleDbIm100k_vault_lk, rfl, by decide +kernel, by decide +kernel⟩,
      hTot0.symm ▸ by decide⟩
  obtain ⟨postPfl, hPostPfl, hZeroOrDeb, hEqPost, _, _, _, _, _, hTotPost, _, _, _⟩ :=
    TypedVaultLpWdAuthGate.withdraw_authentic_pos_post_gate wdrIm_bounds rfl rfl rfl
      hWr5 hLiveIm sampleDbIm100k_pfl_lk rfl (by decide +kernel) (by decide +kernel)
      hRoom (by decide) (by decide) hTrailNd (fun _ => hMk) hPre hCpi
  have hReal0 : VaultRealizedEquity (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
      (samplePflDataWithIm 100000)) = 1000000 := by decide +kernel
  have hIm0 : (pflOf (wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
      (samplePflDataWithIm 100000))).totalIm.toNat = 100000 := by decide +kernel
  have hBurn : (byteArrayReadU64 wdrImIx 1).toNat = 200000 := by decide +kernel
  have hIm100k : (pflOf postPfl).totalIm.toNat = 100000 := by
    rcases hZeroOrDeb with ⟨hZ, _, _⟩ | ⟨_, hNeg⟩
    · exact absurd hZ (by decide)
    · rw [congrArg PortfolioHeader.totalIm hNeg.2.2.2.2.1, hIm0]
  have hReal800 : VaultRealizedEquity postPfl = 800000 := by
    rw [hEqPost, hReal0]
    decide
  refine ⟨_, postPfl, hStep, ?_, hPostPfl, hReal800, hIm100k, by omega, by omega⟩
  rw [show sampleVaultKey = sampleVaultLpConfig.vaultKey from rfl, hTotPost,
    show sampleVaultLpConfig.vaultKey = sampleVaultKey from rfl, hTot0, hBurn]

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
