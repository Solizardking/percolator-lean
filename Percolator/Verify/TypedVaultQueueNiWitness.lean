import Percolator.Verify.TypedVaultQueueNiTrace
import Percolator.Verify.TypedVaultQueueNiWdCommit
import Percolator.Verify.TypedVaultQueueNiDepCommit
import LeanSVM.Verify.Hygiene

/-!
# Concrete Compiled `PercolatorVault.dispatch` Non-Vacuity Witnesses (Issue #134)

Instantiates `compiled_vault_queue_ni` with concrete, state-changing, non-vacuous
executions of compiled `PercolatorVault.dispatch` on a realistic serialized `Chain`
(`vChain0`, `slot = 10`, `withdrawDelaySlots = 10`, protected receipt with reachable
`withdrawRequestSlot = 0`, `withdrawUnlockSlot = 10 = 0 + 10`, `Matured 10 0 5 10`):
1. **Op 3 (`WithdrawVault`)**: `vWdDispatch_ok` proves compiled Op 3 genuinely succeeds
   (`.ok () postWd`, `vChainWd ≠ vChain0`, `totalShares: 1502 → 1501`,
   `totalPendingShares: 502 → 501`) under `rejectCpiHandler_withdraw_contract`.
2. **Op 2 (`DepositVault`)**: `vDepDispatch_ok` + `vDepSpec` prove compiled Op 2 with
   committed-mode linked Core Op 6 (`DepositCollateral`) CPI genuinely succeeds
   (`.ok () postDep`, `vChainDep ≠ vChain0`, `totalShares: 1502 → 3004`,
   `2000 ≤ vaultCapNav vChainDep vPflKey`), certifying `VaultDepositCommitSpec` is non-vacuous.
3. **Op 6 (`CancelWithdrawVault`)**: compiled Op 6 succeeds (`vChainCancel ≠ vChain0`,
   `totalPendingShares: 502 → 501`).
-/

namespace Percolator.Verify.TypedVaultQueueNiWitness

open LeanSVM LeanSVM.Verify Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedWithdrawQueueNi (Matured)
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiTrace
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiWdBody
open Percolator.Verify.TypedVaultQueueNiWdCommit
open Percolator.Verify.TypedVaultQueueNiDepExec
open Percolator.Verify.TypedVaultQueueNiDepSpec
open Percolator.Verify.TypedVaultQueueNiDepCommit

private theorem vDepS0_eq :
    serializeTxWithLinkedCpi vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg vDepCpi
      [pubkeyToBytes vPercProg] = vDepS0 := rfl

private theorem vChainDep_eq :
    executeChainTxnWithLinkedCpi vChain0 vVaultProg PercolatorVault.dispatch vDepMetas [vOtherOwn]
      vDepIx vDepCpi [pubkeyToBytes vPercProg] = vChainDep := rfl

/-- Concrete state-changing compiled Op 3 (`WithdrawVault`) non-vacuity witness for
`compiled_vault_queue_ni`: compiled `PercolatorVault.dispatch` Op 3 genuinely returns
`.ok () postWd` and commits `totalShares: 1502 → 1501`, `totalPendingShares: 502 → 501`
while preserving the matured protected receipt (`withdrawUnlockSlot = 10 = 0 + 10`). -/
theorem compiled_vault_queue_ni_witness :
    ∃ (c0 c1 : Chain) (postWd : SvmState),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧
      PercolatorVault.dispatch ACC_MEM_LO vWdS0 = .ok () postWd ∧
      c1 ≠ c0 ∧
      byteArrayReadU64 (c0.acctOrEmpty vVaultKey).data PvOff.withdrawDelaySlots.toNat = 10 ∧
      byteArrayReadPubkey (c0.acctOrEmpty vVaultKey).data PvOff.vaultPortfolio.toNat = vPflKey ∧
      vaultTotalShares c0 vVaultKey = 1502 ∧
      vaultTotalShares c1 vVaultKey = 1501 ∧
      vaultTotalPendingShares c0 vVaultKey = 502 ∧
      vaultTotalPendingShares c1 vVaultKey = 501 ∧
      c1.accts vProtRec = c0.accts vProtRec ∧
      ProtectedVaultReceipt c1 vVaultProg vVaultKey vProtRec vProtOwn 500 500 10 800 0 ∧
      Matured 10 0 5 c1.slot.toNat ∧
      proratedClaimPayout 250 1000 1502 800 500 ≤
        proratedClaimPayout 250 (vaultCapNav c1 vPflKey)
          (vaultTotalShares c1 vVaultKey) 800 500 := by
  obtain ⟨postWd, hWdOk, _, _, _⟩ := vWdDispatch_ok
  obtain ⟨hSh1, hPend1, hNe⟩ := vChainWd_facts
  have hStepWd : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainWd :=
    .vaultWithdraw vWdMetas [vWdOwn] vWdIx rejectCpiHandler vBoundsWd
      (by decide +kernel) (by decide +kernel) (by
        intro m hm hw
        simp only [vWdMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | decide +kernel | contradiction)
      rfl rfl rejectCpiHandler_withdraw_contract
  have hTr : CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainWd := .snoc (.refl _) hStepWd
  have hMat0 : Matured 10 0 5 vChain0.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, hRecEq, hProt1, hMat1, hPay⟩ :=
    compiled_vault_queue_ni (burn := 250) vLive0 vProt0 hMat0 hTr
  have hNav0 : vaultCapNav vChain0 vPflKey = 1000 := by decide +kernel
  have hSh0 : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
  rw [hNav0, hSh0] at hPay
  exact ⟨vChain0, vChainWd, postWd, hTr, hWdOk, hNe, by decide +kernel, by decide +kernel,
    hSh0, hSh1, by decide +kernel, hPend1, hRecEq, hProt1, hMat1, hPay⟩

/-- Concrete state-changing compiled Op 2 (`DepositVault`) non-vacuity witness with
committed-mode linked Core Op 6 (`DepositCollateral`) CPI: proves `VaultDepositCommitSpec`
and `CompiledVaultQueueStep.vaultDeposit` are genuinely satisfiable on a real succeeding
`PercolatorVault.dispatch` execution (`totalShares: 1502 → 3004`, `vaultCapNav ≥ 2000`). -/
theorem compiled_vault_deposit_ni_witness :
    ∃ (c0 c1 : Chain) (postDep : SvmState),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧
      PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () postDep ∧
      c1 ≠ c0 ∧
      vaultTotalShares c0 vVaultKey = 1502 ∧
      vaultTotalShares c1 vVaultKey = 3004 ∧
      2000 ≤ vaultCapNav c1 vPflKey ∧
      c1.accts vProtRec = c0.accts vProtRec ∧
      ProtectedVaultReceipt c1 vVaultProg vVaultKey vProtRec vProtOwn 500 500 10 800 0 ∧
      Matured 10 0 5 c1.slot.toNat ∧
      proratedClaimPayout 250 1000 1502 800 500 ≤
        proratedClaimPayout 250 (vaultCapNav c1 vPflKey)
          (vaultTotalShares c1 vVaultKey) 800 500 := by
  obtain ⟨postDep, hDepOk, _⟩ := vDepDispatch_ok
  obtain ⟨hSh1, hNav1, hNe⟩ := vChainDep_facts
  have hStepDep : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainDep := by
    rw [← vChainDep_eq]
    exact .vaultDeposit vDepMetas [vOtherOwn] vDepIx vDepCpi (by
        intro m hm hw
        simp only [vDepMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | decide +kernel | contradiction)
      (fun post hRun =>
        vDepSpec post ((congrArg (PercolatorVault.dispatch ACC_MEM_LO) vDepS0_eq).symm.trans hRun))
  have hTr : CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainDep := .snoc (.refl _) hStepDep
  have hMat0 : Matured 10 0 5 vChain0.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, hRecEq, hProt1, hMat1, hPay⟩ :=
    compiled_vault_queue_ni (burn := 250) vLive0 vProt0 hMat0 hTr
  have hNav0 : vaultCapNav vChain0 vPflKey = 1000 := by decide +kernel
  have hSh0 : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
  rw [hNav0, hSh0] at hPay
  exact ⟨vChain0, vChainDep, postDep, hTr, hDepOk, hNe, hSh0, hSh1, hNav1, hRecEq, hProt1, hMat1, hPay⟩

/-- Concrete state-changing compiled Op 6 (`CancelWithdrawVault`) non-vacuity witness
preserving the matured protected receipt (`withdrawUnlockSlot = 10 = 0 + 10`). -/
theorem compiled_vault_cancel_ni_witness :
    ∃ (c0 c1 : Chain),
      CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec c0 c1 ∧
      c1 ≠ c0 ∧
      vaultTotalPendingShares c0 vVaultKey = 502 ∧
      vaultTotalPendingShares c1 vVaultKey = 501 ∧
      c1.accts vProtRec = c0.accts vProtRec ∧
      ProtectedVaultReceipt c1 vVaultProg vVaultKey vProtRec vProtOwn 500 500 10 800 0 ∧
      Matured 10 0 5 c1.slot.toNat ∧
      proratedClaimPayout 250 1000 1502 800 500 ≤
        proratedClaimPayout 250 (vaultCapNav c1 vPflKey)
          (vaultTotalShares c1 vVaultKey) 800 500 := by
  have hStepCancel : CompiledVaultQueueStep vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainCancel :=
    .vaultQueueOp vCancelMetas [vOtherOwn] vCancelIx defaultCpiHandler (by decide +kernel) vBoundsCancel
      (Or.inr (Or.inr (Or.inl (by decide +kernel)))) (by
        intro m hm hw
        simp only [vCancelMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · contradiction)
  have hTr : CompiledVaultQueueTrace vVaultProg vPercProg vVaultKey vPflKey vProtRec
      vChain0 vChainCancel := .snoc (.refl _) hStepCancel
  have hMat0 : Matured 10 0 5 vChain0.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, hRecEq, hProt1, hMat1, hPay⟩ :=
    compiled_vault_queue_ni (burn := 250) vLive0 vProt0 hMat0 hTr
  have hP0 : vaultTotalPendingShares vChain0 vVaultKey = 502 := by decide +kernel
  have hP1 : vaultTotalPendingShares vChainCancel vVaultKey = 501 := by decide +kernel
  have hNe : vChainCancel ≠ vChain0 := fun hEq => by
    have h01 := congrArg (fun c => vaultTotalPendingShares c vVaultKey) hEq
    omega
  have hNav0 : vaultCapNav vChain0 vPflKey = 1000 := by decide +kernel
  have hSh0 : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
  rw [hNav0, hSh0] at hPay
  exact ⟨vChain0, vChainCancel, hTr, hNe, hP0, hP1, hRecEq, hProt1, hMat1, hPay⟩

#print axioms compiled_vault_queue_ni_witness
#print axioms compiled_vault_deposit_ni_witness
#print axioms compiled_vault_cancel_ni_witness

end Percolator.Verify.TypedVaultQueueNiWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWitness."
