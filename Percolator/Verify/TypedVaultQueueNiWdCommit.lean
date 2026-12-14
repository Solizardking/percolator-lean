import Percolator.Verify.TypedVaultQueueNiWdBody
import LeanSVM.Verify.Hygiene

/-! # Concrete Non-Vacuous Op 3 (`WithdrawVault`) Commit-Level State-Change Witness -/

namespace Percolator.Verify.TypedVaultQueueNiWdCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiWdPre
open Percolator.Verify.TypedVaultQueueNiWdBody

private theorem wd_disj (p q l1 l2 : Ptr)
    (h : p.toNat + l1.toNat ≤ q.toNat ∨ q.toNat + l2.toNat ≤ p.toNat) : spansDisjoint p l1 q l2 := h

theorem vChainWd_facts :
    vaultTotalShares vChainWd vVaultKey = 1501 ∧
    vaultTotalPendingShares vChainWd vVaultKey = 501 ∧
    vChainWd ≠ vChain0 := by
  obtain ⟨postWd, hRun, hFr, hSh, hPend⟩ := vWdDispatch_ok
  have hEq : vChainWd = commitTx vChain0 vWdMetas [vWdOwn] postWd := by
    unfold vChainWd executeChainTxnWithCpi
    change (match PercolatorVault.dispatch ACC_MEM_LO vWdS0 with | .ok () s => _ | .err _ _ => _) = _
    rw [hRun]
  let b : TxSlotBundle vChain0 vWdMetas [vWdOwn] vWdIx vVaultProg 11 :=
    ⟨vBoundsWd, by decide, fun _ => true, fun k => by
      have hAll : ∀ i : Fin 11, ((txAccSpecs vChain0 vWdMetas [vWdOwn])[i.1]'(by
          rw [txAccSpecs_length]
          exact i.2)).isDup = false := by decide +kernel
      simp [hAll k]⟩
  have hHdr : AccMemUnchanged b.sPre postWd (b.slotPtr 0) 92 := fun x hx =>
    (hFr x (fun h => h.elim (fun hLo => by
        unfold inSpan at hx
        have hS : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat := by decide +kernel
        omega) (fun hW => by
      rcases hW with ((hR | hO) | hS) | hP
      · exact not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx hR
      · exact not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx hO
      · exact not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx hS
      · exact not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx hP))).symm
  have hW0 : WritableSlot b 0 := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hW0 (by decide +kernel) vLive0.1 hHdr
  have hV := slotReadback_isLiveVault hRb0 (by decide +kernel) vLive0.1 hMag0
  have hShC : vaultTotalShares vChainWd vVaultKey = 1501 := by
    rw [hEq, hV.2]
    exact congrArg UInt64.toNat hSh
  have hPendC : vaultTotalPendingShares vChainWd vVaultKey = 501 := by
    rw [hEq]
    unfold vaultTotalPendingShares
    have hD := hRb0.data_eq
    have hK0 : b.key 0 = vVaultKey := rfl
    have hA0 : b.acct 0 = vVaultAcct := by
      simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup vLookupVault]
    have hSz0 : (b.acct 0).data.size = 304 := by
      rw [hA0]
      decide +kernel
    rw [hK0, hSz0] at hD
    rw [hD, byteArrayReadU64_readByteArray postWd _ 304 PvOff.totalPendingShares.toNat
      (by decide) (by decide +kernel)]
    exact congrArg UInt64.toNat hPend
  refine ⟨hShC, hPendC, fun hEq0 => by
    have h0 := congrArg (fun c => vaultTotalShares c vVaultKey) hEq0
    have hPre : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
    omega⟩

end Percolator.Verify.TypedVaultQueueNiWdCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWdCommit."
