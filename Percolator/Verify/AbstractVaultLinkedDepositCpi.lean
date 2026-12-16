import Percolator.Verify.AbstractVaultDepositTail
import Percolator.Verify.AbstractAuthenticLinkedStage
import LeanSVM.Verify.Hygiene

/-!
The staged Core `DepositCollateral` CPI of `PercolatorVault` Op 2, with the syscall-state facts the linked
Core replay needs (Issue #176).

`deposit_cpi_linked_spec` re-runs the staging of `AbstractVaultDeposit.deposit_body_spec` and keeps what that
theorem drops: the transaction allocation counter at the syscall state `u`, the opcode byte and the amount
word of the 9-byte instruction, and the linked callee list.
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractAuthenticLinkedStage Percolator.Verify.AbstractExactVaultSpecFrame

/-- **Staged vault deposit CPI**: a successful `cpiVaultTransfer7 .. DepositCollateral` from a state whose
    seven-account table holds `dex .. tp` exposes the syscall state `u`, the wire, the successful
    `sysInvokeSignedC` ending in the final state `t`, and the configuration fields at `u`. -/
theorem deposit_cpi_linked_spec {s t : SvmState} {pp dex pfl owner token mint vault tp : AccountView}
    {accs : Ptr} {amount : UInt64} (room : StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (t0 : s.readU64 (accs + 0) = dex) (t1 : s.readU64 (accs + 8) = pfl) (t2 : s.readU64 (accs + 16) = owner)
    (t3 : s.readU64 (accs + 24) = token) (t4 : s.readU64 (accs + 32) = mint)
    (t5 : s.readU64 (accs + 40) = vault) (t6 : s.readU64 (accs + 48) = tp)
    (run : cpiVaultTransfer7 pp accs IxOp.depositCollateral amount 0 0 0 0 0 s = .ok () t) :
    let L := depositLayout (s.stackSp - 1208) dex pfl owner token mint vault tp
    ∃ u, CpiInvokeSpec s u L.call pp ⟨s.stackSp - 1208 + 1120, 9⟩ L.entries L.views ∧
      sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen L.call.seedsPtr L.call.seedsLen u = .ok 0 t ∧
      u.txDataAllocated = s.txDataAllocated ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.mem (L.call.inv u).dataPtr = IxOp.depositCollateral ∧
      memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = amount := by
  intro L
  rw [deposit_cpi_body_shape, t0, t1, t2, t3, t4, t5, t6] at run
  let buf := s.stackSp - 1208
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  obtain ⟨alloc, _, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room nz (rfl : _ = buf)
  obtain ⟨s2, sM, sI, u, op, metas, infos, hdr, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) pp IxOp.depositCollateral
      amount bg (deposit_fits bg dex pfl owner token mint vault tp) mems rfl rfl rfl
      (by decide) (by simp [L, depositLayout, depositEntries]) (by simp [L, depositLayout]) (by decide)
  change writeMetasList (buf + 40) (depositEntries dex pfl owner token mint vault tp) s2 = .ok () sM at metas
  change writeInfosList (buf + 280) [dex, pfl, owner, token, mint, vault, tp] sM = .ok () sI at infos
  change writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () u at hdr
  unfold depositCpiBody at run
  rw [bind_at alloc, bind_at op, bind_at metas, bind_at infos, bind_at hdr] at run
  have step : CpiStep L.call 0 u t := cpi_require_rc0_elim (err := id) run
  obtain ⟨hOp, hAmt⟩ := bytesReady_op_amt bytes
  have hDp : (L.call.inv u).dataPtr = buf + 1120 := wire.dataPtr
  refine ⟨u, wire, step, scratch.txAlloc, cfg.2.2, ?_, ?_⟩
  · rw [hDp]
    exact hOp
  · rw [hDp]
    exact hAmt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositCpi."
end Percolator.Verify.AbstractVaultLinkedDepositCpi
