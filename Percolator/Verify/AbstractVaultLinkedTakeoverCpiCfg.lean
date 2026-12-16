import Percolator.Verify.AbstractLinkedTraceHead
import Percolator.Verify.AbstractVaultLinkedTakeoverPhases
import LeanSVM.Verify.Hygiene

/-!
Runtime configuration at the syscall state of the two CPI helpers of `PercolatorVault` Op 4 (Issue #176).

The wire lemmas of `AbstractShareLedgerVaultTakeoverCommit` describe the syscall state `u` of
`cpiTakeoverLiquidateSigned` and `cpiVaultTransfer7` up to memory, handler, caller and ghost trace.
`sys_state_cfg` adds the two fields the linked replay needs at `u`: the transaction data-allocation counter
and the linked-callee list are those of the helper's start state. It follows from `TraceHead` of the helper
(`th_cpiTakeoverLiquidateSigned`, `th_cpiVaultTransfer7`) and the trace equation of the wire.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractLinkedTraceHead

theorem sys_state_cfg {m : SolanaM Unit} (hm : TraceHead m) {s0 s1 u : SvmState}
    {ix infos n seeds ns : UInt64} (run : m s0 = .ok () s1) (hTrace : u.cpiTrace = s0.cpiTrace)
    (hSys : sysInvokeSignedC ix infos n seeds ns u = .ok 0 s1) :
    u.txDataAllocated = s0.txDataAllocated ∧ u.linkedCalleeProgs = s0.linkedCalleeProgs := by
  obtain ⟨hl, ext, ht, _, hi⟩ := hm.keep s0 () s1 run
  obtain ⟨hl2, ht2⟩ := sys_trace hSys
  rw [hTrace, ht] at ht2
  have hExt := List.append_cancel_left ht2
  exact ⟨(hi _ (by rw [hExt]
                   rfl)).symm.symm ▸ rfl, hl2.symm.trans hl⟩

th_derive appendTrailReadonlyLoop
th_derive cpiTakeoverLiquidateSigned
th_derive cpiVaultTransfer7

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg."
end Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg
