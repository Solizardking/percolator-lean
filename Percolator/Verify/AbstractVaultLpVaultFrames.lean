import Percolator.Verify.AbstractVaultLpDeferredFrames
import Percolator.Verify.AbstractSameSlotPoolVaultCpi

/-!
Outer-Vault memory-frame theorems under `deferredCoreCpiHandler` for:
- `handleSetVaultMatcher` (strictly stack-only writes),
- `depositTransferTail` (strictly stack-only writes).

These prove outer Vault frame preservation on `lpPflKey` directly from compiled handler writes
WITHOUT requiring `lpPflKey` to be read-only in `pvMetas` (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpVaultFrames

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractVaultLpDeferredCpi
open Percolator.Verify.AbstractVaultLpDeferredFrames

/-- Compiled `handleSetVaultMatcher` under `deferredCoreCpiHandler` modifies strictly stack memory
(zero writes to ANY account slot, even when `vaultPfl` is writable in `pvMetas`). -/
theorem setVaultMatcher_deferred_frame {input : Ptr} {s t : SvmState}
    (room : 336 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : handleSetVaultMatcher input s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ :=
    AbstractSameSlotPoolVaultCpi.matcher_split run
  unfold AbstractSameSlotPoolVaultCpi.matcherCpi at run
  obtain ⟨buf, sB, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, -, hBufHi, hCur⟩ := stack_alloc_inv (n := 336) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) room hAl
  repeat stack_step hCur run by stack_hi hBufHi
  obtain ⟨_, _, hSd, run⟩ := (bind_ok_iff ..).mp run
  exact (sysInvoke_inv (writeSeeds_inv hCur hSd (by stack_hi hBufHi)) run).1

/-- `depositTransferTail` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem depositTransferTail_deferred_frame {perc dex pfl dep depTok mint dv tok : AccountView}
    {amount : UInt64} {s t : SvmState} (room : 1264 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : depositTransferTail perc dex pfl dep depTok mint dv tok amount s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  unfold depositTransferTail at run
  obtain ⟨accs7, sA, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hSub, hABuf, hCur⟩ := stack_alloc_inv (n := 56) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) (Nat.le_trans (by decide) room) hAl
  repeat stack_step hCur run by stack_hi hABuf
  exact hCur.1.trans_same (cpiVaultTransfer7_deferred_frame (hCur.2.1 ▸ hSub 1208 room)
    (hCur.2.1 ▸ hCur.2.2.1) hCur.2.2.2 run).1

#print axioms setVaultMatcher_deferred_frame
#print axioms depositTransferTail_deferred_frame

end Percolator.Verify.AbstractVaultLpVaultFrames

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpVaultFrames."
