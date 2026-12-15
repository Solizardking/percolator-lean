import Percolator.Verify.TypedVaultQueueNiSteps
import Percolator.Verify.TypedVaultQueueCpiPriv
import LeanSVM.Verify.Hygiene

/-!
# `cpiHandler` Preservation Across Pre-CPI `WithdrawVault` Execution

`getClockSlot`, `loadFreshPvNav` and `pvCheckDepositSpotAligned` are the first component of the
`PrivCfg` preservation proved in `TypedVaultQueueCpiPriv`. Only `pvApplyWithdrawReceipt` is
stepped here.
-/

namespace Percolator.Verify.TypedVaultQueueNiWithdrawCfg

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator PercolatorVault OracleAdapter
open Percolator.Verify.TypedVaultQueueCpiPriv

theorem getClockSlot_cpi {slot : UInt64} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : t.cpiHandler = s.cpiHandler :=
  (getClockSlot_priv room run).1

theorem loadFreshPvNav_cpi {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) :
    t.cpiHandler = s.cpiHandler :=
  (loadFreshPvNav_priv run).1

theorem spotAligned_cpi {vData ctx : Ptr} {pfl perc : AccountView} {isW : Bool} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () t) :
    t.cpiHandler = s.cpiHandler :=
  (spotAligned_priv room run).1

private theorem mul_cpi_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ u.cpiHandler = s.cpiHandler ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
  all_goals exact ⟨q, _, head, rfl, tail⟩


theorem applyWithdraw_cpi {receipt owner : AccountView} {rem burn : UInt64} {s t : SvmState}
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  unfold pvApplyWithdrawReceipt pvCommitExitQueue at run
  svm_symexec +split run using [mul_cpi_step]
  · have hZ := (zeroWords_metaPres _ _ _).cpiHandler hzero
    simp_all only [writeU64_cpiHandler, writeU32_cpiHandler]
  · simp_all only [writeU64_cpiHandler]
  · simp_all only [writeU64_cpiHandler]
  · simp_all only [writeU64_cpiHandler]

#print axioms getClockSlot_cpi
#print axioms loadFreshPvNav_cpi
#print axioms spotAligned_cpi
#print axioms applyWithdraw_cpi

end Percolator.Verify.TypedVaultQueueNiWithdrawCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWithdrawCfg."
