import Percolator.Verify.AbstractExactVaultSpecTakeover
import Percolator.Verify.AbstractVaultLpDeferredFrames

/-! # Exact Vault Spec: Op 4 Under The Deferred Core CPI Handler (Issue #171)

Under `deferredCoreCpiHandler` both CPIs of `handleVaultTakeoverLiquidate` are stack-only
(`cpiTakeoverLiquidateSigned_deferred_frame`, `cpiVaultTransfer7_deferred_frame`), so the one
byte-frame premise of `handleVaultTakeoverLiquidate_exact` is discharged by existing CPI frame
theorems and the vault record at the final state `t` is exact against the entry state `s`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecTakeoverDeferred
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultLpDeferredCpi Percolator.Verify.AbstractVaultLpDeferredFrames

/-- A stack-only step keeps every valid account span. -/
theorem region_of_stack {a b : SvmState} {base len : Ptr} (span : SpanValid base len)
    (frame : MemStackOr a b (fun _ => False)) : RegionAgreement a b base len :=
  ⟨span, fun x hx => frame x fun h => h.elim (fun low => by
    have := span.1
    unfold inSpan at hx
    omega) id⟩

/-- The CPI window of Op 4 (liquidation CPI, fee check, optional sweep CPI) keeps the vault span
    under the deferred Core handler. The hypotheses are the phase runs exported by the exact spec. -/
theorem window_of_deferred {perc fee dex pfl auth mint dexVault token trail : AccountView}
    {accs qty vk count victim mid gap preFee preRaw base : Ptr} {bump : UInt8} {postFee : UInt64}
    {s0 s1 s2 s3 : SvmState} (room : 3200 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (handler : s0.cpiHandler = deferredCoreCpiHandler) (span : SpanValid base PvOff.size)
    (liquidate : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1)
    (feeCheck : pvCheckTakeoverFee fee victim mid gap preFee preRaw s1 = .ok postFee s2)
    (sweep : (postFee > preFee ∧ ∃ accs7 u,
      takeoverSweepAccounts dex pfl auth fee mint dexVault token s2 = .ok accs7 u ∧
      cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u = .ok () s3) ∨
      (¬ postFee > preFee ∧ s3 = s2)) :
    RegionAgreement s0 s3 base PvOff.size := by
  obtain ⟨m01, sp1, _, h1⟩ := cpiTakeoverLiquidateSigned_deferred_frame (by omega) hi handler liquidate
  have h1928 : (1928 : UInt64).toNat = 1928 := rfl
  have sp1n : s1.stackSp.toNat = s0.stackSp.toNat - 1928 := by
    rw [sp1, u64_sub_toNat_noWrap (by omega), h1928]
  obtain ⟨m12, st12⟩ := takeover_fee_check_stack (by omega) (by omega) feeCheck
  have h2 := ((takeover_fee_config _ _ _ _ _ _ _ _ _ feeCheck).1).trans h1
  have lo2 := st12.1
  have hi2 := st12.2
  rcases sweep with ⟨_, accs7, u, prep, transfer⟩ | ⟨_, rfl⟩
  · obtain ⟨m2u, st2u, _⟩ := takeover_sweep_accounts_stack (by omega) (by omega) prep
    have hu := ((takeover_sweep_config _ _ _ _ _ _ _ _ _ _ prep).1).trans h2
    have lou := st2u.1
    have hiu := st2u.2
    obtain ⟨mu3, _⟩ := cpiVaultTransfer7_deferred_frame (by omega) (by omega) hu transfer
    exact region_of_stack span (((m01.trans_same m12).trans_same m2u).trans_same mu3)
  · exact region_of_stack span (m01.trans_same m12)

/-- Exact Op 4 record spec at the final state under the deferred Core handler: the vault record at
    `t` is the takeover model of the record at entry, with no byte-frame premise. The CPI frame used
    is the existing deferred-handler frame of both CPIs. `w` is the writable flag read at `s3`. -/
theorem handleVaultTakeoverLiquidate_exact_deferred {input : Ptr} {s t : SvmState}
    (room : 3400 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (handler : s.cpiHandler = deferredCoreCpiHandler)
    (run : handleVaultTakeoverLiquidate input s = .ok () t)
    (geometry : ∀ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s → SpanValid vault.dataPtr PvOff.size) :
    ∃ (vault pfl : AccountView) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (preFee postFee : UInt64) (w : Bool) (s3 : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      takeoverFinish vault pfl preFee postFee s3 = .ok () t ∧
      AccountView.isWritable vault s3 = .ok w s3 ∧
      VaultRec.read t vault.dataPtr =
        takeoverVault (VaultRec.read s vault.dataPtr) w (takeoverGained preFee postFee) := by
  obtain ⟨vault, pfl, _, fee, _, _, _, _, _, _, _, _, postFee, w, sGap, s0, _, _, s3, entry, _, _, _, _,
    _, _, stack, _, _, _, handler0, _, _, pre, _, liquidate, feeCheck, sweep, finish, writable, _, exact⟩ :=
    handleVaultTakeoverLiquidate_exact (by omega) hi run geometry
  have lo0 := stack.1
  have hi0 := stack.2
  exact ⟨vault, pfl, _, _, _, _, postFee, w, s3, entry.parsed, finish, writable,
    exact (window_of_deferred (by omega) (by omega) (handler0.trans handler) pre.valid liquidate feeCheck sweep)⟩

end Percolator.Verify.AbstractExactVaultSpecTakeoverDeferred

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecTakeoverDeferred."
