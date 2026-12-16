import Percolator.Verify.AbstractVaultLpDeferredCpi

/-!
Deferred-CPI memory-frame theorems for `cpiVaultTransfer7`, `cpiTakeoverLiquidateSigned`,
and `hwCpi` in linked atomic Vault + Core CPI steps (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpDeferredFrames

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultLpDeferredCpi

theorem add_hi2_lt {buf : Ptr} {sz a b : UInt64}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat) (hFit : a.toNat + b.toNat < sz.toNat) :
    (buf + a + b).toNat < STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hA : (buf + a).toNat = buf.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_toNat_noWrap (by omega), hA]
  omega

theorem stack_storeU8_bind {β : Type} {f : Unit → SolanaM β} {p off stk : Ptr} {v : UInt8}
    {s0 s t : SvmState} {r : β} (hCur : StackDeferredInv s0 stk s)
    (run : (storeU8 p off v >>= f) s = .ok r t)
    (hp : (p + off).toNat < STACK_MEM_HI.toNat) :
    ∃ u, StackDeferredInv s0 stk u ∧ f () u = .ok r t := by
  stack_step hCur run by omega
  exact ⟨_, hCur, run⟩

/-- `cpiVaultTransfer7` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem cpiVaultTransfer7_deferred_frame {perc : AccountView} {accs7 : Ptr} {op : UInt8}
    {amount vk : UInt64} {bump usePda : UInt8} {trail : AccountView} {nTrail : UInt64}
    {s t : SvmState} (room : 1208 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : cpiVaultTransfer7 perc accs7 op amount vk bump usePda trail nTrail s = .ok () t) :
    StackDeferredInv s (s.stackSp - 1208) t := by
  unfold cpiVaultTransfer7 at run
  obtain ⟨hTrLe, run⟩ := step_require run
  have hTr8 : nTrail.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hTrLe)
  iterate 7 (obtain ⟨_, _, hL, run⟩ := (bind_ok_iff ..).mp run
             cases hL)
  obtain ⟨buf, sB, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, -, hBufHi, hCur⟩ := stack_alloc_inv (n := 1208) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) room hAl
  repeat stack_step hCur run by stack_hi hBufHi
  split at run
  all_goals
    try
      obtain ⟨_, _, hT, run⟩ := (bind_ok_iff (appendTrailReadonlyLoop _ _ _ _ _) ..).mp run
      replace hCur := appendTrail_inv hCur hT hTr8 (by stack_hi hBufHi) (by stack_hi hBufHi)
    stack_step hCur run by stack_hi hBufHi
    dsimp only at run
    split at run
    · obtain ⟨_, _, hSd, run⟩ := (bind_ok_iff ..).mp run
      exact sysInvoke_inv (writeSeeds_inv hCur hSd (by stack_hi hBufHi)) run
    · exact sysInvoke_inv hCur run

/-- `cpiTakeoverLiquidateSigned` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem cpiTakeoverLiquidateSigned_deferred_frame {perc : AccountView} {accs9 : Ptr}
    {reqQty vk : UInt64} {bump : UInt8} {trail : AccountView} {nTrail : UInt64}
    {s t : SvmState} (room : 1928 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : cpiTakeoverLiquidateSigned perc accs9 reqQty vk bump trail nTrail s = .ok () t) :
    StackDeferredInv s (s.stackSp - 1928) t := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨hTrLe, run⟩ := step_require run
  have hTr16 : nTrail.toNat ≤ 16 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hTrLe)
  iterate 9 (obtain ⟨_, _, hL, run⟩ := (bind_ok_iff ..).mp run
             cases hL)
  obtain ⟨buf, sB, hAl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, -, hBufHi, hCur⟩ := stack_alloc_inv (n := 1928) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
    (by decide) room hAl
  repeat stack_step hCur run by stack_hi hBufHi
  split at run
  all_goals
    try
      obtain ⟨_, _, hT, run⟩ := (bind_ok_iff (appendTrailReadonlyLoop _ _ _ _ _) ..).mp run
      replace hCur := appendTrail_inv hCur hT hTr16 (by stack_hi hBufHi) (by stack_hi hBufHi)
    stack_step hCur run by stack_hi hBufHi
    obtain ⟨_, _, hSd, run⟩ := (bind_ok_iff ..).mp run
    exact sysInvoke_inv (writeSeeds_inv hCur hSd (by stack_hi hBufHi)) run

/-- `AbstractVaultWithdrawExists.hwCpi` under `deferredCoreCpiHandler` modifies strictly stack memory. -/
theorem hwCpi_deferred_frame {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} (room : 1264 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : u.cpiHandler = deferredCoreCpiHandler)
    (run : AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    MemStackOr u t (fun _ => False) := by
  unfold AbstractVaultWithdrawExists.hwCpi AbstractVaultWithdrawExists.hwGate at run
  by_cases hPos : payout > 0
  · simp only [hPos, ↓reduceIte] at run
    obtain ⟨accs7, sA, hAl, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, hSub, hABuf, hCur⟩ := stack_alloc_inv (n := 56) ⟨fun _ _ => rfl, rfl, hi, hHdl⟩
      (by decide) (Nat.le_trans (by decide) room) hAl
    repeat stack_step hCur run by stack_hi hABuf
    obtain ⟨_, _, hBp, run⟩ := (bind_ok_iff ..).mp run
    cases hBp
    obtain ⟨_, sX, hXfer, hGate⟩ := (bind_ok_iff ..).mp run
    have hFX := cpiVaultTransfer7_deferred_frame (hCur.2.1 ▸ hSub 1208 room) (hCur.2.1 ▸ hCur.2.2.1)
      hCur.2.2.2 hXfer
    obtain ⟨rfl, _⟩ := AbstractVaultLpNavMath.exit_gate_compiled_spec hGate
    exact hCur.1.trans_same hFX.1
  · simp only [hPos, ↓reduceIte] at run
    obtain ⟨rfl, _⟩ := AbstractVaultLpNavMath.exit_gate_compiled_spec run
    exact fun _ _ => rfl

#print axioms cpiVaultTransfer7_deferred_frame
#print axioms cpiTakeoverLiquidateSigned_deferred_frame
#print axioms hwCpi_deferred_frame

end Percolator.Verify.AbstractVaultLpDeferredFrames

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpDeferredFrames."
