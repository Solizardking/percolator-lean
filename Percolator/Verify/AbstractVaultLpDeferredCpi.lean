import Percolator.Verify.AbstractVaultLpVaultGates
import Percolator.Verify.AbstractVaultQueueNiCommit

/-!
Deferred-CPI memory-frame core helpers for the outer `PercolatorVault` stage of linked atomic
Vault + Core CPI transitions (Issue #131).

In a 2-stage linked Vault + Core CPI step (`c -> cPv -> c'`), the outer Vault handler runs with
`deferredCoreCpiHandler` (which validates `cpiPrivilegesValid` — requiring `lpPflKey` to be
writable in `pvMetas` — while deferring Core's own writes to the linked Core execution `cPv -> c'`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpDeferredCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault

/-- Deferred CPI handler for the outer Vault stage of a 2-stage linked Vault+Core CPI step.
`sysInvokeSignedC` still checks `cpiPrivilegesValid` (so writable CPI targets must be writable in
the outer transaction), while memory changes of the callee are applied in the linked Core stage and
post-CPI Vault gates (`pvRequireExitGate`, `pvCheckTakeoverFee`, and the 10% IM entry cap) are
explicitly enforced on `postCore`/`c'` after Core commits (proved in `AbstractVaultLpAtomicRefinement`). -/
def deferredCoreCpiHandler : VerifyCpiHandler := fun mem _ => (0, mem)

/-- Bundled stack-only invariant threaded across CPI staging writes. -/
def StackDeferredInv (s0 : SvmState) (stk : Ptr) (s : SvmState) : Prop :=
  MemStackOr s0 s (fun _ => False) ∧ s.stackSp = stk ∧ stk.toNat ≤ STACK_MEM_HI.toNat ∧
  s.cpiHandler = deferredCoreCpiHandler

theorem wspan_lt_hi {p off : Ptr} {w : Nat} {x : Ptr}
    (hHi : p.toNat + off.toNat + w ≤ STACK_MEM_HI.toNat) (hw : WSpan (p + off) w x) :
    x.toNat < STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hX : x.toNat < 2 ^ 64 := x.toNat_lt
  unfold WSpan at hw
  rw [hAdd] at hw
  omega

/-- The invariant survives any stack-only step that keeps the stack pointer and the handler. -/
theorem StackDeferredInv.step {s0 s t : SvmState} {stk : Ptr} (hCur : StackDeferredInv s0 stk s)
    (hF : MemStackOr s t (fun _ => False)) (hS : t.stackSp = s.stackSp)
    (hC : t.cpiHandler = s.cpiHandler) : StackDeferredInv s0 stk t :=
  ⟨hCur.1.trans_same hF, hS.trans hCur.2.1, hCur.2.2.1, hC.trans hCur.2.2.2⟩

theorem add_hi1 {buf : Ptr} {sz off : UInt64} {w : Nat}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + w ≤ sz.toNat) :
    (buf + off).toNat + w ≤ STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [u64_add_toNat_noWrap (by omega)]
  omega

theorem add_hi2 {buf : Ptr} {sz a b : UInt64} {w : Nat}
    (hBuf : buf.toNat + sz.toNat ≤ STACK_MEM_HI.toNat)
    (hFit : a.toNat + b.toNat + w ≤ sz.toNat) :
    (buf + a + b).toNat + w ≤ STACK_MEM_HI.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hA : (buf + a).toNat = buf.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_toNat_noWrap (by omega), hA]
  omega

/-- Closes `(buf [+ a [+ b]]).toNat + w ≤ STACK_MEM_HI.toNat` from the buffer bound `h`. -/
scoped macro "stack_hi " h:term : tactic => `(tactic|
  ((with_reducible first
    | refine add_hi1 $h ?_
    | refine add_hi2 $h ?_
    | refine Nat.le_trans (Nat.add_le_add_left ?_ _) $h)
   decide))

/-- Advances the invariant `c` over one completed staging write `hm`, the bound is closed by `t`. -/
scoped macro "stack_op " c:ident hm:ident " by " t:tacticSeq : tactic => `(tactic|
  replace $c := StackDeferredInv.step $c (by
    with_reducible first
    | refine WireAuto.CpiBufAuto.storeU8_stackOnly ?_ $hm
    | refine WireAuto.CpiBufAuto.storeU32_stackOnly ?_ $hm
    | refine WireAuto.CpiBufAuto.storeU64_stackOnly ?_ $hm
    | refine WireAuto.CpiBufAuto.writeMeta_stackOnly ?_ $hm
    | refine WireAuto.CpiBufAuto.writeAccountInfo_stackOnly ?_ $hm
    | refine WireAuto.CpiBufAuto.writeInstruction_stackOnly ?_ $hm
    ($t)) (by
    cases $hm:ident
    rfl) (by
    cases $hm:ident
    rfl))

/-- Peels the leading staging write off the bind chain `r` and advances the invariant `c`. -/
scoped macro "stack_step " c:ident r:ident " by " t:tacticSeq : tactic => `(tactic|
  (obtain ⟨_, _, hm, $r:ident⟩ := (bind_ok_iff ..).mp $r
   stack_op $c hm by $t))

theorem writeSeeds_inv {p vk : Ptr} {bump : UInt8} {r stk : Ptr} {s0 s t : SvmState}
    (hCur : StackDeferredInv s0 stk s) (run : writePvPdaSeeds p vk bump s = .ok r t)
    (hi : p.toNat + (72 : UInt64).toNat ≤ STACK_MEM_HI.toNat) : StackDeferredInv s0 stk t := by
  unfold writePvPdaSeeds at run
  repeat stack_step hCur run by stack_hi hi
  cases run
  exact hCur

theorem sysInvoke_inv {ix infos len seeds slen : UInt64} {stk : Ptr} {s0 s t : SvmState}
    (hCur : StackDeferredInv s0 stk s)
    (run : (sysInvokeSignedC ix infos len seeds slen >>= fun rc => SolanaM.require (rc == 0) rc) s =
      .ok () t) : StackDeferredInv s0 stk t := by
  obtain ⟨rc, u, run, hReq⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hRc, rfl⟩ := (require_ok_iff ..).mp hReq
  cases beq_iff_eq.mp hRc
  obtain ⟨_, _, _, prop, hCall, hSp, hCpi, _, _, hWb, _, _⟩ :=
    sysInvokeSignedC_ok0_elim ix infos len seeds slen s _ run
  rw [hCur.2.2.2] at hCall
  cases (Prod.mk.inj hCall).2
  exact hCur.step (fun a _ => (hWb a).trans (ite_self _)) hSp hCpi

theorem appendTrail_inv {cur mp ip idx n : UInt64} {k : Nat} {stk : Ptr} {s0 s t : SvmState}
    (hCur : StackDeferredInv s0 stk s) (run : appendTrailReadonlyLoop cur mp ip idx n s = .ok () t)
    (hN : n.toNat ≤ k) (hMp : mp.toNat + k * 16 ≤ STACK_MEM_HI.toNat)
    (hIp : ip.toNat + k * 56 ≤ STACK_MEM_HI.toNat) : StackDeferredInv s0 stk t := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [appendTrailReadonlyLoop.eq_def] at run
  by_cases h16 : idx < 16
  · simp only [h16, ↓reduceDIte] at run
    by_cases hLt : idx < n
    · simp only [hLt, ↓reduceIte] at run
      have hIdxLt : idx.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      have hMul16 : (idx * 16).toNat = idx.toNat * 16 := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by change idx.toNat * 16 < 2 ^ 64
                                                   omega)]
        rfl
      have hMul56 : (idx * 56).toNat = idx.toNat * 56 := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by change idx.toNat * 56 < 2 ^ 64
                                                   omega)]
        rfl
      obtain ⟨_, _, h0, run⟩ := (bind_ok_iff (PercolatorVault.requireNonDup cur) ..).mp run
      cases SvmPeel.PureOp.pureM _ _ _ h0
      stack_step hCur run by
        rw [u64_add_toNat_noWrap (by omega), hMul16]
        omega
      stack_step hCur run by
        rw [u64_add_toNat_noWrap (by omega), hMul56]
        omega
      by_cases hNxt : idx + 1 < n
      · simp only [hNxt, ↓reduceIte] at run
        obtain ⟨_, _, h3, run⟩ := (bind_ok_iff (AccountView.nextCursor cur) ..).mp run
        cases SvmPeel.PureOp.pureM _ _ _ h3
        exact appendTrail_inv hCur run hN hMp hIp
      · simp only [hNxt, ↓reduceIte] at run
        cases run
        exact hCur
    · simp only [hLt, ↓reduceIte] at run
      cases run
      exact hCur
  · simp only [h16, ↓reduceDIte] at run
    cases run
    exact hCur
termination_by 16 - idx.toNat
decreasing_by
  have hL : idx.toNat < 16 := UInt64.lt_iff_toNat_lt.mp h16
  rw [u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64
                               omega)]
  change 16 - (idx.toNat + 1) < 16 - idx.toNat
  omega

theorem stack_alloc_inv {n buf stk : UInt64} {s0 s sB : SvmState}
    (hCur : StackDeferredInv s0 stk s) (hAlign : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = n)
    (hRoom : n.toNat ≤ s.stackSp.toNat) (hAl : stackAlloc n s = .ok buf sB) :
    buf = s.stackSp - n ∧ (∀ k, k + n.toNat ≤ s.stackSp.toNat → k ≤ buf.toNat) ∧
    buf.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧ StackDeferredInv s0 buf sB := by
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff n buf s sB).mp hAl
  rw [hAlign]
  have hSub := u64_sub_toNat_noWrap hRoom
  have hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hCur.2.1 ▸ hCur.2.2.1
  refine ⟨rfl, fun k hk => by omega, by omega, hCur.1, rfl, ?_, hCur.2.2.2⟩
  change (s.stackSp - n).toNat ≤ _
  omega

#print axioms writeSeeds_inv
#print axioms sysInvoke_inv
#print axioms appendTrail_inv

end Percolator.Verify.AbstractVaultLpDeferredCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpDeferredCpi."
