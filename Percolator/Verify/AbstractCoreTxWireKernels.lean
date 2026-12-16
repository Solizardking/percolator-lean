import Percolator.Verify.AbstractCoreTxWireLaw
import Percolator.Verify.AbstractExactCoreSpecTradeUse
import LeanSVM.Verify.Hygiene

/-!
# `P` across `tradeCore` / `tradeNettedCore`, for every `MktLaw P` at once

The stack discipline of every `tradeCore` mode comes from the exact specs, and the market step comes
from the law (`tradeOpen` / `tradeClose` / `tradeHandoff`). `LawStep s t m` packages the step for
all lawful predicates simultaneously, so the `tradeNettedCore` composition and the matcher dispatch
are stepped once and remain usable as `svm_symexec` rules.
-/

namespace Percolator.Verify.AbstractCoreTxWireKernels

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 AbstractMarketSumsTransport
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractCoreTxWireBase AbstractCoreTxWireLaw
open AbstractExactCoreSpecTradeOpenCore AbstractExactCoreSpecTradeCloseCore
open AbstractExactCoreSpecTradeHandoffCore

variable {d m p q : Ptr} {s s' t : SvmState} {Q : PBQuad} {b : Bool}

/-- A kernel step that preserves every lawful per-market predicate on the market at `m`. -/
def LawStep (s t : SvmState) (m : Ptr) : Prop :=
  ∀ (P : Market → Prop), MktLaw P → PStep P s t m

theorem LawStep.refl (s : SvmState) (m : Ptr) : LawStep s s m := fun _ _ => PStep.refl _ _

theorem LawStep.trans {u : SvmState} (a : LawStep s t m) (b : LawStep t u m) : LawStep s u m :=
  fun P law => (a P law).trans (b P law)

theorem LawStep.of_stackOnly (vm : SpanValid m Market.size) (f : MemStackOr s t (fun _ => False))
    (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) : LawStep s t m :=
  fun _ _ => PStep.of_stackOnly vm f hSp

private theorem core_step {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ LawStep s s' Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, st⟩ := tradeCore_open_exact qf room m0 h
    exact ⟨st, fun _ law => ⟨law.tradeOpen qf room m0 h, st.2⟩⟩
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_close_exact qf room m1 h
    exact ⟨st, fun _ law => ⟨law.tradeClose qf room m1 h, st.2⟩⟩
  by_cases m23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_handoff_exact qf room m23 h
    exact ⟨st, fun _ law => ⟨law.tradeHandoff qf room m23 h, st.2⟩⟩
  have hHi := room.2
  have m2 := fun e => m23 (.inl e)
  have m3 := fun e => m23 (.inr e)
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h

private theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : StackStep s s' 1056 ∧ LawStep s s' Q.m := by
  cases b
  · exact core_step (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_step qf ⟨lo, hHi⟩ h

private theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

private theorem os_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : StackStep s t k) :
    StackStep s t k ∧ LawStep s t Q.m :=
  ⟨st, LawStep.of_stackOnly qf.pfL.vm (mem.to_memStackOr hHi) st.2⟩

private theorem OS.trans {k n : Nat} {u : SvmState} (a : StackStep s t k ∧ LawStep s t Q.m)
    (b : StackStep t u n ∧ LawStep t u Q.m) : StackStep s u (k + n) ∧ LawStep s u Q.m :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

private theorem OS.mono {k n : Nat} (a : StackStep s t k ∧ LawStep s t Q.m) (h : k ≤ n) :
    StackStep s t n ∧ LawStep s t Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩

private theorem sub_step {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ StackStep s s' 1056 ∧ LawStep s s' Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : StackStep s s₂ 0 ∧ LawStep s s₂ Q.m :=
    ⟨hstack, LawStep.of_stackOnly qf.pfL.vm (mem.to_memStackOr h0) hstack.2⟩
  have st := hstack
  unfold StackStep at st
  have c := core_rule (b := b) qf (by omega) (by omega) hc
  exact ⟨s', run, OS.mono (OS.trans a c) (by omega)⟩

private def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()

private def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1

private theorem jp_step {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') : StackStep s s' 1056 ∧ LawStep s s' Q.m := by
  unfold tailJp at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_step (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, LawStep.refl _ _⟩

private theorem tail_step {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    StackStep s s' 2128 ∧ LawStep s s' Q.m := by
  unfold nettedTail at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := os_of_mem qf (by omega) hframe.mem hstack
    have a4 := q3b.1
    unfold StackStep at a4
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_step (b := false) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact OS.mono (OS.trans q3b (OS.trans q4 (jp_step qf hSub h0 (by omega) (by omega) h))) (by omega)
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_step (b := true) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact OS.mono (OS.trans q3b (OS.trans q4 (jp_step qf hSub h0 (by omega) (by omega) h))) (by omega)
    · exact OS.mono (OS.trans q3b (jp_step qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact OS.mono (jp_step qf hSub h0 hs (by omega) h) (by omega)

theorem core_step_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ LawStep s s' m :=
  have c := core_step (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩

private theorem netted_step {args : Ptr} (qf : Q.QF) (room : StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 3368 ∧ LawStep s s' Q.m := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := os_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
  obtain ⟨s3, q3, h⟩ : ∃ s3, (StackStep s s3 1112 ∧ LawStep s s3 Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := os_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have a2 := hstack
      have r1 := room.1
      unfold StackStep at a2
      have q := core_rule (b := false) qf (by omega) (by omega) hPos
      exact ⟨s3, OS.mono (OS.trans q2f q) (by omega), h⟩
    · exact ⟨s₆, OS.mono q2 (by omega), h⟩
  have r1 := room.1
  have a3 := q3.1
  unfold StackStep at a3
  have q4 := tail_step (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h
  exact OS.mono (OS.trans q3 q4) (by omega)

theorem netted_step_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ LawStep s s' m :=
  netted_step (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h

theorem dispatch_step {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool)
    (qf : QuadFrame d m pL pS) (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : LawStep s s' m := by
  have qf' : QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
  rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_step_top qf' lo hHi run).2
  · exact (core_step_top qf' lo hHi run).2

end Percolator.Verify.AbstractCoreTxWireKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireKernels."
