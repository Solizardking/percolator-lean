import Percolator.Verify.AbstractExactCoreSpecTradeUse
import Percolator.Verify.AbstractExactCoreSpecLiqClose
import Percolator.Verify.AbstractExactCoreSpecLiqInv
import LeanSVM.Verify.Hygiene

/-!
# `OiLeRawMkt` across the Core kernels, from the exact specs

`closeSingleLegSide` and every `tradeCore` mode preserve `oi <= rawBasis` by the exact record-level
specs (`AbstractExactCoreSpecLiq*`, `AbstractExactCoreSpecTrade*`) and their pure algebra. Only the
`tradeNettedCore` composition of `tradeCore` calls is stepped here.
-/

namespace Percolator.Verify.AbstractOiLeRawKernels

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 AbstractMarketSumsTransport
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules AbstractOiLeRawBase AbstractExactCoreSpecTradeUse
open AbstractExactCoreSpecTradeOpenCore AbstractExactCoreSpecTradeCloseCore
open AbstractExactCoreSpecTradeHandoffCore AbstractExactCoreSpecLiqClose AbstractExactCoreSpecLiqInv

variable {d m p q : Ptr} {s s' t : SvmState} {Q : PBQuad} {b : Bool}

/-- Kernel preservation of `OiLeRawMkt` across `closeSingleLegSide` (both active and wind-down). -/
theorem closeSingleLegSide_preserves_oiLeRaw (pf : PFrame d m p) (long : Bool) (raw : UInt64) (wd : Bool)
    (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t)
    (pre : OiLeRawMkt (Market.read s m)) : OiLeRawMkt (Market.read t m) := by
  obtain ⟨c, hsub, hcap, hred, -⟩ :=
    closeSingleLegSide_exact (pf.leg (i := 0) (by decide)) long wd raw Ctx.init room h
  rw [c.rm]
  exact closeM_oiLeRawMkt long wd _ raw pre ⟨hsub, hcap, hred⟩

/-- Preservation of `OiLeRawMkt` together with stack monotonicity across a kernel step. -/
def OiStep (s t : SvmState) (m : Ptr) : Prop :=
  (OiLeRawMkt (Market.read s m) → OiLeRawMkt (Market.read t m)) ∧ t.stackSp.toNat ≤ s.stackSp.toNat

theorem OiStep.refl (s : SvmState) (m : Ptr) : OiStep s s m := ⟨id, Nat.le_refl _⟩

theorem OiStep.trans {u : SvmState} (a : OiStep s t m) (b : OiStep t u m) : OiStep s u m :=
  ⟨fun h => b.1 (a.1 h), Nat.le_trans b.2 a.2⟩

theorem OiStep.of_eq (eq : OiRawEq (Market.read s m) (Market.read t m))
    (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) : OiStep s t m :=
  ⟨fun h => eq.toOiLeRaw h, hSp⟩

private theorem core_oi {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ OiStep s s' Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, st⟩ := tradeCore_open_exact qf room m0 h
    exact ⟨st, fun _ => tradeCore_open_oiLeRaw qf room m0 h, st.2⟩
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_close_exact qf room m1 h
    exact ⟨st, fun _ => tradeCore_close_oiLeRaw qf room m1 h, st.2⟩
  by_cases m23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, st⟩ := tradeCore_handoff_exact qf room m23 h
    exact ⟨st, tradeCore_handoff_oiLeRaw qf room m23 h, st.2⟩
  have hHi := room.2
  have m2 := fun e => m23 (.inl e)
  have m3 := fun e => m23 (.inr e)
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h

private theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : StackStep s s' 1056 ∧ OiStep s s' Q.m := by
  cases b
  · exact core_oi (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_oi qf ⟨lo, hHi⟩ h

private theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

private theorem os_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : StackStep s t k) :
    StackStep s t k ∧ OiStep s t Q.m :=
  ⟨st, OiStep.of_eq ((QOiRaw.of_stackOnly qf.pfL.vm (mem.to_memStackOr hHi)).toEq qf.pfL.vm) st.2⟩

private theorem OS.trans {k n : Nat} {u : SvmState} (a : StackStep s t k ∧ OiStep s t Q.m)
    (b : StackStep t u n ∧ OiStep t u Q.m) : StackStep s u (k + n) ∧ OiStep s u Q.m :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

private theorem OS.mono {k n : Nat} (a : StackStep s t k ∧ OiStep s t Q.m) (h : k ≤ n) :
    StackStep s t n ∧ OiStep s t Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩

private theorem sub_oi {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ StackStep s s' 1056 ∧ OiStep s s' Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : StackStep s s₂ 0 ∧ OiStep s s₂ Q.m :=
    ⟨hstack, OiStep.of_eq ((QOiRaw.of_stackOnly qf.pfL.vm (mem.to_memStackOr h0)).toEq qf.pfL.vm) hstack.2⟩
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

private theorem jp_oi {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') : StackStep s s' 1056 ∧ OiStep s s' Q.m := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_oi (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, OiStep.refl _ _⟩

private theorem tail_oi {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    StackStep s s' 2128 ∧ OiStep s s' Q.m := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := os_of_mem qf (by omega) hframe.mem hstack
    have a4 := q3b.1
    unfold StackStep at a4
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_oi (b := false) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact OS.mono (OS.trans q3b (OS.trans q4 (jp_oi qf hSub h0 (by omega) (by omega) h))) (by omega)
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_oi (b := true) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact OS.mono (OS.trans q3b (OS.trans q4 (jp_oi qf hSub h0 (by omega) (by omega) h))) (by omega)
    · exact OS.mono (OS.trans q3b (jp_oi qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact OS.mono (jp_oi qf hSub h0 hs (by omega) h) (by omega)

theorem core_oi_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ OiStep s s' m :=
  have c := core_oi (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩

private theorem netted_oi {args : Ptr} (qf : Q.QF) (room : StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 3368 ∧ OiStep s s' Q.m := by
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
  obtain ⟨s3, q3, h⟩ : ∃ s3, (StackStep s s3 1112 ∧ OiStep s s3 Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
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
  have q4 := tail_oi (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h
  exact OS.mono (OS.trans q3 q4) (by omega)

theorem netted_oi_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ OiStep s s' m :=
  netted_oi (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h

theorem oi_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool)
    (qf : QuadFrame d m pL pS) (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : OiStep s s' m := by
  have qf' : QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_oi_top qf' lo hHi run).2
  · exact (core_oi_top qf' lo hHi run).2

end Percolator.Verify.AbstractOiLeRawKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOiLeRawKernels."
