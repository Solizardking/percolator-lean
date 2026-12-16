import Percolator.Verify.AbstractMarketSumsT3Rules
namespace Percolator.Verify.AbstractMarketSumsT3Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open AbstractMarketSumsTransport AbstractMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
open AbstractMarketSumsT3Rules
variable {d m p q : Ptr} {s s' t : SvmState}
variable {Q : Quad} {b : Bool}
attribute [local svm_symexec_rule] step_clock
export TypedCoreLiveOpsDischarge.FinancialTrade (legCap_rule)
open Lean Elab Tactic Meta in
elab "mkt_credit_close " pf:ident : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  evalTactic (← `(tactic| try simp only [Md] at *))
  let decls := (← getLCtx).decls.toList.filterMap id
  let frames := decls.filter fun decl => decl.type.isAppOfArity ``SymExec.SymFrame 3
  for decl in frames do
    let h := mkIdent decl.userName
    evalTactic (← `(tactic| have bound := ($h).spLe))
  for decl in frames do
    if ← isDefEq decl.type.getAppArgs[0]! empty then
      let h := mkIdent decl.userName
      evalTactic (← `(tactic| have step := md_stack $pf (by omega) $h))
  evalTactic (← `(tactic| simp only [Md, MktDelta, dexMarketCredit, mc] at *))
  evalTactic (← `(tactic| omega))
theorem open_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, oracle_rule, alloc_rule, settle_rule, spread_rule, postAdl_rule,
    deriveAdl_frame, closeCap_frame, marginReq_rule, setCap_rule, fee_rule, premium_rule, mktWrite_rule,
    credit_rule, requireIm_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_credit_close pfL⟩
theorem close_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, findLeg_rule, settle_rule, sideCap_rule, bilat_rule, spread_rule,
    requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_credit_close pfL⟩
set_option hygiene false in
local macro "m23_body " pf:ident : tactic => `(tactic| (
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_ite h
  svm_symexec +split h using [findLeg_rule, alloc_rule, settle_rule, sideCap_rule, closeCap_frame, debit_rule,
    spread_rule, marginReq_rule, setCap_rule, fee_rule, premium_rule, credit_rule, requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_credit_close $pf⟩))
theorem m2_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
theorem m3_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 3) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
theorem core_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact open_md qf room m0 h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact close_md qf room m1 h
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact m2_md qf room m2 h
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact m3_md qf room m3 h
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h
theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  cases b
  · exact core_md (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_md qf ⟨lo, hHi⟩ h
theorem ms_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : StackStep s t k) :
    StackStep s t k ∧ Md s t Q.d Q.m := ⟨st, stack_mktDelta qf.pfL (mem.to_memStackOr hHi), st.2⟩
theorem MS.trans {k n : Nat} {u : SvmState} (a : StackStep s t k ∧ Md s t Q.d Q.m)
    (b : StackStep t u n ∧ Md t u Q.d Q.m) : StackStep s u (k + n) ∧ Md s u Q.d Q.m :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, Nat.le_trans b.2.2 a.2.2⟩
theorem MS.mono {k n : Nat} (a : StackStep s t k ∧ Md s t Q.d Q.m) (h : k ≤ n) :
    StackStep s t n ∧ Md s t Q.d Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩
theorem sub_md {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : StackStep s s₂ 0 ∧ Md s s₂ Q.d Q.m := ⟨hstack, stack_mktDelta qf.pfL (mem.to_memStackOr h0), hstack.2⟩
  have st := hstack
  unfold StackStep at st
  have c := core_rule (b := b) qf (by omega) (by omega) hc
  exact ⟨s', run, MS.mono (MS.trans a c) (by omega)⟩
def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()
def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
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
theorem jp_md {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') : StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_md (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, MktDelta.of_reads rfl rfl, Nat.le_refl _⟩
theorem tail_md {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := ms_of_mem qf (by omega) hframe.mem hstack
    have a4 := q3b.1
    unfold StackStep at a4
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := false) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := true) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    · exact MS.mono (MS.trans q3b (jp_md qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact MS.mono (jp_md qf hSub h0 hs (by omega) h) (by omega)
theorem netted_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' Q.d Q.m := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
  obtain ⟨s3, q3, h⟩ : ∃ s3, (StackStep s s3 1112 ∧ Md s s3 Q.d Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have a2 := hstack
      have r1 := room.1
      unfold StackStep at a2
      have q := core_rule (b := false) qf (by omega) (by omega) hPos
      exact ⟨s3, MS.mono (MS.trans q2f q) (by omega), h⟩
    · exact ⟨s₆, MS.mono q2 (by omega), h⟩
  have r1 := room.1
  have a3 := q3.1
  unfold StackStep at a3
  have q4 := tail_md (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h
  exact MS.mono (MS.trans q3 q4) (by omega)
end Percolator.Verify.AbstractMarketSumsT3Core
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsT3Core."
