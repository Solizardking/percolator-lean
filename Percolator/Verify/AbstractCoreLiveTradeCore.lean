import Percolator.Verify.AbstractCoreLiveClaim

namespace Percolator.Verify.AbstractCoreLiveTradeCore

open AbstractCoreLiveInsBuf AbstractCoreLiveClaim LeanSVM LeanSVM.Verify AbstractCoreInsBufLink
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels AbstractTradeWire3 AbstractExactCoreSpecTradeState
open AbstractExactCoreSpecTradeModel AbstractExactCoreSpecTradePrims AbstractExactCoreSpecTradeFee
open AbstractExactCoreSpecTradeLeg AbstractExactCoreSpecTradeOpen AbstractExactCoreSpecTradeClose
open AbstractExactCoreSpecTradeHandoff AbstractExactCoreSpecTradeOpenCore AbstractExactCoreSpecTradeCloseCore
open AbstractExactCoreSpecTradeHandoffCore TypedAdlReduceMath
open AbstractReduceOnlyCoreHelpers (debitedMkt)
open AbstractCoreSpecDefs (step_clock)
open AbstractCoreLiveRules
attribute [local svm_symexec_rule] step_clock
variable {d m p : Ptr} {s s' t : SvmState} {pL pS : Ptr}

structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
variable {Q : Quad} {b : Bool}
/-- `FinancialEffect` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := FinancialEffect s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
private theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩
theorem open_fields (T : TradeState) (qty px cur : UInt64) :
    MarketInsBufEq T.mkt (openModel T qty px cur).mkt := by
  grind [MarketInsBufEq, openModel, creditS, creditL, creditedMkt, openMkt, openPaid, feeBoth, feeCredited,
    AbstractOp23LpGrowModel.hoUpdateEwmaM, spreadModel_frame]
theorem close_fields (T : TradeState) (qty px cur redL redS : UInt64) :
    MarketInsBufEq T.mkt (freeS (freeL (closeModel T qty px cur redL redS))).mkt := by
  grind [MarketInsBufEq, freeS, freeL, closeModel, bilatModel, debitL, debitS, debitedMkt, baseRedMktAdl,
    TradeState.swap, spreadModel_frame]
theorem handoff_fields (T : TradeState) (mode : UInt8) (qty px cur oi x : UInt64) :
    MarketInsBufEq T.mkt (freeL (handoffModel T mode qty px cur oi x)).mkt := by
  grind [MarketInsBufEq, freeL, handoffModel, creditS, creditedMkt, handoffFeed, feeBuyer, handoffPaid, feeCredited,
    AbstractOp23LpGrowModel.hoUpdateEwmaM, spreadModel_frame, debitL, debitedMkt, TradeState.swap]
private theorem settle2_md (qf : QuadFrame d m pL pS) {iL iS cur : UInt64} {u v w : SvmState} (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) (room : MathSpecs.StackRoom u 112)
    (a : ∃ x, settleAndRefreshLeg d m pL iL cur false u = .ok x v)
    (b : ∃ x, settleAndRefreshLeg d m pS iS cur false v = .ok x w) : FinancialEffect u w d m := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  have ra : MathSpecs.StackRoom u 56 := room.mono (by decide)
  have rb := MathSpecs.StackStep.room_after (need := 56) room (settleAndRefreshLeg_frame qf.pfL hiL ra a).stack
  exact .trans (settle_effect qf.pfL hiL cur false rfl rfl rfl rfl ra a)
    (settle_effect qf.pfS hiS cur false rfl rfl rfl rfl rb b)
/-- Every `tradeCore` mode, from its exact refinement: settles carry the effect, the tail keeps the fields. -/
theorem core_md {args : Ptr} (qf : QuadFrame d m pL pS) (room : MathSpecs.StackRoom s 1056)
    (h : tradeCore d m pL pS args s = .ok () s') : MathSpecs.StackStep s s' 1056 ∧ Md s s' d m := by
  have r1 {s1 : SvmState} (c : MathSpecs.StackStep s s1 40) : MathSpecs.StackRoom s1 112 :=
    (MathSpecs.StackStep.room_after (need := 1016) room c).mono (by decide)
  have c0 {s1 : SvmState} (c : SymExec.SymFrame (fun _ => False) s s1) : FinancialEffect s s1 d m :=
    financial_stack qf.pfL (c.to_memStackOr room.2)
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · obtain ⟨s1, s2, s3, s4, s5, iL, iS, p, hiL, hiS, rd, -, -, -, st⟩ := tradeCore_open_exact qf room m0 h
    have a2 := AbstractKernelInvPfl.allocation_effect qf.pfL p.allocL
    have a3 := AbstractKernelInvPfl.allocation_effect qf.pfS p.allocS
    have r3 := ((r1 p.clockStack).of_sp_eq a2.stack).of_sp_eq a3.stack
    exact ⟨st, (c0 p.clock).trans (.trans (.of_mkt_eq a2.market) (.trans (.of_mkt_eq a3.market)
      ((settle2_md qf hiL hiS r3 p.settleL p.settleS).trans (.of_fields (rd.mkt ▸ open_fields ..))))), st.2⟩
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · obtain ⟨s1, s4, s5, iL, iS, redL, redS, sa, sb, p, hiL, hiS, -, -, -, -, -, rd, -, -, st⟩ :=
      tradeCore_close_exact qf room m1 h
    exact ⟨st, (c0 p.clock).trans ((settle2_md qf hiL hiS (r1 p.clockStack) p.settleL p.settleS).trans
      (.of_fields (rd.mkt ▸ close_fields ..))), st.2⟩
  by_cases m23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · obtain ⟨s1, s3, s4, s5, iL, iS, oiSide, rM, x, sx, p, hiL, hiS, -, -, -, rd, -, -, st⟩ :=
      tradeCore_handoff_exact qf room m23 h
    have a3 := AbstractKernelInvPfl.allocation_effect qf.pfS p.alloc
    exact ⟨st, (c0 p.clock).trans (.trans (.of_mkt_eq a3.market)
      ((settle2_md qf hiL hiS ((r1 p.clockStack).of_sp_eq a3.stack) p.settleL p.settleS).trans
        (.of_fields (rd.mkt ▸ handoff_fields ..)))), st.2⟩
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h
theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  cases b
  · exact core_md qf.swap ⟨lo, hHi⟩ h
  · exact core_md qf ⟨lo, hHi⟩ h
theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : MathSpecs.StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem ms_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : MathSpecs.StackStep s t k) :
    MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m := ⟨st, financial_stack qf.pfL (mem.to_memStackOr hHi), st.2⟩
theorem MS.trans {k n : Nat} {u : SvmState} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m)
    (b : MathSpecs.StackStep t u n ∧ Md t u Q.d Q.m) : MathSpecs.StackStep s u (k + n) ∧ Md s u Q.d Q.m :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, Nat.le_trans b.2.2 a.2.2⟩
theorem MS.mono {k n : Nat} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m) (h : k ≤ n) :
    MathSpecs.StackStep s t n ∧ Md s t Q.d Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩
private theorem sub_md {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have st := hstack
  unfold MathSpecs.StackStep at st
  have c := core_rule qf (by omega) (by omega) hc
  exact ⟨s', run, MS.mono (MS.trans ⟨hstack, financial_stack qf.pfL (mem.to_memStackOr h0), hstack.2⟩ c) (by omega)⟩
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
private theorem jp_md {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  unfold tailJp at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, ⟨⟩, q⟩ := sub_md (k := pure) (b := true) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨MathSpecs.StackStep.refl _ _, FinancialEffect.of_reads rfl rfl, Nat.le_refl _⟩
theorem tail_md {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    MathSpecs.StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
  unfold nettedTail at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : MathSpecs.StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := ms_of_mem qf (by omega) hframe.mem hstack
    have ⟨a4l, a4r⟩ := q3b.1
    have finish {b : Bool} {md : UInt8} {q r2 : UInt64}
        (hSubRun : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
          tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= fun _ =>
          tailJp Q.d Q.m (Q.p true) (Q.p false) sub r2) s₂ = .ok () s') :
        MathSpecs.StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
      obtain ⟨s4, hJp, q4⟩ := sub_md qf hSub h0 (by omega) (by omega) hSubRun
      have ⟨a5l, a5r⟩ := q4.1
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) hJp))) (by omega)
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h
    · exact MS.mono (MS.trans q3b (jp_md qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact MS.mono (jp_md qf hSub h0 hs (by omega) h) (by omega)

end Percolator.Verify.AbstractCoreLiveTradeCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveTradeCore."
