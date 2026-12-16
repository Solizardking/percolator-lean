import Percolator.Verify.AbstractTradeWire3Quad
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
open Lean Elab Tactic Meta in
elab "flow_close" : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  let mut emptyFrames : Array Ident := #[]
  for decl in (← getLCtx).decls.toList.filterMap id do
    let ty ← whnf decl.type
    let h := mkIdent decl.userName
    if ty.isAppOfArity ``QR 3 then evalTactic (← `(tactic| have bound := ($h).descends))
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      evalTactic (← `(tactic| have bound := ($h).spLe))
      if ← isDefEq ty.getAppArgs[0]! empty then emptyFrames := emptyFrames.push h
  for h in emptyFrames do
    evalTactic (← `(tactic| (
      have credit := flow_stack (by with_reducible assumption) (by omega) $h
      obtain ⟨hd, hm, hl, hr, _⟩ := MemBelowBoundOr.quad_unchanged
        (by with_reducible assumption) (by omega) ($h).mem)))
  let context := (← getLCtx).decls.toList.filterMap id
  let isReadEq (ty : Expr) := match ty.eq? with
    | some (t, _, _) => t.isConstOf ``PortfolioHeader || t.isConstOf ``Dex | none => false
  let reads := context.filterMap fun d => if isReadEq d.type then some ⟨mkIdent d.userName⟩ else none
  let flows := context.filter fun d => d.type.isAppOf ``TradeCreditFlow
  let amounts := context.filter fun d =>
    d.type.isConstOf ``UInt64 && flows.any fun f => f.type.getAppArgs[5]!.containsFVar d.fvarId
  for d in context do
    if ← isProp d.type then
      let ty := d.type
      let isExec := match ty.eq? with
        | some (t, _, _) => t.isAppOf ``SvmStep || t.isConstOf ``SvmState | none => false
      let keep := !isExec && (isReadEq ty || ty.isAppOf ``TradeCreditFlow ||
        (ty.find? fun e => e.isConstOf ``PortfolioHeader.capital || e.isConstOf ``PortfolioHeader.capitalOff).isSome ||
        amounts.any fun a => ty.containsFVar a.fvarId)
      unless keep do evalTactic (← `(tactic| try clear $(mkIdent d.userName)))
  evalTactic (← `(tactic| (
    unfold TradeCreditFlow at *
    try simp only [capital_load, Bool.not_true, Bool.not_false, $[$(reads.toArray):term],*] at *
    all_goals first | omega | u64_arith)))
/-- Close `QR Q s t` / `AK Q s t` by chaining the step facts and stack-only frames back from `t` to `s`. -/
macro "quad_chain" : tactic => `(tactic| repeat first
  | exact QR.refl _ _
  | exact AK.refl _ _
  | refine QR.trans ?_ (by with_reducible assumption)
  | refine AK.trans ?_ (by with_reducible assumption)
  | refine QR.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_
      (by with_reducible assumption)
  | refine AK.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ ?_
      (by with_reducible assumption))
section QuadRules2
variable {Q : TQuad} {s s' t x : SvmState} {b : Bool} {c : UInt64}
/-- Lift a step writing only `Dex` and `Market`. -/
theorem QR.liftDM {k : Nat} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)) (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m)) (hBD :
    (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧ (Market.read s' Q.m).cumBadDebtPaid = (Market.read s
    Q.m).cumBadDebtPaid) (writes : AccountFrameAuto.StepFrame (DexMktWall Q.d Q.m) k s s') : SymExec.SymFrame Q.W s s' ∧
    StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  have tri (c : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p c)) :=
    MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) writes.mem
  have ⟨_, hL, hP, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi (tri false)
  have ⟨f, st, q, ak, _⟩ := QR.lift qf true hHi hD hM hP hBD (tri true) writes.stack writes.slotEq
  ⟨f, st, q, ak (.of_eq hL)⟩
theorem QR.capital (qf : Q.QF)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : AccountFrameAuto.StepFrame (SymExec.WSpan (Q.p b + PortfolioHeader.capitalOff) 8) 0 s s')
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  have pf := qf.pfb b
  have legRead (j : UInt64) (hj : j.toNat < 8) :=
    legLens.readElem_eq_of_hdr_structWrites pf.vp hj (by decide) writes
  simp only [legLayout_ptr] at legRead
  have fits := frame.to_region pf.vp (by decide)
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi ⟨by rw [read], by rw [read], fun hex => by
      simpa only [PflExact, read, activeLockedSum_eq_of_unchanged legRead] using hex⟩
    (MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim) fits.mem)
    frame.stack frame.slotEq
  exact ⟨f, st, q, ak (.of_eq legRead)⟩
private theorem capital_other (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) : PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s
    (Q.p !b) := by
  have tri := mem.weaken (Nat.le_refl _) (W2 := TriWall Q.d Q.m (Q.p b))
    fun _ => Or.inr ∘ Or.inr
  cases b
  · exact (pfl_unchanged_of_memBelowSpOr qf.swap high tri).1
  · exact (pfl_unchanged_of_memBelowSpOr qf high tri).1
private theorem capital_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hdr : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) : TradeCreditFlow Q.d (Q.p true) (Q.p false) s s'
    ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) := by
  have pf := qf.pfb b
  have dex := Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 high
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have other := capital_other qf high mem
  unfold TradeCreditFlow
  cases b
  all_goals
    simp only [Bool.not_false, Bool.not_true] at other
    rw [dex, hdr, other]
    dsimp only
    omega
private theorem capUpdate_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : AccountFrameAuto.StepFrame (SymExec.WSpan (Q.p b + PortfolioHeader.capitalOff) 8) 0 s s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) ∧ PortfolioHeader.read s' (Q.p !b) =
    PortfolioHeader.read s (Q.p !b) :=
  have mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size) :=
    MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim)
      (frame.to_region (qf.pfb b).vp (by decide)).mem
  ⟨QR.capital qf read writes frame high, capital_flow qf high read mem, capital_other qf high mem⟩
theorem setCap_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) ∧ PortfolioHeader.read s' (Q.p !b) =
    PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨read, writes⟩ := PortfolioHeader.read_after_set_capital _ _ _ _
    ((qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)) run
  exact capUpdate_flow qf high read writes (.of_storeU64 run)
theorem debitCapital_flow {old fee : UInt64} (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (same : old = (PortfolioHeader.read s (Q.p b)).capital) (enough : fee.toNat ≤ old.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) (old - fee) s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' (-(fee.toNat : Int)) ∧ PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨base, credit, other⟩ := setCap_flow qf high run
  unfold TradeCreditFlow at credit ⊢
  rw [toNat_sub_eq enough, ← same] at credit
  exact ⟨base, by omega, other⟩
theorem addCap_flow {r : UInt64} (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' c.toNat ∧ PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨read, _, _, bound, writes⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _
    ((qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)) run
  obtain ⟨base, credit, other⟩ := capUpdate_flow qf high read writes (.of_addU64AtErr run)
  rw [toNat_add_eq bound] at credit
  refine ⟨base, ?_, other⟩
  unfold TradeCreditFlow at credit ⊢
  omega
def InPremiumBand (cap p : UInt64) : Prop :=
  PREM_ZERO.toNat - cap.toNat ≤ p.toNat ∧ p.toNat ≤ PREM_ZERO.toNat + cap.toNat
private theorem blend_in_band {cap cur sample w : UInt64} (hc : InPremiumBand cap cur) (hs : InPremiumBand cap sample)
    (hw : w.toNat ≤ POS_SCALE.toNat) : InPremiumBand cap (blendPremium cur sample w) := by
  have step (d : UInt64) : (d * w / POS_SCALE).toNat ≤ d.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul]
    apply Nat.div_le_of_le_mul
    exact Nat.le_trans (Nat.mod_le ..) (by
      simpa only [Nat.mul_comm POS_SCALE.toNat] using Nat.mul_le_mul_left d.toNat hw)
  unfold InPremiumBand at *
  unfold blendPremium
  split
  · have h := UInt64.le_iff_toNat_le.mp ‹cur ≤ sample›
    have bound := step (sample - cur)
    rw [toNat_sub_eq h] at bound
    have := sample.toNat_lt
    rw [toNat_add_eq (by omega)]
    omega
  · have h : sample.toNat ≤ cur.toNat := by
      simp only [UInt64.le_iff_toNat_le] at *
      omega
    have bound := step (cur - sample)
    rw [toNat_sub_eq h] at bound
    rw [toNat_sub_eq (by omega)]
    omega
private theorem sample_in_band (up : Prop) [Decidable up] (raw cap : UInt64) (hc : cap.toNat ≤ 150000) :
    let mag := if raw < cap then raw else cap
    InPremiumBand cap (if up then PREM_ZERO + mag else PREM_ZERO - mag) := by
  have hz : PREM_ZERO.toNat = 2 ^ 62 := rfl
  unfold InPremiumBand
  dsimp only
  split
  all_goals split
  all_goals u64_arith
private theorem fill_in_band (up : Bool) (move raw stored w : UInt64)
    (hm : move.toNat ≤ 1500) (hp : stored = 0 ∨ InPremiumBand (move * 100) stored) :
    InPremiumBand (move * 100) (fillPremium up stored (move * 100) raw w) := by
  refine blend_in_band ?_ (sample_in_band _ _ _ (by svm_u64_arith)) ?_
  · split
    · unfold InPremiumBand
      omega
    · exact hp.resolve_left (by simpa only [beq_iff_eq] using ‹¬ (stored == 0) = true›)
  · have : MAX_PREM_WEIGHT_E6.toNat = 250000 := rfl
    have : POS_SCALE.toNat = 1000000 := rfl
    split
    all_goals u64_arith
private theorem premium_write_cases {m qty px mark oi : UInt64} {s t : SvmState}
    (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let cap := pre.maxMoveBps * 100
    t = s ∨ ∃ v, Market.set_premiumEwma m v s = .ok () t ∧ (pre.maxMoveBps.toNat ≤ 1500 →
      (pre.premiumEwma = 0 ∨ InPremiumBand cap pre.premiumEwma) → InPremiumBand cap v) := by
  unfold updatePremiumEwma at run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.fundingCfgOff) run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.maxMoveBpsOff) run
  replace run := SymExec.step_loadU64 (p := m) (o := Market.premiumEwmaOff) run
  exact Or.inr ⟨_, run, fill_in_band _ _ _ _ _⟩
/-- Every accounting field is framed. The only possible write preserves the market's birth band. -/
theorem updatePremiumEwma_frame_and_bound {m qty px mark oi : UInt64} {s t : SvmState}
    (hv : SpanValid m Market.size) (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let post := Market.read t m
    let cap := pre.maxMoveBps * 100
    post = { pre with premiumEwma := post.premiumEwma } ∧
      StructMemWrites m [⟨Market.premiumEwmaOff, 8⟩] s t ∧
      (pre.maxMoveBps.toNat ≤ 1500 → InPremiumBand cap pre.premiumEwma → InPremiumBand cap post.premiumEwma) := by
  rcases premium_write_cases run with rfl | ⟨v, store, bounds⟩
  · exact ⟨rfl, StructMemWrites.refl _ _ _, fun _ => id⟩
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ hv store
  dsimp only
  rw [read]
  exact ⟨rfl, writes, fun hm hp => bounds hm (Or.inr hp)⟩
theorem market_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan Q.m Market.size)) : TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have dex := Dex.read_eq_of_mem_agree qf.pfL.vd
    (mem.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 high
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.dm) hx hm)
  have tri (b : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b)) :=
    mem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inl
  have left := (pfl_unchanged_of_memBelowSpOr qf.swap high (tri false)).1
  have right := (pfl_unchanged_of_memBelowSpOr qf high (tri true)).1
  unfold TradeCreditFlow
  rw [dex, left, right]
  omega
theorem premium_flow {qty px mark oi : UInt64} (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : updatePremiumEwma Q.m qty px mark oi s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' 0 := by
  rcases premium_write_cases run with rfl | ⟨v, store, _⟩
  · refine ⟨QR.liftDM qf high (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl⟩ (.of_eq rfl _ _), ?_⟩
    unfold TradeCreditFlow
    omega
  have vm := qf.pfL.vm
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ vm store
  have dex := Dex.read_eq_of_structMemWrites qf.pfL.vd vm (fit1 (by decide)) qf.pfL.dm writes
  have frame := (AccountFrameAuto.StepFrame.of_storeU64 store).to_region vm (by decide)
  exact ⟨QR.liftDM qf high (dex ▸ DexPres.refl _) (read ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩)
      (read ▸ ⟨rfl, rfl⟩) (frame.weaken fun _ h => Or.inr (h.elim id False.elim)),
    market_flow qf high (MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim) frame.mem)⟩
end QuadRules2
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
