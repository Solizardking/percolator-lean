/-
  Percolator.Verify.AbstractBufferShortfall
  Cross-market sibling isolation (with kernel-checked 2-market order witness),
  unbounded ghost/wrapping counter conservation, and end-to-end 21-opcode compiled
  `AccountDb` buffer shortfall trace accounting built on `AbstractCore21TierA`.
-/
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.AbstractCore21TierA
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractBufferShortfall
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCore14Demo
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCoreMaintBridge
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractBufferShortfallKernels
/-! ## 1. Cross-Market Sibling Isolation & Concrete 2-Market Order Witness -/
/-- Two distinct markets share one portfolio (capital 10, lock 2 per leg, buffer 20 each, losses 10). -/
def orderWitnessState : SvmState :=
  { stackSp := STACK_MEM_HI
    mem := fun x =>
      if x = ACC_MEM_LO + Dex.totalCapitalOff then 14 else if x = ACC_MEM_LO + Dex.totalBufferOff then 40
      else if x = ACC_MEM_LO + 1000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 2000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.capitalOff then 10
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.totalLockedMmOff then 4
      else if x = legPtrAt (ACC_MEM_LO + 3000) 0 + Leg.lockedMmOff then 2
      else if x = legPtrAt (ACC_MEM_LO + 3000) 1 + Leg.lockedMmOff then 2 else 0 }
/-- Execute the compiled firewall twice in either order: first market pays 0, second pays 8. -/
def compiledOrderProbe (reverse : Bool) : Bool :=
  let d := ACC_MEM_LO
  let (first, second) := if reverse then (d + 2000, d + 1000) else (d + 1000, d + 2000)
  let p := d + 3000
  let (lf, ls) := if reverse then (legPtrAt p 1, legPtrAt p 0) else (legPtrAt p 0, legPtrAt p 1)
  match settleFirewallLoss d first p lf 0 10 true orderWitnessState with
  | .err _ _ => false
  | .ok r1 s1 =>
    match settleFirewallLoss d second p ls 0 10 true s1 with
    | .err _ _ => false
    | .ok r2 s2 =>
      r1 == (0, 0) && r2 == (0, 8) && s1.readU64 (ls + Leg.lockedMmOff) == 2 &&
        s2.readU64 (p + PortfolioHeader.capitalOff) == 0 &&
        s2.readU64 (first + Market.cumBadDebtPaidOff) == 0 &&
        s2.readU64 (second + Market.cumBadDebtPaidOff) == 8 &&
        s2.readU64 (first + Market.bufferOff) == 20 && s2.readU64 (second + Market.bufferOff) == 12
/-- Kernel-checked 2-market compiled execution witness for order dependence & sibling lock isolation. -/
theorem compiled_order_witness : compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  decide +kernel
/-- Sibling leg's `lockedMm` and `posPnl` are strictly isolated in compiled bankruptcy firewall execution,
    paired with the concrete 2-market order-dependence witness. -/
theorem cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness
    {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  obtain ⟨_, _, _, _, _, _, _, _, c, _⟩ :=
    settleFirewallLoss_spec (pf.leg hi) pos loss true s t ret rfl rfl rfl rfl run
  have frame := c.other_leg pf hi hj hne
  exact ⟨congrArg Leg.lockedMm frame, congrArg Leg.posPnl frame, compiled_order_witness⟩

/-! ## 2. Unbounded Ghost & Wrapping Counter Conservation -/
/-- Shortfall accounting event recording gross genuine shortfall and pre-step buffer. -/
structure ShortfallEvent where
  shortfall : Nat
  bufferPre : Nat
def ShortfallEvent.charge (e : ShortfallEvent) : Nat := min e.shortfall e.bufferPre
def ShortfallEvent.uncovered (e : ShortfallEvent) : Nat := e.shortfall - e.charge
def ghostBadDebtPaid (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.charge).sum
def sumGenuineShortfalls (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.shortfall).sum
def sumUncovered (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.uncovered).sum
/-- Unconditional equality between charges and shortfalls fails when the buffer is exhausted. -/
theorem exhausted_buffer_counterexample :
    ShortfallEvent.charge ⟨10, 3⟩ = 3 ∧ ShortfallEvent.uncovered ⟨10, 3⟩ = 7 ∧
      ShortfallEvent.charge ⟨10, 3⟩ ≠ (10 : Nat) := by decide
/-- Exact additive waterfall conservation holds unconditionally (even when buffer is exhausted). -/
theorem event_trace_conservation (events : List ShortfallEvent) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have bound : e.charge ≤ e.shortfall := Nat.min_le_left _ _
    simp only [ghostBadDebtPaid, sumUncovered, sumGenuineShortfalls, ShortfallEvent.uncovered,
      List.map_cons, List.sum_cons] at *
    omega
/-- When every event has sufficient buffer, ghost charges equal total genuine shortfalls. -/
theorem event_trace_sufficient_buffer (events : List ShortfallEvent)
    (enough : ∀ e ∈ events, e.shortfall ≤ e.bufferPre) :
    ghostBadDebtPaid events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have he : e.charge = e.shortfall := Nat.min_eq_left (enough e (by simp))
    have ht := ih (fun x hx => enough x (List.mem_cons_of_mem e hx))
    simp only [ghostBadDebtPaid, sumGenuineShortfalls, List.map_cons, List.sum_cons] at *
    rw [he, ht]

/-! ## 3. ALL 21/21 Core Opcodes Layer-2 Bad-Debt Step & Compiled Trace Conservation -/
/-- Predicate characterizing bankruptcy-capable steps (Op 12 `liquidate` or Op 13 `clearDeadLeg`). -/
def IsBankruptcyStep (w w' : AbstractWorld) : Prop :=
  (∃ kD kM kP, AbstractMaintOpStep (.clearDeadLeg kD kM kP) w w') ∨
  (∃ kD kM kV kVa fee, LiquidateStep kD kM kV kVa fee w w')
private theorem bd_eq {m m' : Market} {P : Prop} (h : m'.cumBadDebtPaid = m.cumBadDebtPaid) :
    ∃ sf : UInt64, (P → sf = 0) ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer :=
  ⟨0, fun _ => rfl, by simpa [minU_zero_left] using h⟩
private theorem bd_same {m m' : Market} {P : Prop} (h : some m' = some m) :
    ∃ sf : UInt64, (P → sf = 0) ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer :=
  bd_eq (congrArg Market.cumBadDebtPaid (Option.some.inj h))
private theorem bd_upd {w : AbstractWorld} {kM mktKey : Pubkey} {m m' m0 mNew : Market} {P : Prop}
    (hM : w.markets mktKey = some m) (hM' : mapUpdate w.markets kM mNew mktKey = some m')
    (hM0 : w.markets kM = some m0) (hBd : mNew.cumBadDebtPaid = m0.cumBadDebtPaid) :
    ∃ sf : UInt64, (P → sf = 0) ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer := by
  by_cases hk : mktKey = kM
  · subst hk
    rw [mapUpdate_self] at hM'
    cases hM'
    exact bd_eq (Option.some.inj (hM.symm.trans hM0) ▸ hBd)
  · rw [mapUpdate_ne _ _ hk] at hM'
    exact bd_same (hM'.symm.trans hM)
private theorem bd_bankrupt {w w' : AbstractWorld} {kM mktKey : Pubkey} {m m' m0 m0' : Market} {sf : UInt64}
    (hBk : IsBankruptcyStep w w') (hM : w.markets mktKey = some m)
    (hM' : mapUpdate w.markets kM m0' mktKey = some m') (hM0 : w.markets kM = some m0)
    (hc : m0'.cumBadDebtPaid = m0.cumBadDebtPaid + minU sf m0.buffer) :
    ∃ sf' : UInt64, (¬ IsBankruptcyStep w w' → sf' = 0) ∧
      m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf' m.buffer := by
  by_cases hk : mktKey = kM
  · subst hk
    rw [mapUpdate_self] at hM'
    cases hM'
    cases Option.some.inj (hM.symm.trans hM0)
    exact ⟨sf, fun hNot => absurd hBk hNot, hc⟩
  · rw [mapUpdate_ne _ _ hk] at hM'
    exact bd_same (hM'.symm.trans hM)

/-- **Pure Layer-2 21-Opcode Bad-Debt Step Theorem**: across ALL 21/21 Core opcodes,
    every non-bankrupt step preserves `cumBadDebtPaid` (`sf = 0`), and Op 12/13 charge `minU sf m.buffer`. -/
theorem abstractCore21Step_badDebt (dexKey mktKey : Pubkey) {w w' : AbstractWorld} {m m' : Market}
    (hStep : AbstractCore21Step dexKey w w') (hM : w.markets mktKey = some m) (hM' : w'.markets mktKey = some m') :
    ∃ sf : UInt64, (¬ IsBankruptcyStep w w' → sf = 0) ∧
      m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer := by
  cases hStep with
  | core14 h14 =>
    cases h14 with
    | core9 h9 =>
      cases h9 with
      | core hC =>
        rcases hC with ⟨op, hOp⟩
        cases op with
        | depositCollateral _ _ _ _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
          exact bd_same (hM'.symm.trans hM)
        | withdrawCollateral _ _ _ _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
          exact bd_same (hM'.symm.trans hM)
        | resolveMarket _ kM =>
          obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, hDust, rfl⟩ := hOp
          exact bd_upd hM hM' hM0 hDust.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        | claimResolved _ kM _ _ _ =>
          obtain ⟨_, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, _, _, hDust, _, _, _, rfl⟩ := hOp
          exact bd_upd hM hM' hM0 hDust.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      | pool hP =>
        cases hP with
        | mk hOp =>
          cases ‹AbstractPoolOp› with
          | depositInsurance _ kM _ _ _ | withdrawInsurance _ kM _ _ _
          | depositBuffer _ kM _ _ _ | withdrawBuffer _ kM _ _ _ =>
            obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
            exact bd_upd hM hM' hM0 rfl
          | startWindDown kM =>
            obtain ⟨_, hM0, _, _, rfl⟩ := hOp
            exact bd_upd hM hM' hM0 rfl
    | admin hAdm _ =>
      cases hAdm with
      | mk hOp =>
        cases ‹AbstractAdminOp› with
        | initDex _ _ _ _ _ _ | createPortfolio _ _ _ =>
          obtain ⟨_, _, _, rfl⟩ := hOp
          exact bd_same (hM'.symm.trans hM)
        | createMarket _ kM _ =>
          obtain ⟨_, _, hNoM, _, _, _, _, _, _, rfl⟩ := hOp
          dsimp only at hM'
          rw [mapUpdate_ne _ _ (fun h : mktKey = kM => Option.some_ne_none _ (hM.symm.trans (h.symm ▸ hNoM)))] at hM'
          exact bd_same (hM'.symm.trans hM)
        | updateOracle kM _ =>
          obtain ⟨_, hM0, _, _, _, _, _, _, _, _, _, _, _, hBd, rfl⟩ := hOp
          exact bd_upd hM hM' hM0 hBd
        | claimReward _ kM _ _ _ =>
          obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
          exact bd_upd hM hM' hM0 rfl
  | maint hMnt =>
    rcases hMnt with ⟨op, hOp⟩
    cases op with
    | setPortfolioMatcher _ _ _ =>
      obtain ⟨_, _, _, rfl⟩ := hOp
      exact bd_same (hM'.symm.trans hM)
    | closePortfolio _ _ =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
      exact bd_same (hM'.symm.trans hM)
    | closeMarket kM =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
      dsimp only at hM'
      by_cases hk : mktKey = kM
      · subst hk
        rw [mapRemove_self] at hM'
        cases hM'
      · rw [mapRemove_ne _ hk] at hM'
        exact bd_same (hM'.symm.trans hM)
    | clearDeadLeg kD kM kP =>
      have hBk : IsBankruptcyStep w w' := Or.inl ⟨kD, kM, kP, hOp⟩
      obtain ⟨_, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, ⟨_, _, hc⟩, rfl⟩ := hOp
      exact bd_bankrupt hBk hM hM' hM0 hc
  | trade hTr =>
    rcases hTr with ⟨op, hOp⟩
    cases op with
    | refreshLeg _ kM _ =>
      obtain ⟨_, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, hBd, rfl⟩ := hOp
      exact bd_upd hM hM' hM0 hBd
    | trade _ kM _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, hBd, rfl⟩ := hOp
      exact bd_upd hM hM' hM0 hBd
    | liquidate kD kM kV kVa fee =>
      have hBk : IsBankruptcyStep w w' := Or.inr ⟨kD, kM, kV, kVa, fee, hOp⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, ⟨_, _, hc⟩, rfl⟩ := hOp
      exact bd_bankrupt hBk hM hM' hM0 hc
    | tradeWithMatcher _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, mktUpds, _, _, _, _, _, _, _, _, _, _, _, rfl, hNd, hMkts, rfl⟩ := hOp
      dsimp only at hM'
      by_cases hIn : ∃ kv ∈ mktUpds, kv.1 = mktKey
      · obtain ⟨⟨km, mv⟩, hMem, rfl⟩ := hIn
        rw [AbstractCoreTradeBridge.mapUpdateList_mem w.markets hNd hMem] at hM'
        cases hM'
        obtain ⟨m0, hOld, _, _, hBd⟩ := hMkts (km, m') hMem
        exact bd_eq (Option.some.inj (hM.symm.trans hOld) ▸ hBd)
      · rw [AbstractCoreTradeBridge.mapUpdateList_of_not_mem w.markets mktUpds
            fun kv hm eq => hIn ⟨kv, hm, eq⟩] at hM'
        exact bd_same (hM'.symm.trans hM)

/-- Compiled 21-opcode step preserving liveness of the tracked market `mktKey`. -/
abbrev CompiledTrackedMktStep (progId dexKey mktKey : Pubkey) (hCpi : VerifyCpiHandler)
    (c c' : AccountDb) : Prop :=
  CompiledCore21Step progId dexKey hCpi c c' ∧ (abstractOf progId c').markets mktKey ≠ none
private theorem tracked_step_mkt {progId dexKey mktKey : Pubkey} {hCpi : VerifyCpiHandler}
    {c c' : AccountDb} {w : AbstractWorld} (hR : AbsRel progId c w)
    (hSt : CompiledTrackedMktStep progId dexKey mktKey hCpi c c') :
    ∃ w' m', AbsRel progId c' w' ∧ AbstractCore21Step dexKey w w' ∧ w'.markets mktKey = some m' := by
  obtain ⟨w', hR', hA⟩ := compiled_core21_refines progId dexKey hCpi c c' w hR hSt.1
  have hNe : w'.markets mktKey ≠ none := (AbsRel.unique hR' (absRel_abstractOf progId c')) ▸ hSt.2
  cases hM' : w'.markets mktKey with
  | none => exact absurd hM' hNe
  | some m' => exact ⟨w', m', hR', hA, hM'⟩
/-- **Compiled 21-Opcode Non-Bankrupt Frame**: any non-bankrupt compiled Core step preserves `cumBadDebtPaid`. -/
theorem compiled_core21_nonbankrupt_ops_never_charge_buffer (progId dexKey mktKey : Pubkey)
    (hCpi : VerifyCpiHandler) {c c' : AccountDb} {w : AbstractWorld} {m : Market}
    (hR : AbsRel progId c w) (hM : w.markets mktKey = some m)
    (hStep : CompiledTrackedMktStep progId dexKey mktKey hCpi c c')
    (hNB : ∀ w', AbsRel progId c' w' → ¬ IsBankruptcyStep w w') :
    ∃ w' m', AbsRel progId c' w' ∧ w'.markets mktKey = some m' ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid := by
  obtain ⟨w', m', hR', hA, hM'⟩ := tracked_step_mkt hR hStep
  obtain ⟨sf, hsf, hc⟩ := abstractCore21Step_badDebt dexKey mktKey hA hM hM'
  exact ⟨w', m', hR', hM', by simpa [hsf (hNB w' hR'), minU_zero_left] using hc⟩
/-- **End-to-End 21-Opcode Compiled Trace Buffer Shortfall Conservation**: across arbitrary
    compiled `AccountDb` traces of ALL 21 Core opcodes, unbounded ghost conservation and exact
    modular `cumBadDebtPaid` correspondence hold even after the 64-bit on-chain counter wraps. -/
theorem compiled_core21_buffer_shortfall_trace_conservation (progId dexKey mktKey : Pubkey)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld} {m₀ : Market}
    (hR₀ : AbsRel progId c₀ w₀) (hM₀ : w₀.markets mktKey = some m₀) (initBadDebt : Nat)
    (hInit : m₀.cumBadDebtPaid.toNat = initBadDebt % 2 ^ 64)
    (hTr : AbstractTrace (CompiledTrackedMktStep progId dexKey mktKey hCpi) c₀ cₙ) :
    ∃ wₙ mₙ events, AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ ∧
      ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      mₙ.cumBadDebtPaid.toNat = (initBadDebt + ghostBadDebtPaid events) % 2 ^ 64 ∧
      (initBadDebt + ghostBadDebtPaid events < 2 ^ 64 →
        mₙ.cumBadDebtPaid.toNat = initBadDebt + ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) := by
  suffices hMod : ∃ wₙ mₙ events, AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ ∧
      mₙ.cumBadDebtPaid.toNat = (initBadDebt + ghostBadDebtPaid events) % 2 ^ 64 by
    obtain ⟨wₙ, mₙ, events, hRₙ, hMₙ, hM⟩ := hMod
    exact ⟨wₙ, mₙ, events, hRₙ, hMₙ, event_trace_conservation events, hM,
      fun hb => hM.trans (Nat.mod_eq_of_lt hb), event_trace_sufficient_buffer events⟩
  induction hTr with
  | refl => exact ⟨w₀, m₀, [], hR₀, hM₀, by simpa [ghostBadDebtPaid] using hInit⟩
  | @step c₂ c₃ _ hSt ih =>
    obtain ⟨w₂, m₂, evs, hR₂, hM₂, hMod₂⟩ := ih
    obtain ⟨w₃, m₃, hR₃, hA, hM₃⟩ := tracked_step_mkt hR₂ hSt
    obtain ⟨sf, -, hc⟩ := abstractCore21Step_badDebt dexKey mktKey hA hM₂ hM₃
    let e : ShortfallEvent := ⟨sf.toNat, m₂.buffer.toNat⟩
    refine ⟨w₃, m₃, e :: evs, hR₃, hM₃, ?_⟩
    have hCh : (minU sf m₂.buffer).toNat = e.charge := minU_toNat sf m₂.buffer
    have hG : ghostBadDebtPaid (e :: evs) = e.charge + ghostBadDebtPaid evs := by simp [ghostBadDebtPaid]
    rw [hc, UInt64.toNat_add, hMod₂, hCh, hG, Nat.mod_add_mod]
    exact congrArg (· % 2 ^ 64) (by omega)
end Percolator.Verify.AbstractBufferShortfall
#print axioms Percolator.Verify.AbstractBufferShortfallKernels.compiled_bankruptcy_settle_buffer_charge_exact
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_core21_nonbankrupt_ops_never_charge_buffer
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_core21_buffer_shortfall_trace_conservation
#print axioms Percolator.Verify.AbstractBufferShortfall.cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfall."
