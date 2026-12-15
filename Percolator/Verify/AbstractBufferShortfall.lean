/-
  Percolator.Verify.AbstractBufferShortfall
  Cross-market sibling isolation (with kernel-checked 2-market order witness),
  unbounded ghost/wrapping counter conservation, opcode/mode-tagged non-bankrupt
  and Op 12 Mode-1 takeover frames, and step-indexed 21-opcode compiled `AccountDb`
  buffer shortfall trace accounting built on `AbstractBufferShortfallSteps`.
-/
import Percolator.Verify.AbstractBufferShortfallProv
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractBufferShortfall

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractBufferShortfallKernels Percolator.Verify.AbstractBufferShortfallSteps
open Percolator.Verify.AbstractBufferShortfallProv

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

/-! ## 3. Opcode/Mode-Tagged Frames & Step-Indexed 21-Opcode Compiled Shortfall Trace -/

/-- Compiled 21-opcode step preserving liveness of the tracked market `mktKey`. -/
abbrev CompiledTrackedMktStep (progId dexKey mktKey : Pubkey) (hCpi : VerifyCpiHandler)
    (c c' : AccountDb) : Prop :=
  CompiledCore21Step progId dexKey hCpi c c' ∧ (abstractOf progId c').markets mktKey ≠ none

private theorem tracked_tagged_step_mkt {progId dexKey mktKey : Pubkey} {hCpi : VerifyCpiHandler}
    {kind : Core21OpKind} {c c' : AccountDb} {w : AbstractWorld} (hR : AbsRel progId c w)
    (hSt : CompiledCore21TaggedStep progId dexKey hCpi kind c c')
    (hLive : (abstractOf progId c').markets mktKey ≠ none) :
    ∃ w' m', AbsRel progId c' w' ∧ AbstractCore21TaggedStep dexKey kind w w' ∧ w'.markets mktKey = some m' := by
  obtain ⟨w', hR', hA⟩ := compiled_core21_tagged_refines progId dexKey hCpi kind hR hSt
  have hNe : w'.markets mktKey ≠ none := (AbsRel.unique hR' (absRel_abstractOf progId c')) ▸ hLive
  cases hM' : w'.markets mktKey with
  | none => exact absurd hM' hNe
  | some m' => exact ⟨w', m', hR', hA, hM'⟩

/-- **Compiled 21-Opcode Non-Bankrupt Frame (Opcode/Mode-Tagged)**:
    any non-bankrupt compiled Core step (all 19 non-bankrupt ops + Op 12 Mode-1 takeover,
    separated by `¬ IsBankruptcyOp kind` rather than a state-pair predicate) preserves
    `cumBadDebtPaid`, and all non-buffer-admin ops (`¬ IsBufferAdminOp kind`) also preserve `buffer`. -/
theorem compiled_core21_nonbankrupt_ops_never_charge_buffer (progId dexKey mktKey : Pubkey)
    (hCpi : VerifyCpiHandler) {kind : Core21OpKind} {c c' : AccountDb} {w : AbstractWorld} {m : Market}
    (hR : AbsRel progId c w) (hM : w.markets mktKey = some m)
    (hStep : CompiledCore21TaggedStep progId dexKey hCpi kind c c')
    (hLive : (abstractOf progId c').markets mktKey ≠ none)
    (hNB : ¬ IsBankruptcyOp kind) :
    ∃ w' m', AbsRel progId c' w' ∧ w'.markets mktKey = some m' ∧
      m'.cumBadDebtPaid = m.cumBadDebtPaid ∧
      (¬ IsBufferAdminOp kind → m'.buffer = m.buffer) := by
  obtain ⟨w', m', hR', hA, hM'⟩ := tracked_tagged_step_mkt hR hStep hLive
  obtain ⟨sf, hc, hsf, hBuf, _⟩ := abstractCore21TaggedStep_shortfall dexKey mktKey hA hM hM'
  exact ⟨w', m', hR', hM', by simpa [hsf hNB, minU_zero_left] using hc, hBuf hNB⟩

/-- **Compiled Op 12 Mode-1 Takeover Counter Frame**: Mode-1 takeover (`liqIxMode ix = 1`)
    is non-bankrupt and preserves BOTH `m'.buffer = m.buffer` and `m'.cumBadDebtPaid = m.cumBadDebtPaid`. -/
theorem compiled_takeover_counter_frame (progId dexKey mktKey : Pubkey)
    (hCpi : VerifyCpiHandler) {c metas signers ix post} {w : AbstractWorld} {m : Market}
    (hR : AbsRel progId c w) (hM : w.markets mktKey = some m)
    (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hMode1 : liqIxMode ix = 1)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w' m', AbsRel progId (commitTx c metas signers post) w' ∧ w'.markets mktKey = some m' ∧
      m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid := by
  obtain ⟨w', hR', ⟨hT, hOp⟩⟩ :=
    compiled_op12_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hRun
  cases ‹AbstractTradeOp› with
  | refreshLeg _ _ _ | trade _ _ _ _ | tradeWithMatcher _ _ _ _ _ => cases hT
  | liquidate kD kM kV kVa isTk fee =>
    have hTk : isTk = true := by
      have hEq := Option.some.inj hT
      simp [hMode1] at hEq
      exact hEq
    subst hTk
    have hM' : ∃ m', w'.markets mktKey = some m' := by
      obtain ⟨_, _, _, m', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      dsimp only
      by_cases hk : mktKey = kM
      · exact ⟨m', by rw [hk, mapUpdate_self]⟩
      · exact ⟨m, by rw [mapUpdate_ne _ _ hk]
                     exact hM⟩
    obtain ⟨m', hM'⟩ := hM'
    have hTag : AbstractCore21TaggedStep dexKey .liquidateMode1 w w' := .trade hOp
    obtain ⟨sf, hc, hsf, hBuf, _⟩ := abstractCore21TaggedStep_shortfall dexKey mktKey hTag hM hM'
    exact ⟨w', m', hR', hM', hBuf id id, by simpa [hsf id, minU_zero_left] using hc⟩

/-- Single compiled 21-opcode step on `AccountDb` pinned 1-to-1 to its executed opcode/mode
    tag `kind`, recorded `ShortfallEvent` (`e.bufferPre = m.buffer.toNat`, `e.shortfall = sf.toNat`),
    and exact `StepShortfallProvenance` (pinned victim `SettlementExact` on Op 12 Mode-0 / Op 13). -/
def StepRecordsEvent (progId dexKey mktKey : Pubkey) (hCpi : VerifyCpiHandler)
    (kind : Core21OpKind) (e : ShortfallEvent) (c c' : AccountDb) : Prop :=
  CompiledCore21TaggedStep progId dexKey hCpi kind c c' ∧
  ∃ (w w' : AbstractWorld) (m m' : Market) (sf : UInt64),
    AbsRel progId c w ∧ AbsRel progId c' w' ∧
    w.markets mktKey = some m ∧ w'.markets mktKey = some m' ∧
    e = ⟨sf.toNat, m.buffer.toNat⟩ ∧
    StepShortfallProvenance mktKey kind w m m' sf

/-- Step-indexed compiled 21-opcode `AccountDb` trace recording `(kind, ShortfallEvent)` 1-to-1
    with every executed compiled step (eliminating any vacuous existential `events`). -/
inductive CompiledCore21ShortfallTrace (progId dexKey mktKey : Pubkey) (hCpi : VerifyCpiHandler) :
    List (Core21OpKind × ShortfallEvent) → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) :
      CompiledCore21ShortfallTrace progId dexKey mktKey hCpi [] c c
  | step {log : List (Core21OpKind × ShortfallEvent)} {c₀ c₁ c₂ : AccountDb}
      {kind : Core21OpKind} {e : ShortfallEvent}
      (hPrev : CompiledCore21ShortfallTrace progId dexKey mktKey hCpi log c₀ c₁)
      (hStep : StepRecordsEvent progId dexKey mktKey hCpi kind e c₁ c₂) :
      CompiledCore21ShortfallTrace progId dexKey mktKey hCpi ((kind, e) :: log) c₀ c₂

/-- Completeness: every untagged `CompiledTrackedMktStep` trace lifts into a step-indexed
    `CompiledCore21ShortfallTrace` recording the exact `(kind, ShortfallEvent)` at every step. -/
theorem compiled_core21_trace_records_events (progId dexKey mktKey : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld} {m₀ : Market}
    (hR₀ : AbsRel progId c₀ w₀) (hM₀ : w₀.markets mktKey = some m₀)
    (hTr : AbstractTrace (CompiledTrackedMktStep progId dexKey mktKey hCpi) c₀ cₙ) :
    ∃ log wₙ mₙ, CompiledCore21ShortfallTrace progId dexKey mktKey hCpi log c₀ cₙ ∧
      AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ := by
  induction hTr with
  | refl => exact ⟨[], w₀, m₀, .refl c₀, hR₀, hM₀⟩
  | @step c₂ c₃ _ hSt ih =>
    obtain ⟨log, w₂, m₂, hLog, hR₂, hM₂⟩ := ih
    obtain ⟨kind, hTag⟩ := compiledCore21Step_toTagged hSt.1
    obtain ⟨w₃, m₃, hR₃, hA, hM₃⟩ := tracked_tagged_step_mkt hR₂ hTag hSt.2
    obtain ⟨sf, hProv⟩ := abstractCore21TaggedStep_shortfall dexKey mktKey hA hM₂ hM₃
    exact ⟨(kind, ⟨sf.toNat, m₂.buffer.toNat⟩) :: log, w₃, m₃,
      .step hLog ⟨hTag, w₂, w₃, m₂, m₃, sf, hR₂, hR₃, hM₂, hM₃, rfl, hProv⟩, hR₃, hM₃⟩

/-- **End-to-End Step-Indexed 21-Opcode Compiled Trace Buffer Shortfall Conservation**:
    for ANY step-indexed `CompiledCore21ShortfallTrace` with recorded `log`, the exact recorded
    `events := log.map Prod.snd` (pinned 1-to-1 to every compiled step with victim-pinned
    `SettlementExact` provenance) satisfies unbounded ghost conservation, non-bankrupt
    zero-shortfall, and exact modular `cumBadDebtPaid` correspondence. -/
theorem compiled_core21_buffer_shortfall_trace_conservation (progId dexKey mktKey : Pubkey)
    (hCpi : VerifyCpiHandler) {log : List (Core21OpKind × ShortfallEvent)} {c₀ cₙ : AccountDb}
    {w₀ : AbstractWorld} {m₀ : Market}
    (hR₀ : AbsRel progId c₀ w₀) (hM₀ : w₀.markets mktKey = some m₀) (initBadDebt : Nat)
    (hInit : m₀.cumBadDebtPaid.toNat = initBadDebt % 2 ^ 64)
    (hTr : CompiledCore21ShortfallTrace progId dexKey mktKey hCpi log c₀ cₙ) :
    let events := log.map Prod.snd
    ∃ wₙ mₙ, AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ ∧
      (∀ ke ∈ log, ¬ IsBankruptcyOp ke.1 → ke.2.shortfall = 0) ∧
      (∀ ke ∈ log, ∀ kM kP, opBankruptTarget ke.1 = some (kM, kP) →
        ∃ (w w' : AbstractWorld) (m m' : Market) (sf : UInt64),
          w.markets mktKey = some m ∧ w'.markets mktKey = some m' ∧
          ke.2 = ⟨sf.toNat, m.buffer.toNat⟩ ∧ BankruptTargetProvenance mktKey kM kP w m m' sf) ∧
      ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      mₙ.cumBadDebtPaid.toNat = (initBadDebt + ghostBadDebtPaid events) % 2 ^ 64 ∧
      (initBadDebt + ghostBadDebtPaid events < 2 ^ 64 →
        mₙ.cumBadDebtPaid.toNat = initBadDebt + ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) := by
  dsimp only
  suffices hCore : ∃ wₙ mₙ, AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ ∧
      (∀ ke ∈ log, ¬ IsBankruptcyOp ke.1 → ke.2.shortfall = 0) ∧
      (∀ ke ∈ log, ∀ kM kP, opBankruptTarget ke.1 = some (kM, kP) →
        ∃ (w w' : AbstractWorld) (m m' : Market) (sf : UInt64),
          w.markets mktKey = some m ∧ w'.markets mktKey = some m' ∧
          ke.2 = ⟨sf.toNat, m.buffer.toNat⟩ ∧ BankruptTargetProvenance mktKey kM kP w m m' sf) ∧
      mₙ.cumBadDebtPaid.toNat = (initBadDebt + ghostBadDebtPaid (log.map Prod.snd)) % 2 ^ 64 by
    obtain ⟨wₙ, mₙ, hRₙ, hMₙ, hNB, hProv, hMod⟩ := hCore
    exact ⟨wₙ, mₙ, hRₙ, hMₙ, hNB, hProv, event_trace_conservation _, hMod,
      fun hb => hMod.trans (Nat.mod_eq_of_lt hb), event_trace_sufficient_buffer _⟩
  induction hTr with
  | refl => exact ⟨w₀, m₀, hR₀, hM₀, nofun, nofun, by simpa [ghostBadDebtPaid] using hInit⟩
  | @step log' _ c₁ c₂ kind e _ hSt ih =>
    obtain ⟨w₁, m₁, hR₁, hM₁, hNB₁, hProv₁, hMod₁⟩ := ih hR₀
    obtain ⟨_, wA, w₂, mA, m₂, sf, hRA, hR₂, hMA, hM₂, hEv, hProv⟩ := hSt
    cases AbsRel.unique hR₁ hRA
    cases Option.some.inj (hM₁.symm.trans hMA)
    refine ⟨w₂, m₂, hR₂, hM₂, fun ke hMem hNotBk => ?_, fun ke hMem kM kP hTgt => ?_, ?_⟩
    · rcases List.mem_cons.mp hMem with rfl | hTail
      · rw [hEv]
        exact congrArg UInt64.toNat (hProv.2.1 hNotBk)
      · exact hNB₁ ke hTail hNotBk
    · rcases List.mem_cons.mp hMem with rfl | hTail
      · exact ⟨w₁, w₂, m₁, m₂, sf, hM₁, hM₂, hEv, hProv.2.2.2 kM kP hTgt⟩
      · exact hProv₁ ke hTail kM kP hTgt
    · have hCh : (minU sf m₁.buffer).toNat = e.charge := by
        rw [hEv]
        exact minU_toNat sf m₁.buffer
      have hG : ghostBadDebtPaid (((kind, e) :: log').map Prod.snd) =
          e.charge + ghostBadDebtPaid (log'.map Prod.snd) := by
        simp [ghostBadDebtPaid]
      rw [hProv.1, UInt64.toNat_add, hMod₁, hCh, hG, Nat.mod_add_mod]
      exact congrArg (· % 2 ^ 64) (by omega)

end Percolator.Verify.AbstractBufferShortfall

#print axioms Percolator.Verify.AbstractBufferShortfallKernels.compiled_bankruptcy_settle_buffer_charge_exact
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_core21_nonbankrupt_ops_never_charge_buffer
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_takeover_counter_frame
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_core21_trace_records_events
#print axioms Percolator.Verify.AbstractBufferShortfall.compiled_core21_buffer_shortfall_trace_conservation
#print axioms Percolator.Verify.AbstractBufferShortfall.cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfall."
