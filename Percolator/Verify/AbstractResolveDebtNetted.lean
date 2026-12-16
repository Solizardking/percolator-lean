import Percolator.Verify.AbstractResolveDebtHandoff
import Percolator.Verify.AbstractExactCoreSpecTradeNetted
import LeanSVM.Verify.Hygiene
/-!
# Debt steps of `tradeCore` (all modes) and `tradeNettedCore` from the factorizations (Issue #171)

The statements of the legacy `tradeCore_debt`, `tradeNettedCore_debt` and `trade_dispatch_debt`,
derived from `tradeNettedCore_run` (one-time factorization), `mode23_debt` (hand-off modes) and the
mode-0 / mode-1 debt steps, which are taken as the hypotheses `ModeDebt 0` and `ModeDebt 1`.
Neither `tradeNettedCore` nor `tradeCore` is unfolded here.
-/
namespace Percolator.Verify.AbstractResolveDebtNetted
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractResolveDebtBase AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA AbstractResolveDebtTradeCoreB0
open AbstractExactCoreSpecTradeNettedSteps AbstractExactCoreSpecTradeNetted
open AbstractResolveDebtHandoffTail AbstractResolveDebtHandoff

/-- The debt step of `tradeCore` in the fixed mode `md` (the statement shape of the per-mode
    theorems `mode0_debt` / `mode1_debt`). -/
def ModeDebt (md : UInt8) : Prop :=
  ∀ {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr} {s t : SvmState},
    QuadFrame d m pL pS → MktKeyCtx pid c mk d m pL pS mktKey → StackRoom s 1056 →
    s.readU8 (args + TradeArgs.modeOff) = md → s.readU64 (args + TradeArgs.mktKeyOff) = mktKey →
    readPubkey s mktKey = mk → tradeCore d m pL pS args s = .ok () t →
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t

/-- `tradeCore` is a trade debt step in every mode (statement of the legacy `tradeCore_debt`). -/
theorem tradeCore_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1)
    {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  rcases tradeCore_mode h with m0 | m1 | m2 | m3
  · exact h0 qf ctx room m0 hKeyPtr hKeyRd h
  · exact h1 qf ctx room m1 hKeyPtr hKeyRd h
  · exact mode23_debt qf ctx room (Or.inl m2) hKeyPtr hKeyRd h
  · exact mode23_debt qf ctx room (Or.inr m3) hKeyPtr hKeyRd h

variable {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pA pB sub mktKey : Ptr}

/-- State invariant threaded through the sub-calls: the market key still reads `mk` and the stack
    pointer is in range. -/
def KeyOk (mk : Pubkey) (mktKey : Ptr) (s : SvmState) : Prop :=
  readPubkey s mktKey = mk ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- A stack-only step is a debt step and keeps the key invariant. -/
theorem stack_link (qf : QuadFrame d m pA pB) (ctx : MktKeyCtx pid c mk d m pA pB mktKey) {s u : SvmState}
    (mem : MemStackOr s u (fun _ => False)) (hle : u.stackSp.toNat ≤ s.stackSp.toNat) (ok : KeyOk mk mktKey s) :
    TradeDebtStep pid c mk m pA pB s u ∧ KeyOk mk mktKey u :=
  have p := pres_of_stack qf mem
  ⟨TradeDebtStep.of_pres p.1 p.2.1 p.2.2 hle,
    (ctx.read_pres (mem.weaken fun _ hf => hf.elim)).trans ok.1, Nat.le_trans hle ok.2⟩

/-- One `tradeCore` sub-call of `tradeNettedCore` is a debt step and keeps the key invariant. -/
theorem sub_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1) (qf : QuadFrame d m pA pB)
    (ctx : MktKeyCtx pid c mk d m pA pB mktKey) {A : TradeArgs} (hA : A.mktKey = mktKey) {s u : SvmState}
    (ok : KeyOk mk mktKey s) (sr : SubRun d m pA pB sub A s u) :
    TradeDebtStep pid c mk m pA pB s u ∧ KeyOk mk mktKey u := by
  obtain ⟨cs, hRd, mem, hsp, -, rc, hc⟩ := sr
  obtain ⟨dPre, okC⟩ := stack_link qf ctx mem (Nat.le_of_eq (congrArg UInt64.toNat hsp)) ok
  obtain ⟨st, dC⟩ := tradeCore_debt h0 h1 qf ctx rc ((congrArg TradeArgs.mktKey hRd).trans hA) okC.1 hc
  have fr := (core_frame qf rc hc).1
  exact ⟨dPre.trans dC, (ctx.read_pres (fr.mem.to_memStackOr rc.2)).trans okC.1, Nat.le_trans st.2 okC.2⟩

/-- `legCloseCapU64` is a debt step and keeps the key invariant. -/
theorem cap_link (qf : QuadFrame d m pA pB) (ctx : MktKeyCtx pid c mk d m pA pB mktKey) {p mid r : UInt64}
    {side : UInt8} {s u : SvmState} (room : StackRoom s 8) (ok : KeyOk mk mktKey s)
    (h : legCloseCapU64 m p mid side s = .ok r u) : TradeDebtStep pid c mk m pA pB s u ∧ KeyOk mk mktKey u :=
  have f := (legCap_frame room h).1
  stack_link qf ctx (f.to_memStackOr room.2) f.spLe ok

/-- The residual opening is a debt step. -/
theorem open_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1) (qf : QuadFrame d m pA pB)
    (ctx : MktKeyCtx pid c mk d m pA pB mktKey) {px fc rem2 : UInt64} {aw : UInt8} {s t : SvmState}
    (ok : KeyOk mk mktKey s) (op : OpenPhase d m pA pB sub mktKey aw px fc rem2 s t) :
    TradeDebtStep pid c mk m pA pB s t := by
  by_cases hp : rem2 > 0
  · exact (sub_debt h0 h1 qf ctx rfl ok (op.1 hp)).1
  · rw [op.2 hp]
    exact TradeDebtStep.refl _ _ _ _ _ _ _

/-- The hand-off stage and residual opening are a debt step. -/
theorem hand_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1) (qf : QuadFrame d m pA pB)
    (ctx : MktKeyCtx pid c mk d m pA pB mktKey) {px fc mid rem1 : UInt64} {aw : UInt8}
    {s t : SvmState} (ok : KeyOk mk mktKey s) (hp : HandPhase d m pA pB sub mktKey aw px fc mid rem1 s t) :
    TradeDebtStep pid c mk m pA pB s t := by
  by_cases hr : rem1 > 0
  · obtain ⟨remS, remB, sRS, sRB, s2, hCS, hCB, rS, rB, call, op⟩ := hp.1 hr
    obtain ⟨dS, okS⟩ := cap_link qf ctx rS ok hCS
    obtain ⟨dB, okB⟩ := cap_link qf ctx rB okS hCB
    obtain ⟨d2, ok2⟩ : TradeDebtStep pid c mk m pA pB sRB s2 ∧ KeyOk mk mktKey s2 := by
      rcases call with ⟨-, sr⟩ | ⟨-, -, sr⟩ | ⟨-, -, rfl⟩
      · obtain ⟨dd, o⟩ := sub_debt h0 h1 qf.swap ctx.swap rfl okB sr
        exact ⟨dd.swap, o⟩
      · exact sub_debt h0 h1 qf ctx rfl okB sr
      · exact ⟨TradeDebtStep.refl _ _ _ _ _ _ _, okB⟩
    exact ((dS.trans dB).trans d2).trans (open_debt h0 h1 qf ctx ok2 op)
  · exact open_debt h0 h1 qf ctx ok (hp.2 hr)

/-- `tradeNettedCore` is a trade debt step (statement of the legacy `tradeNettedCore_debt`). -/
theorem tradeNettedCore_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1)
    {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pB pS) (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeNettedCore d m pB pS args s = .ok () t) :
    StackStep s t 3368 ∧ TradeDebtStep pid c mk m pB pS s t := by
  have r0 : StackRoom s 3368 := room.mono (by decide)
  obtain ⟨sub, closeB, closeS, sA, sB, s0, s1, run⟩ := tradeNettedCore_run qf r0 hKeyPtr rfl rfl rfl rfl h
  obtain ⟨dA, okA⟩ := cap_link qf ctx (r0.mono (by decide)) ⟨hKeyRd, room.2⟩ run.capB
  obtain ⟨dB, okB⟩ := cap_link qf ctx (run.roomA.mono (by decide)) okA run.capS
  have hle : s0.stackSp.toNat ≤ sB.stackSp.toNat := by
    have := run.subLo
    have := run.subHi
    omega
  obtain ⟨d0, ok0⟩ := stack_link qf ctx run.initMem hle okB
  obtain ⟨d1, ok1⟩ : TradeDebtStep pid c mk m pB pS s0 s1 ∧ KeyOk mk mktKey s1 := by
    by_cases hp : cBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS > 0
    · obtain ⟨dd, o⟩ := sub_debt h0 h1 qf.swap ctx.swap rfl ok0 (run.close hp)
      exact ⟨dd.swap, o⟩
    · rw [run.noClose hp]
      exact ⟨TradeDebtStep.refl _ _ _ _ _ _ _, ok0⟩
  exact ⟨run.total, (((dA.trans dB).trans d0).trans d1).trans (hand_debt h0 h1 qf ctx ok1 run.hand)⟩

/-- The trade dispatch is a trade debt step (statement of the legacy `trade_dispatch_debt`). -/
theorem trade_dispatch_debt (h0 : ModeDebt 0) (h1 : ModeDebt 1)
    {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (ctx : MktKeyCtx pid c mk d m pL pS mktKey) (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () t) :
    TradeDebtStep pid c mk m pL pS s t := by
  cases tl
  · rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
    · exact (tradeNettedCore_debt h0 h1 qf.swap ctx.swap room hKeyPtr hKeyRd run).2.swap
    · exact (tradeCore_debt h0 h1 qf.swap ctx.swap (room.mono (by decide)) hKeyPtr hKeyRd run).2.swap
  · rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
    · exact (tradeNettedCore_debt h0 h1 qf ctx room hKeyPtr hKeyRd run).2
    · exact (tradeCore_debt h0 h1 qf ctx (room.mono (by decide)) hKeyPtr hKeyRd run).2

end Percolator.Verify.AbstractResolveDebtNetted

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtNetted."
