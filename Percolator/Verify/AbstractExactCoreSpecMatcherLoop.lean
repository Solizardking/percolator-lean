import Percolator.Verify.AbstractCoreExactRules
import LeanSVM.Verify.Hygiene
/-!
# Exact iteration of `settleMatcherOffersLoop` (Op 23 settle loop) (Issue #171, keystone)

One iteration of the settle loop reads the offer `i` from the settlement context, validates the
matcher's quote, writes five `TradeArgs` fields into the shared argument buffer and calls the Core
trade dispatch. `settleLoop_step` states this ONCE on top of the existing exact step
`AbstractCoreExactRules.settleMatcherOffersLoop_leg_step`: the hand-off state is the explicit
`matcherArgsState`, with the `TradeArgs` fields read back, the stack pointer and all memory outside the
argument buffer unchanged, the Core call in dispatch form, and the remaining loop. `settleLoop_done`
is the exit case.
-/
namespace Percolator.Verify.AbstractExactCoreSpecMatcherLoop
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.SymExec Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractCoreExactRules

/-- The hand-off state of one settle-loop iteration: five `TradeArgs` field writes into `argsBuf`. -/
def matcherArgsState (s : SvmState) (argsBuf mktKey : Ptr) (mode aw : UInt8) (qty px : UInt64) : SvmState :=
  ((((s.writeU64 (argsBuf + 0) mktKey).writeU64 (argsBuf + 8) mode.toUInt64).writeU8 (argsBuf + 9) aw).writeU64
    (argsBuf + 16) qty).writeU64 (argsBuf + 24) px

/-- Frame and read-back facts of `matcherArgsState`: only the 32 bytes of `argsBuf` change. -/
theorem matcherArgs_facts (s : SvmState) {argsBuf : Ptr} (mktKey : Ptr) (mode aw : UInt8) (qty px : UInt64)
    (hFit : argsBuf.toNat + 32 ≤ 2 ^ 64) :
    (matcherArgsState s argsBuf mktKey mode aw qty px).stackSp = s.stackSp ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).slot = s.slot ∧
    SymExec.MemBelowBoundOr 0 s (matcherArgsState s argsBuf mktKey mode aw qty px)
      (fun x => inSpan (argsBuf + 0) 8 x ∨ inSpan (argsBuf + 8) 8 x ∨ inSpan (argsBuf + 9) 1 x ∨
        inSpan (argsBuf + 16) 8 x ∨ inSpan (argsBuf + 24) 8 x) ∧
    SymExec.MemBelowBoundOr (argsBuf.toNat + 32) s (matcherArgsState s argsBuf mktKey mode aw qty px)
      (fun _ => False) ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).readU64 (argsBuf + TradeArgs.mktKeyOff) = mktKey ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).readU8 (argsBuf + TradeArgs.modeOff) = mode ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).readU8 (argsBuf + TradeArgs.allowWideCloseOff) = aw ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).readU64 (argsBuf + TradeArgs.qtyOff) = qty ∧
    (matcherArgsState s argsBuf mktKey mode aw qty px).readU64 (argsBuf + TradeArgs.execPriceOff) = px := by
  obtain ⟨s₁, hs₁⟩ : ∃ t, t = s.writeU64 (argsBuf + 0) mktKey := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ t, t = s₁.writeU64 (argsBuf + 8) mode.toUInt64 := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ t, t = s₂.writeU8 (argsBuf + 9) aw := ⟨_, rfl⟩
  obtain ⟨s₄, hs₄⟩ : ∃ t, t = s₃.writeU64 (argsBuf + 16) qty := ⟨_, rfl⟩
  obtain ⟨s₅, hs₅⟩ : ∃ t, t = s₄.writeU64 (argsBuf + 24) px := ⟨_, rfl⟩
  have hSt : matcherArgsState s argsBuf mktKey mode aw qty px = s₅ := by
    rw [hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  rw [hSt]
  have hM : s₂.readU8 (argsBuf + 8) = mode := by
    simp [hs₂, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      UInt64.add_assoc]
  have rMode : s₅.readU8 (argsBuf + 8) = mode := hM ▸ by svm_frame_close
  have rAw : s₅.readU8 (argsBuf + 9) = aw := by svm_frame_close
  have rQty : s₅.readU64 (argsBuf + 16) = qty := by svm_frame_close
  have rPx : s₅.readU64 (argsBuf + 24) = px := by svm_frame_close
  have rKey : s₅.readU64 (argsBuf + 0) = mktKey := by svm_frame_close
  have hMem : SymExec.MemBelowBoundOr 0 s s₅ (fun x => inSpan (argsBuf + 0) 8 x ∨ inSpan (argsBuf + 8) 8 x ∨
      inSpan (argsBuf + 9) 1 x ∨ inSpan (argsBuf + 16) 8 x ∨ inSpan (argsBuf + 24) 8 x) := by
    svm_frame_close
  have hMemB : SymExec.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
    svm_frame_close
  have hSlot : s₅.slot = s.slot := by
    rw [hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simp only [hs₅, hs₄, hs₃, hs₂, hs₁, writeU64_stackSp, writeU8_stackSp], hSlot, hMem, hMemB, rKey, rMode,
    rAw, rQty, rPx⟩

/-- Exact factorization of one settle-loop iteration at offer `i`: the decoded offer fields, the matcher
    quote facts, the hand-off state `sA`, the Core dispatch from `sA` to `sNext` (portfolios ordered by the
    taker direction), and the remaining loop from `sNext`. -/
structure MatcherStep (d taker lp ctx : Ptr) (i : UInt64) (s sEnd : SvmState) (argsBuf : Ptr) (mkt : AccountView)
    (mode tl : UInt8) (limit price qty : UInt64) (sA sNext : SvmState) : Prop where
  argsEq : argsBuf = s.readU64 (ctx + 32)
  mktEq : mkt = s.readU64 (s.readU64 (ctx + 8) + i * 8)
  modeEq : mode = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18))
  tlEq : tl = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1))
  limitEq : limit = s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10))
  priceEq : price = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
  qtyEq : qty = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
  leg : MatcherLegFacts s ctx i
  state : sA = matcherArgsState s argsBuf (AccountView.keyPtr mkt) mode (if limit != 0 then 1 else 0) qty price
  core : (if mode == 4 then tradeNettedCore d (AccountView.dataPtr mkt) (cond (tl != 0) taker lp)
      (cond (tl != 0) lp taker) argsBuf
    else tradeCore d (AccountView.dataPtr mkt) (cond (tl != 0) taker lp) (cond (tl != 0) lp taker) argsBuf) sA =
    .ok () sNext
  rest : settleMatcherOffersLoop d taker lp ctx (i + 1) sNext = .ok () sEnd

/-- One iteration of the Op 23 settle loop inside the loop guard, as a `MatcherStep`. -/
theorem settleLoop_step {d taker lp ctx : Ptr} {i : UInt64} {s sEnd : SvmState} (hi : i < MAX_LEGS)
    (hk : i < s.readU64 (ctx + 24)) (h : settleMatcherOffersLoop d taker lp ctx i s = .ok () sEnd) :
    ∃ (argsBuf : Ptr) (mkt : AccountView) (mode tl : UInt8) (limit price qty : UInt64) (sA sNext : SvmState),
      MatcherStep d taker lp ctx i s sEnd argsBuf mkt mode tl limit price qty sA sNext := by
  obtain ⟨hLeg, sNext, hCore, hRest⟩ := (settleMatcherOffersLoop_leg_step h).1 ⟨hi, hk⟩
  refine ⟨_, _, _, _, _, _, _, _, sNext, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLeg, rfl, ?_, hRest⟩⟩
  simp only [Bool.cond_eq_ite]
  rcases hCore with ⟨h4, hc⟩ | ⟨hn, hc⟩
  · rw [ite_eq_left (beq_iff_eq.mpr h4)]
    exact hc
  · rw [ite_eq_right (by simpa using hn)]
    exact hc

/-- Outside the loop guard the settle loop returns immediately. -/
theorem settleLoop_done {d taker lp ctx : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hn : ¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)))
    (h : settleMatcherOffersLoop d taker lp ctx i s = .ok () sEnd) : sEnd = s :=
  (settleMatcherOffersLoop_leg_step h).2 hn

end Percolator.Verify.AbstractExactCoreSpecMatcherLoop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecMatcherLoop."
