import Percolator.Verify.AbstractCoreExactRules
import LeanSVM.Verify.Hygiene
/-!
# Exact stack hand-off of `handleTrade` to the Core trade kernels (Issue #171, keystone)

After its account prefix, `handleTrade` allocates `mktArr` (8 bytes), the freshness context (40 bytes)
and the `TradeArgs` struct (40 bytes) on the stack, writes their fields and calls `tradeNettedCore`
(mode 4) or `tradeCore`. `tradeBody_split` steps this straight-line block ONCE, for arbitrary payloads:
the hand-off state is the explicit function `tradeArgsState` of the entry state, every `TradeArgs` and
freshness-context field is read back at it, and the stack / memory frame facts are stated.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandlerArgs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.SymExec Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- The exact state at which `handleTrade` calls the Core kernel: three stack allocations (`mktArr`,
    8 bytes, then the freshness context, 40 bytes, then `TradeArgs`, 40 bytes) and their field writes,
    in source order. `ts` / `tc` are the trailing-account cursor and count. -/
def tradeArgsState (s : SvmState) (mkt pid mktKey ts tc : UInt64) (mode : UInt8) (qty px : UInt64) : SvmState :=
  let mktArr := s.stackSp - 8
  let s2 := (withStackSp s mktArr).writeU64 (mktArr + 0) mkt
  let fc := s2.stackSp - 40
  let s8 := (((((withStackSp s2 fc).writeU64 (fc + 0) pid).writeU64 (fc + 8) mktArr).writeU64
    (fc + 16) 1).writeU64 (fc + 24) ts).writeU64 (fc + 32) tc
  let args := s8.stackSp - 40
  ((((((withStackSp s8 args).writeU64 (args + 0) mktKey).writeU64
    (args + 8) mode.toUInt64).writeU8 (args + 9) 1).writeU64 (args + 16) qty).writeU64
    (args + 24) px).writeU64 (args + 32) fc

/-- Exact factorization of the stack hand-off block: the state `sA` is `tradeArgsState`, the `TradeArgs`
    struct at `args` and the freshness context at `fc` hold the given payloads, only the stack below the
    entry stack pointer changed, and the dispatch runs from `sA` to `sPost`. -/
structure TradeBody (d m pL pS mkt pid mktKey ts tc : UInt64) (mode : UInt8) (qty px : UInt64)
    (s sPost : SvmState) (args fc : Ptr) (sA : SvmState) : Prop where
  argsEq : args = s.stackSp - 8 - 40 - 40
  fcEq : fc = s.stackSp - 8 - 40
  state : sA = tradeArgsState s mkt pid mktKey ts tc mode qty px
  spEq : sA.stackSp = args
  stack : StackStep s sA 88
  mem : MemBelowSpOr s sA (fun _ => False)
  slot : sA.slot = s.slot
  rKey : sA.readU64 (args + TradeArgs.mktKeyOff) = mktKey
  rMode : sA.readU8 (args + TradeArgs.modeOff) = mode
  rAw : sA.readU8 (args + TradeArgs.allowWideCloseOff) = 1
  rQty : sA.readU64 (args + TradeArgs.qtyOff) = qty
  rPx : sA.readU64 (args + TradeArgs.execPriceOff) = px
  rFc : sA.readU64 (args + TradeArgs.freshCtxOff) = fc
  fPid : sA.readU64 (fc + 0) = pid
  fArr : sA.readU64 (fc + 8) = s.stackSp - 8
  fOne : sA.readU64 (fc + 16) = 1
  fTs : sA.readU64 (fc + 24) = ts
  fTc : sA.readU64 (fc + 32) = tc
  aMkt : sA.readU64 (s.stackSp - 8 + 0) = mkt
  core : (if mode == 4 then tradeNettedCore d m pL pS args else tradeCore d m pL pS args) sA = .ok () sPost

/-- The stack hand-off block of `handleTrade`, stepped once for arbitrary payloads. -/
theorem tradeBody_split {d m pL pS mkt pid mktKey ts tc : UInt64} {mode : UInt8} {qty px : UInt64}
    {s sPost : SvmState} (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      let args ← stackAlloc 40
      storeU64 args 0 mktKey
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 px
      storeU64 args 32 freshCtx
      if (mode == 4) = true then tradeNettedCore d m pL pS args else tradeCore d m pL pS args) s = .ok () sPost) :
    ∃ args fc sA, TradeBody d m pL pS mkt pid mktKey ts tc mode qty px s sPost args fc sA := by
  svm_symexec hRun 15
  have hMem : MemBelowSpOr s s₁₅ (fun _ => False) := by svm_frame_close
  have hA : args = s.stackSp - 8 - 40 - 40 := by simp only [*, writeU64_stackSp, withStackSp_stackSp]
  have hF : freshCtx = s.stackSp - 8 - 40 := by simp only [*, writeU64_stackSp, withStackSp_stackSp]
  have hNW : args.toNat + 40 ≤ 2 ^ 64 := hA ▸ by u64_arith
  have hSp : s₁₅.stackSp = args := by
    simp only [*, writeU64_stackSp, writeU8_stackSp, withStackSp_stackSp]
  have hM : s₁₁.readU8 (args + 8) = mode := by
    simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      UInt64.add_assoc]
  have rMode : s₁₅.readU8 (args + TradeArgs.modeOff) = mode := hM ▸ by svm_frame_close
  have rAw : s₁₅.readU8 (args + TradeArgs.allowWideCloseOff) = 1 := by svm_frame_close
  have rQty : s₁₅.readU64 (args + TradeArgs.qtyOff) = qty := by svm_frame_close
  have rPx : s₁₅.readU64 (args + 24) = px := by svm_frame_close
  have rFc : s₁₅.readU64 (args + TradeArgs.freshCtxOff) = freshCtx := by svm_frame_close
  have fPid : s₁₅.readU64 (freshCtx + 0) = pid := by svm_frame_close
  have fArr : s₁₅.readU64 (freshCtx + 8) = mktArr := by svm_frame_close
  have fOne : s₁₅.readU64 (freshCtx + 16) = 1 := by svm_frame_close
  have fTs : s₁₅.readU64 (freshCtx + 24) = ts := by svm_frame_close
  have fTc : s₁₅.readU64 (freshCtx + 32) = tc := by svm_frame_close
  have aMkt : s₁₅.readU64 (mktArr + 0) = mkt := by svm_frame_close
  have rKey : s₁₅.readU64 (args + 0) = mktKey := by svm_frame_close
  have hSt : s₁₅ = tradeArgsState s mkt pid mktKey ts tc mode qty px := by
    rw [hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hargs, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hfreshCtx, hs₂, hs₁, hmktArr]
    rfl
  exact ⟨args, freshCtx, s₁₅, ⟨hA, hF, hSt, hSp, hstack, hMem, hframe.slotEq, rKey, rMode, rAw, rQty, rPx, rFc,
    fPid, hmktArr ▸ fArr, fOne, fTs, fTc, hmktArr ▸ aMkt, hRun⟩⟩

end Percolator.Verify.AbstractExactCoreSpecTradeHandlerArgs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandlerArgs."
