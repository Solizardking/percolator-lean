/-
  Percolator.Verify.AbstractOpenOwnerMatcherBand — Zero-limit spread-band enforcement
  across `tradeCore`, `tradeNettedCore`, and `MatcherBandTrace`.
-/
import Percolator.Verify.AbstractOpenOwnerTrade
import Percolator.Verify.AbstractOpenOwnerMatcherDefs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerMatcherBand

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractCoreLiveRules AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore
open AbstractOpenOwnerMatcherDefs AbstractOpenOwnerBandFrame
open AbstractOpenOwnerQuadFrame AbstractOpenOwnerTradeCore AbstractOpenOwnerTrade

private abbrev BandBound (m : Ptr) (price : UInt64) (s : SvmState) : Prop :=
  priceDistance price (Market.read s m).markPrice ≤
    (Market.read s m).markPrice.toNat *
      ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat

private theorem bandTransport {price m : Ptr} {s t : SvmState}
    (same : BandFields t m = BandFields s m) (band : BandBound m price t) : BandBound m price s := by
  have mark : (Market.read t m).markPrice = (Market.read s m).markPrice := congrArg Prod.fst same
  have im : (Market.read t m).imBps = (Market.read s m).imBps := congrArg (fun x => x.2.1) same
  have mm : (Market.read t m).mmBps = (Market.read s m).mmBps := congrArg (fun x => x.2.2) same
  simpa only [BandBound, mark, im, mm] using band

@[irreducible] private def bandStop {α : Type} (f : SolanaM α) : SolanaM α := f

private theorem bandSpreadStop {α : Type} {m l r qty price : Ptr} {s t : SvmState}
    {f : Unit → SolanaM α} {a : α} (low : 8 ≤ s.stackSp.toNat) (positive : price ≠ 0)
    (run : (applyExecSpread m l r qty price true >>= f) s = .ok a t) :
    ∃ u, BandBound m price s ∧ bandStop (f ()) u = .ok a t :=
  let ⟨⟨⟩, u, spread, rest⟩ := (bind_ok_iff ..).mp run
  ⟨u, clamped_spread_price_band low positive spread, by simpa only [bandStop] using rest⟩

set_option hygiene false in
local macro "band_mode_proof" : tactic => `(tactic| (
  unpack_qf
  have ⟨low, high⟩ := room
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  try replace run := ownerOracleIte run
  try simp only [wide1, beq_self_eq_true] at run
  svm_symexec +split run using [bandSpreadStop, oracle_rule, ownerFindLeg, ownerAllocQ,
    ownerSettleQ, sideCap_rule, closeCap_frame, ownerDebitQ, ownerBilateral]
  all_goals exact bandTransport (by band_close) happlyExecSpread))

private theorem tradeCore_zero_limit_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (wide : s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    BandBound Q.m (s.readU64 (args + TradeArgs.execPriceOff)) s := by
  by_cases mode0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · band_mode_proof
  by_cases mode1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · have wide1 := wide mode1
    band_mode_proof
  by_cases mode2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · band_mode_proof
  by_cases mode3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · band_mode_proof
  have ⟨low, high⟩ := room
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  cases run

private theorem bandCoreStop {Q : OwnerQuad} {b : Bool} {args : Ptr} {s t : SvmState}
    {α : Type} {f : Unit → SolanaM α} {a : α}
    (qf : Q.Frame) (low : 1056 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wide : s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : (tradeCore Q.d Q.m (Q.p b) (Q.p !b) args >>= f) s = .ok a t) :
    ∃ u, BandBound Q.m (s.readU64 (args + TradeArgs.execPriceOff)) s ∧ bandStop (f ()) u = .ok a t :=
  let ⟨⟨⟩, u, core, rest⟩ := (bind_ok_iff ..).mp run
  ⟨u, tradeCore_zero_limit_band (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p b) (Q.p !b)⟩)
    (OwnerQuad.oriented qf b) ⟨low, high⟩ wide positive core, by simpa only [bandStop] using rest⟩

private theorem netBandTransport {price m args : Ptr} {s t : SvmState}
    (band : BandBound m (t.readU64 (args + TradeArgs.execPriceOff)) t)
    (read : t.readU64 (args + TradeArgs.execPriceOff) = price) (same : BandFields t m = BandFields s m) :
    BandBound m price s := bandTransport same (read ▸ band)

private theorem netPriceRead {price args : Ptr} {s : SvmState} (positive : price ≠ 0)
    (read : s.readU64 (args + TradeArgs.execPriceOff) = price) :
    s.readU64 (args + TradeArgs.execPriceOff) ≠ 0 := read ▸ positive

private theorem netWideRead {wide : UInt8} {args : Ptr} {s : SvmState} (zero : wide = 0)
    (read : s.readU8 (args + TradeArgs.allowWideCloseOff) = wide) :
    s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0 :=
  fun _ => read.trans zero

private theorem netModeRead {mode : UInt8} {args : Ptr} {s : SvmState} (ne : mode ≠ 1)
    (read : s.readU8 (args + TradeArgs.modeOff) = mode) :
    s.readU8 (args + TradeArgs.modeOff) = 1 → s.readU8 (args + TradeArgs.allowWideCloseOff) = 0 :=
  fun one => (ne (read.symm.trans one)).elim

private theorem tradeNettedCore_zero_limit_band {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 3368)
    (wide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s Q.m).markPrice ≤
      (Market.read s Q.m).markPrice.toNat *
        ((Market.read s Q.m).imBps - (Market.read s Q.m).mmBps).toNat / BPS_DEN.toNat := by
  have ⟨vm, vl, vr, low, high⟩ := (⟨qf.pfL.vm, qf.pfL.vp, qf.pfS.vp, room.1, room.2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  unfold tradeNettedCore at run
  svm_symexec run 13 using [ownerLegCloseCap]
  have argsSize : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [argsSize, UInt64.reduceToNat] at halloc hstack
  have argsBelow : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have first := hF₁.spLe
    have second := hF₂.spLe
    omega
  have argsTop := Nat.le_trans argsBelow high
  have prefixHigh := Nat.le_trans hstack.2 high
  svm_symexec +split run using [ownerLegCloseCap, bandCoreStop]
  all_goals
    first
    | exact netBandTransport htradeCore (by svm_frame_close) (by band_close)
    | exact netPriceRead positive (by svm_frame_close)
    | exact netWideRead wide (by svm_frame_close)
    | exact netModeRead (mode := 0) (by decide) (by svm_frame_close)
    | exact netModeRead (mode := 2) (by decide) (by svm_frame_close)
    | exact netModeRead (mode := 3) (by decide) (by svm_frame_close)
    | have zero := UInt64.le_antisymm (UInt64.not_lt.mp hc) UInt64.zero_le
      simp only [zero, UInt64.sub_zero] at hc_1
      exact (hc_1 hreq).elim

inductive MatcherBandTrace (d taker lp ctx : Ptr) : UInt64 → SvmState → Prop where
  | done {i s} (stop : ¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))) : MatcherBandTrace d taker lp ctx i s
  | step {i s next}
      (band : matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
        (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))))
      (core : MatcherCoreExec d taker lp ctx i s next)
      (tail : MatcherBandTrace d taker lp ctx (i + 1) next) : MatcherBandTrace d taker lp ctx i s

theorem matcherBandTrace_visit {d taker lp ctx : Ptr} {initial s : SvmState} {i : UInt64}
    (trace : MatcherBandTrace d taker lp ctx 0 initial)
    (visit : MatcherLoopVisit d taker lp ctx initial i s) : MatcherBandTrace d taker lp ctx i s := by
  induction visit with
  | start => exact trace
  | next _ guard core ih =>
    cases ih with
    | done stop => exact (stop guard).elim
    | step _ actual tail => exact matcherCoreExec_deterministic actual core ▸ tail

theorem matcherBandTrace_band {d taker lp ctx : Ptr} {i : UInt64} {s : SvmState}
    (trace : MatcherBandTrace d taker lp ctx i s) (guard : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) :
    matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
      (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))) :=
  match trace with
  | .done stop => (stop guard).elim
  | .step band _ _ => band

theorem tradeDispatch_band {d m l r args : Ptr} {mode : UInt8} {s t : SvmState}
    (takerLong : Bool) (qf : QuadFrame d m l r) (room : StackRoom s 3368)
    (wide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 0)
    (positive : s.readU64 (args + TradeArgs.execPriceOff) ≠ 0)
    (run : (if mode == 4 then
      tradeNettedCore d m (cond takerLong l r) (cond takerLong r l) args
      else tradeCore d m (cond takerLong l r) (cond takerLong r l) args) s = .ok () t) :
    priceDistance (s.readU64 (args + TradeArgs.execPriceOff)) (Market.read s m).markPrice ≤
      (Market.read s m).markPrice.toNat * ((Market.read s m).imBps - (Market.read s m).mmBps).toNat /
        BPS_DEN.toNat := by
  have oriented : QuadFrame d m (cond takerLong l r) (cond takerLong r l) := takerLong.casesOn qf.swap qf
  let Q : OwnerQuad := ⟨d, m, fun b => cond b (cond takerLong l r) (cond takerLong r l)⟩
  exact (AbstractTradeAndLiqSpecs.ifRun run).elim
    (fun h => tradeNettedCore_zero_limit_band (Q := Q) oriented room wide positive h.2)
    (fun h => tradeCore_zero_limit_band (Q := Q) oriented (room.mono (by decide)) (fun _ => wide) positive h.2)

theorem matcherCoreExec_from_dispatch {d taker lp ctx arr args mkt price qty : Ptr}
    {i : UInt64} {mode : UInt8} {s a next : SvmState}
    (ctxArr : s.readU64 (ctx + 8) = arr) (ctxArgs : s.readU64 (ctx + 32) = args)
    (marketRead : s.readU64 (arr + i * 8) = mkt)
    (modeRead : s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) = mode)
    (priceRead : price = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0))
    (qtyRead : qty = s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8))
    (argsState : a = ((((s.writeU64 (args + 0) (AccountView.keyPtr mkt)).writeU64
      (args + 8) mode.toUInt64).writeU8 (args + 9)
      (if s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) != 0 then 1 else 0)).writeU64
      (args + 16) qty).writeU64 (args + 24) price)
    (run : (if mode == 4 then tradeNettedCore d (AccountView.dataPtr mkt)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) taker lp)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) lp taker) args
      else tradeCore d (AccountView.dataPtr mkt)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) taker lp)
      (cond (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) lp taker) args) a = .ok () next) :
    MatcherCoreExec d taker lp ctx i s next := by
  dsimp only [MatcherCoreExec]
  rw [ctxArr, ctxArgs, marketRead, modeRead, ← priceRead, ← qtyRead]
  rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨mode4, actual⟩ | ⟨mode4, actual⟩
  · refine Or.inl ⟨by simpa only [beq_iff_eq] using mode4, ?_⟩
    rw [argsState] at actual
    simpa only [Bool.cond_eq_ite] using actual
  · refine Or.inr ⟨by simpa only [beq_iff_eq] using mode4, ?_⟩
    rw [argsState] at actual
    simpa only [Bool.cond_eq_ite] using actual

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerMatcherBand."
end Percolator.Verify.AbstractOpenOwnerMatcherBand
