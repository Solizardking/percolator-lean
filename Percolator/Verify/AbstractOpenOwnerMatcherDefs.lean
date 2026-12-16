/-
  Percolator.Verify.AbstractOpenOwnerMatcherDefs — Matcher quote projections,
  directional limit/spread band rules, and concrete matcher-loop execution trace.
-/
import Percolator.Verify.AbstractCoreExactRules
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerMatcherDefs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules

/-- A convenient projection of the actual matcher return buffer. -/
def matcherPrice (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt64 :=
  s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)

def matcherLimit (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt64 :=
  s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10))

def matcherBuy (s : SvmState) (ctx : Ptr) (i : UInt64) : UInt8 :=
  let ix := s.readU64 (ctx + 0)
  let mode := s.readU8 (ix + (2 + i * 18))
  let long := s.readU8 (ix + (2 + i * 18 + 1))
  if (mode != 1 && long != 0) || (mode == 1 && long == 0) then 1 else 0

/-- The directional limit checked by Core, without an invented mark-clamp premise. -/
def MatcherLimitRule (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  0 < (matcherPrice s ctx i).toNat ∧ matcherPrice s ctx i ≤ MAX_PRICE ∧
  (matcherLimit s ctx i ≠ 0 → matcherBuy s ctx i ≠ 0 →
    matcherPrice s ctx i ≤ matcherLimit s ctx i) ∧
  (matcherLimit s ctx i ≠ 0 → matcherBuy s ctx i = 0 →
    matcherLimit s ctx i ≤ matcherPrice s ctx i)

/-- Unconditional limit rule at every successful, visited matcher loop step. -/
theorem matcher_fill_actual_limit
    {d taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (run : settleMatcherOffersLoop d taker lp ctx i s = .ok () post)
    (visited : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) :
    MatcherLimitRule s ctx i := by
  have facts := ((settleMatcherOffersLoop_leg_step run).1 visited).1
  obtain ⟨positive, bounded, _, _, buy, sell⟩ := facts
  exact ⟨positive, bounded, buy, sell⟩

/-- Natural-number distance avoids unsigned subtraction wrapping in band statements. -/
def priceDistance (a b : UInt64) : Nat :=
  if a.toNat ≤ b.toNat then b.toNat - a.toNat else a.toNat - b.toNat

/-- The numeric spread band at the market state used by Core's spread call. -/
def AuthorizedMatcherBand (s : SvmState) (ctx : Ptr) (i : UInt64) (market : Market) : Prop :=
  priceDistance (matcherPrice s ctx i) market.markPrice ≤
    market.markPrice.toNat * (market.imBps - market.mmBps).toNat / BPS_DEN.toNat

/-- Convert the compiled unsigned spread check to a natural-number price-distance bound. -/
theorem clamped_spread_price_band
    {m long short : Ptr} {qty price : UInt64} {s post : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (positive : price ≠ 0)
    (run : applyExecSpread m long short qty price true s = .ok () post) :
    priceDistance price (Market.read s m).markPrice ≤
      (Market.read s m).markPrice.toNat *
        ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat := by
  rcases applyExecSpread_clamp_band m long short qty price s post room run with zero | same | band
  · exact (positive zero).elim
  · simpa only [priceDistance, same, Nat.le_refl, ↓reduceIte, Nat.sub_self] using Nat.zero_le _
  · by_cases above : price > (Market.read s m).markPrice
    · rw [ite_eq_left above, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)] at band
      have lt := UInt64.lt_iff_toNat_lt.mp above
      simpa only [priceDistance, ite_eq_right (by omega : ¬ price.toNat ≤ (Market.read s m).markPrice.toNat)] using band
    · have le : price ≤ (Market.read s m).markPrice := UInt64.le_iff_toNat_le.mpr (by
        have := mt UInt64.lt_iff_toNat_lt.mpr above
        omega)
      rw [ite_eq_right above, UInt64.toNat_sub_of_le _ _ le] at band
      simpa only [priceDistance, ite_eq_left (UInt64.le_iff_toNat_le.mp le)] using band

/-- At an actual zero-limit fill, the compiled spread check implies the band.
The market is read at the spread call, rather than at an unrelated transaction endpoint. -/
theorem matcher_fill_zero_limit_band
    {d taker lp ctx m long short : Ptr} {i qty : UInt64} {s post spreadState : SvmState}
    (run : settleMatcherOffersLoop d taker lp ctx i s = .ok () post)
    (visited : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))
    (room : 8 ≤ spreadState.stackSp.toNat)
    (zero : matcherLimit s ctx i = 0)
    (clamped : matcherLimit s ctx i = 0 → ∃ spreadPost,
      applyExecSpread m long short qty (matcherPrice s ctx i) true spreadState = .ok () spreadPost) :
    MatcherLimitRule s ctx i ∧ AuthorizedMatcherBand s ctx i (Market.read spreadState m) := by
  have limit := matcher_fill_actual_limit run visited
  obtain ⟨_, spreadRun⟩ := clamped zero
  refine ⟨limit, clamped_spread_price_band room ?_ spreadRun⟩
  intro h
  have pos := limit.1
  rw [h] at pos
  exact Nat.lt_irrefl 0 pos

/-- The exact core call at one matcher-loop iteration. -/
def MatcherCoreExec (d taker lp ctx : Ptr) (i : UInt64) (s next : SvmState) : Prop :=
  let argsBuf := s.readU64 (ctx + 32)
  let ixPtr := s.readU64 (ctx + 0)
  let mode := s.readU8 (ixPtr + (2 + i * 18))
  let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
  let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
  let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
  let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
  let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
  let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
    mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
    (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
  (mode = 4 ∧ tradeNettedCore d (AccountView.dataPtr mkt)
     (if takerIsLong != 0 then taker else lp)
     (if takerIsLong != 0 then lp else taker) argsBuf sA = .ok () next) ∨
  (mode ≠ 4 ∧ tradeCore d (AccountView.dataPtr mkt)
     (if takerIsLong != 0 then taker else lp)
     (if takerIsLong != 0 then lp else taker) argsBuf sA = .ok () next)

/-- States reached from the transaction's initial matcher settlement state. -/
inductive MatcherLoopVisit (d taker lp ctx : Ptr) (initial : SvmState) : UInt64 → SvmState → Prop where
  | start : MatcherLoopVisit d taker lp ctx initial 0 initial
  | next {i : UInt64} {s next : SvmState}
      (prior : MatcherLoopVisit d taker lp ctx initial i s)
      (guard : i < MAX_LEGS ∧ i < s.readU64 (ctx + 24))
      (core : MatcherCoreExec d taker lp ctx i s next) :
      MatcherLoopVisit d taker lp ctx initial (i + 1) next

theorem matcherCoreExec_deterministic {d taker lp ctx : Ptr} {i : UInt64}
    {s left right : SvmState} (first : MatcherCoreExec d taker lp ctx i s left)
    (second : MatcherCoreExec d taker lp ctx i s right) : left = right := by
  dsimp only [MatcherCoreExec] at first second
  rcases first with ⟨mode, run⟩ | ⟨mode, run⟩
  all_goals rcases second with ⟨other, run'⟩ | ⟨other, run'⟩
  all_goals first
    | exact (SvmStep.ok.inj (run.symm.trans run')).2
    | exact (mode other).elim
    | exact (other mode).elim

/-- Each prefix retains the actual remaining execution to the transaction's poststate. -/
theorem matcherLoopVisit_run {d taker lp ctx : Ptr} {initial post s : SvmState} {i : UInt64}
    (run : settleMatcherOffersLoop d taker lp ctx 0 initial = .ok () post)
    (visit : MatcherLoopVisit d taker lp ctx initial i s) :
    settleMatcherOffersLoop d taker lp ctx i s = .ok () post := by
  induction visit with
  | start => exact run
  | next prior guard core ih =>
    obtain ⟨_, next, actual, tail⟩ := (settleMatcherOffersLoop_leg_step ih).1 guard
    have same := matcherCoreExec_deterministic actual core
    exact same ▸ tail

/-- Matcher rules tied to a concrete transaction's settlement buffer, count and loop. -/
def ConcreteMatcherFillRules {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 6) (post : SvmState) : Prop :=
  ∃ (settlePre : SvmState) (ctx : Ptr) (k : UInt64),
    k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧ (1 ≤ k.toNat ∧ k.toNat ≤ 8) ∧
    MemStackOr b.sPre settlePre (b.inDirtySlots [5]) ∧
    settlePre.readU64 (ctx + 0) = afterAccsPtr ACC_MEM_LO b.specs + 8 ∧
    settlePre.readU64 (ctx + 16) = b.dataPtr 5 ∧ settlePre.readU64 (ctx + 24) = k ∧
    (∀ j : Nat, j < k.toNat →
      settlePre.readU64 (settlePre.readU64 (ctx + 8) + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)) ∧
    settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre = .ok () post ∧
    ∀ (i : UInt64) (s : SvmState),
      MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
      i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
      MatcherLimitRule s ctx i ∧
      (matcherLimit s ctx i = 0 → AuthorizedMatcherBand s ctx i
        (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8))))) ∧
      MatcherLoopStep (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx i s post

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerMatcherDefs."
end Percolator.Verify.AbstractOpenOwnerMatcherDefs
