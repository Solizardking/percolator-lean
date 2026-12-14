/-
  Percolator.Verify.TypedLiqMultiLegExists
  Closes Issue #103: constructive multi-leg liquidation existence directly tied to Core's own
  portfolio equity < maintenance margin computation (`equity < totalMm` across all 8 leg slots).
-/
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqMode1Chain
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedCoreExactRules
import LeanSVM.Verify.WitnessAuto

namespace Percolator.Verify.TypedLiqMultiLegExists

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto

/-! ### 1. Exact Core Portfolio Margin, Equity, & Maintenance-Breach Trigger -/

/-- A leg slot holds an active open position with strictly positive raw basis. -/
def legIsOpen (l : Leg) : Bool :=
  l.active != 0 && l.side != SIDE_FLAT && decide (0 < l.rawBasis.toNat)

/-- Number of active open leg slots (`0..7`) on a portfolio account. -/
def activeLegCount (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0).sum

/-- Total pending positive PnL across all 8 leg slots (`0..7`). -/
def sumPosPnl (s : SvmState) (p : Ptr) : Nat :=
  legSum Leg.posPnl s p

/-- Exact Core portfolio margin coherence across all 8 leg slots (`0..7`):
`totalLockedMm`, `totalMm`, and `totalIm` equal the sums of the 8 legs' fields,
and inactive, flat, or zero-basis legs carry zero locked and cached margins. -/
structure PortfolioMarginCoherent (s : SvmState) (p : Ptr) : Prop where
  lockExact : PflMmExactRead s p
  mmExact : (PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p
  imExact : (PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p
  inactiveZero : ∀ j : UInt64, j.toNat < 8 →
    let l := Leg.read s (legPtrAt p j)
    l.active = 0 ∨ l.side = SIDE_FLAT ∨ l.rawBasis = 0 →
    l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0

/-- Portfolio equity as Core aggregates collateral and pending leg PnL:
`capital + totalLockedMm + sumPosPnl`. -/
def portfolioEquityNat (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
    sumPosPnl s p

/-- Portfolio maintenance margin requirement summed across all active legs (`totalMm`). -/
def portfolioMmNat (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).totalMm.toNat

/-- Saturating mark-to-market loss computed by `Core.Kernels.settleAndRefreshLeg`
for leg `L` against live market `M`. -/
def legLossNat (L : Leg) (M : Market) : Nat :=
  if kSideOf L M < L.entryK then
    min (2 ^ 64 - 1) ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  else 0

/-- Portfolio equity net of leg `i`'s unsettled mark-to-market loss against `M`. -/
def portfolioEquityWithLossInt (s : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Int :=
  (portfolioEquityNat s p : Int) - (legLossNat (Leg.read s (legPtrAt p i)) M : Int)

/-- Exact maintenance-breach check executed by `Core.TradeAndLiqOps.handleLiquidate`
after `settleAndRefreshLeg` and `checkAllLegsFreshLoop`. -/
def coreIsLiquidatableCheck (freeCap legLock posPnl legMm shortfall : UInt64) : SolanaM Unit := do
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy

private theorem list_sum_map_le_of_all_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem exists_lt_of_sum_lt {α : Type} (l : List α) (f g : α → Nat)
    (h : (l.map f).sum < (l.map g).sum) : ∃ x ∈ l, f x < g x :=
  Classical.byContradiction fun hnone =>
    Nat.not_lt_of_ge (list_sum_map_le_of_all_le l g f fun x hx =>
      Nat.le_of_not_lt fun hlt => hnone ⟨x, hx, hlt⟩) h

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_split_mem (l : List Nat) (nd : l.Nodup) (f : Nat → Nat)
    {k : Nat} (hk : k ∈ l) :
    (l.map f).sum = f k + ((l.erase k).map f).sum := by
  induction l with
  | nil => cases hk
  | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | ht
    · simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have ne : a ≠ k := fun h => (List.nodup_cons.mp nd).1 (h ▸ ht)
      simp only [List.erase_cons_tail, beq_iff_eq, ne, not_false_eq_true, List.map_cons, List.sum_cons]
      have hrec := ih (List.nodup_cons.mp nd).2 ht
      omega

theorem activeLegCount_le_8 (s : SvmState) (p : Ptr) : activeLegCount s p ≤ 8 := by
  have hle := list_sum_map_le_of_all_le (List.range 8)
    (fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0) (fun _ => 1)
    fun _ _ => by
      split
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1
  exact Nat.le_trans hle (by decide)

theorem activeLegCount_pos_of_open {s : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8) (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true) :
    1 ≤ activeLegCount s p := by
  have hsp := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0)
    (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat, hopen, ↓reduceIte] at hsp
  unfold activeLegCount
  omega

theorem legIsOpen_iff_parts (l : Leg) :
    legIsOpen l = true ↔ l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat := by
  simp only [legIsOpen, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, and_assoc]

theorem legIsOpen_of_pos_cachedMm {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i : UInt64} (hi : i.toNat < 8)
    (hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true :=
  Classical.byContradiction fun hnot => by
    have hdisj : (Leg.read s (legPtrAt p i)).active = 0 ∨
        (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨
        (Leg.read s (legPtrAt p i)).rawBasis = 0 :=
      Classical.byContradiction fun h => hnot <| (legIsOpen_iff_parts _).mpr
        ⟨fun ha => h (Or.inl ha), fun hs => h (Or.inr (Or.inl hs)),
         UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr fun hr => h (Or.inr (Or.inr hr)))⟩
    have hz := (coh.inactiveZero i hi hdisj).2.1
    rw [hz] at hpos
    exact Nat.lt_irrefl 0 hpos

private theorem portfolioEquity_eq_cap_add_sum {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) :
    portfolioEquityNat s p = (PortfolioHeader.read s p).capital.toNat +
      ((List.range 8).map fun j =>
        (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
        (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat).sum := by
  unfold portfolioEquityNat sumPosPnl Specs.legSum
  rw [coh.lockExact, Nat.add_assoc, list_sum_map_add]
  rfl

/-- Under exact portfolio margin coherence and zero free capital, any portfolio-level maintenance
breach (`equity < totalMm` across all 8 legs) guarantees the existence of an active open leg `i`
whose isolated locked margin plus pending PnL is strictly below its maintenance requirement. -/
theorem portfolio_breach_implies_underwater_leg {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  have hsum : ((List.range 8).map fun j =>
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat).sum <
      ((List.range 8).map fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat).sum := by
    rw [portfolioEquity_eq_cap_add_sum coh, hcap, UInt64.toNat_zero, Nat.zero_add,
      portfolioMmNat, coh.mmExact] at hbreach
    exact hbreach
  obtain ⟨j, hjMem, hlt⟩ := exists_lt_of_sum_lt (List.range 8) _ _ hsum
  have hi8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 (List.mem_range.mp hjMem)
  have hpos : 0 < (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat := by omega
  refine ⟨UInt64.ofNat j, hi8, legIsOpen_of_pos_cachedMm coh hi8 hpos, hpos, ?_⟩
  rw [hcap, UInt64.toNat_zero, Nat.zero_add]
  exact hlt

/-- When sibling legs `j ≠ i` cover their own cached maintenance margins, a portfolio-level
maintenance breach (`equity < totalMm` across all 8 legs, even with `capital > 0` and
`lockedMm > 0`) implies target leg `i` is strictly underwater on its own check. -/
theorem target_breach_of_portfolio_equity_lt_mm {s : SvmState} {p : Ptr} {i : UInt64}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j =>
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hsumL := list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi)
  have hsumR := list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have hSibLe : (((List.range 8).erase i.toNat).map g).sum ≤
      (((List.range 8).erase i.toNat).map f).sum :=
    list_sum_map_le_of_all_le _ _ _ fun j hj =>
      let hj8 := List.mem_range.mp (List.mem_of_mem_erase hj)
      hsib (UInt64.ofNat j) (Specs.ofNat_lt8 hj8) (Specs.ofNat_ne hj8 fun e =>
        List.Nodup.not_mem_erase List.nodup_range (e ▸ hj))
  rw [portfolioEquity_eq_cap_add_sum coh, show portfolioMmNat s p = ((List.range 8).map g).sum from coh.mmExact,
    hsumL, hsumR] at hbreach
  have hlt : (PortfolioHeader.read s p).capital.toNat + f i.toNat < g i.toNat := by omega
  simp only [f, g, UInt64.ofNat_toNat] at hlt
  exact ⟨legIsOpen_of_pos_cachedMm coh hi (by omega), by omega, by omega⟩

/-- Core's exact liquidatability check in `Core.TradeAndLiqOps.handleLiquidate` evaluates to
`.ok () s` whenever `0 < shortfall` or `freeCap + legLock + posPnl < legMm`. -/
theorem core_isLiquidatable_check_true (freeCap legLock posPnl legMm shortfall : UInt64) (s : SvmState)
    (hfit : freeCap.toNat + legLock.toNat + posPnl.toNat < 2 ^ 64)
    (hbreach : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) :
    coreIsLiquidatableCheck freeCap legLock posPnl legMm shortfall s = .ok () s := by
  unfold coreIsLiquidatableCheck
  have h12 : (freeCap + legLock).toNat = freeCap.toNat + legLock.toNat := u64_add_toNat_noWrap (by omega)
  have h123 : (freeCap + legLock + posPnl).toNat = freeCap.toNat + legLock.toNat + posPnl.toNat :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h12])
  refine bind_step (checkedAdd64_succeeds freeCap legLock s (by omega))
    (bind_step (checkedAdd64_succeeds _ posPnl s (by omega)) (guard ?_))
  simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, h123]
  exact hbreach

/-- Direct link between Core's portfolio-level `equity < totalMm` (summed across all 8 legs)
and Core's `coreIsLiquidatableCheck` in `TradeAndLiqOps.handleLiquidate`. -/
theorem core_isLiquidatable_of_portfolio_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hfit : ∀ j : UInt64, j.toNat < 8 →
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat +
        (Leg.read s (legPtrAt p j)).posPnl.toNat < 2 ^ 64)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) (shortfall : UInt64) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      coreIsLiquidatableCheck (PortfolioHeader.read s p).capital
        (Leg.read s (legPtrAt p i)).lockedMm (Leg.read s (legPtrAt p i)).posPnl
        (Leg.read s (legPtrAt p i)).cachedMm shortfall s = .ok () s := by
  obtain ⟨i, hi, hopen, -, hlt⟩ := portfolio_breach_implies_underwater_leg coh hcap hbreach
  exact ⟨i, hi, hopen, core_isLiquidatable_check_true _ _ _ _ shortfall s (hfit i hi) (Or.inr hlt)⟩

/-! ### 2. Multi-Leg Freshness Loop (`checkAllLegsFreshLoop`) Across All 8 Slots (`0..7`) -/

private theorem verifyLegMktFresh_stepFrame {p lp ctx slot : Ptr} {s t : SvmState}
    (hSp : StackRoom s 24) (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s t := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at hok
  svm_symexec +split hok using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
    TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
    Specs.ceilSat_frame]
  all_goals
    subst_vars
    first
    | exact by svm_step_compose
    | exact AccountFrameAuto.StepFrame.refl _ _ _

/-- Any successful `verifyLegMktFresh` call preserves all stack cells at or above `s.stackSp`
and all account memory (`Below s t (fun _ => False)`). -/
theorem verifyLegMktFresh_belowSp {p lp ctx slot : Ptr} {s t : SvmState}
    (hSp : StackRoom s 24) (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) :
    Below s t (fun _ => False) := by
  have sf := verifyLegMktFresh_stepFrame hSp hok
  exact ⟨sf.mem, sf.spLe⟩

/-- Generalized `freshSetup_reads` reading all six stack-allocated `freshSetup` cells. -/
theorem freshSetup_reads_gen (mkt pid trail count : Ptr) (t : SvmState) (room : StackRoom t 208) :
    let a := freshSetupState mkt pid trail count t
    a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (a.stackSp + 24) = trail ∧
    a.readU64 (a.stackSp + 32) = count ∧ a.readU64 (t.stackSp - 8) = mkt := by
  let arr := t.stackSp - 8
  let ctx := arr - 40
  have lo := room.1
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : arr.toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : ctx.toNat = arr.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have disj (s : SvmState) (v x y : UInt64) (hx : x.toNat ≤ 32) (hy : y.toNat ≤ 40)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    have ox := off x (by omega)
    have oy := off y hy
    apply readU64_writeU64_disjoint_span
    · omega
    · omega
    · change (ctx + x).toNat + 8 ≤ (ctx + y).toNat ∨ (ctx + y).toNat + 8 ≤ (ctx + x).toNat
      omega
  have o40 := off 40 (by decide)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by omega)
  let b := { ({ t with stackSp := arr }).writeU64 arr mkt with stackSp := ctx }
  let a := ((((b.writeU64 ctx pid).writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64
    (ctx + 24) trail).writeU64 (ctx + 32) count
  dsimp only
  rw [show (freshSetupState mkt pid trail count t).stackSp = ctx by
    simp only [freshSetupState, writeU64_stackSp, ctx, arr]]
  change a.readU64 ctx = pid ∧ a.readU64 (ctx + 8) = arr ∧ a.readU64 (ctx + 16) = 1 ∧
    a.readU64 (ctx + 24) = trail ∧ a.readU64 (ctx + 32) = count ∧ a.readU64 arr = mkt
  have rz (s : SvmState) (v x : UInt64) (hx : x.toNat ≤ 32) (ne : 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 ctx = s.readU64 ctx := by
    simpa only [u64_add_0] using disj s v x 0 hx (by decide) (Or.inr ne)
  have sz (s : SvmState) (v y : UInt64) (hy : y.toNat ≤ 40) (ne : 8 ≤ y.toNat) :
      (s.writeU64 ctx v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj s v 0 y (by decide) hy (Or.inl ne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [a]
  · rw [rz _ _ 32 (by decide) (by decide), rz _ _ 24 (by decide) (by decide),
      rz _ _ 16 (by decide) (by decide), rz _ _ 8 (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [disj _ _ 32 8 (by decide) (by decide) (by decide), disj _ _ 24 8 (by decide) (by decide) (by decide),
      disj _ _ 16 8 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [disj _ _ 32 16 (by decide) (by decide) (by decide), disj _ _ 24 16 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [disj _ _ 32 24 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · rw [arrEq, disj _ _ 32 40 (by decide) (by decide) (by decide),
      disj _ _ 24 40 (by decide) (by decide) (by decide), disj _ _ 16 40 (by decide) (by decide) (by decide),
      disj _ _ 8 40 (by decide) (by decide) (by decide), sz _ _ 40 (by decide) (by decide), ← arrEq]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem freshSetup_below_reads {mkt pid trail count : Ptr} {t u : SvmState}
    (room : StackRoom t 208) (hb : Below (freshSetupState mkt pid trail count t) u (fun _ => False)) :
    let a := freshSetupState mkt pid trail count t
    u.readU64 a.stackSp = pid ∧ u.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    u.readU64 (a.stackSp + 16) = 1 ∧ u.readU64 (a.stackSp + 24) = trail ∧
    u.readU64 (a.stackSp + 32) = count ∧ u.readU64 (t.stackSp - 8) = mkt ∧
    MemStackOr a u (fun _ => False) := by
  let a := freshSetupState mkt pid trail count t
  have hb' : Below a u (fun _ => False) := hb
  have hsp : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
  have r1 : 208 ≤ t.stackSp.toNat := room.1
  have r2 : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
  have hSm : STACK_MEM_HI.toNat = 12884901888 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h8 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have h40 : a.stackSp.toNat = (t.stackSp - 8).toNat - 40 := hsp ▸ u64_sub_toNat_noWrap (by omega)
  have nq : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat → ¬ (fun _ : Ptr => False) x := fun _ _ hf => hf
  have cell (o : UInt64) (ho : o.toNat + 8 ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
    have had : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cell_eq hb' (by omega) (by omega) nq
  obtain ⟨r0, r8, r16, r24, r32, rh⟩ := freshSetup_reads_gen mkt pid trail count t room
  refine ⟨?_, (cell 8 (by decide)).trans r8, (cell 16 (by decide)).trans r16,
    (cell 24 (by decide)).trans r24, (cell 32 (by decide)).trans r32,
    (cell_eq hb' (by omega) (by omega) nq).trans rh,
    MemBelowSpOr.to_memStackOr (s := a) hb'.1 (by omega)⟩
  simpa only [u64_add_0] using (cell 0 (by decide)).trans (by simpa only [u64_add_0] using r0)

private theorem memStackOr_readPubkey {s t : SvmState} {W : Ptr → Prop} (hfr : MemStackOr s t W)
    {p : Ptr} (hv : SpanValid p 32) (hd : ∀ x, inSpan p 32 x → ¬ W x) :
    readPubkey t p = readPubkey s p := by
  simpa only [u64_add_0] using hfr.readPubkey_outside hv (off := 0) (by decide)
    fun x hx => hd x (by rwa [u64_add_0] at hx)

private theorem memStackOr_readU64 {s t : SvmState} {W : Ptr → Prop} (hfr : MemStackOr s t W)
    {p : Ptr} (hv : SpanValid p 8) (hd : ∀ x, inSpan p 8 x → ¬ W x) :
    t.readU64 p = s.readU64 p := by
  simpa only [u64_add_0] using hfr.readU64_outside hv (off := 0) (by decide)
    fun x hx => hd x (by rwa [u64_add_0] at hx)

private theorem findMktInArrLoop_one_eq (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt) (heq : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok mkt s := by
  rw [findMktInArrLoop, dite_eq_left (by decide)]
  have hld : loadU64 arr (0 * 8) s = .ok mkt s := by
    simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x s) hhead
  exact bind_step hld (bind_step (fwd_pubkeyEq_true _ _ s heq).run rfl)

private theorem findMktInArrLoop_one_ne (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt) (hne : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok 0 s := by
  rw [findMktInArrLoop, dite_eq_left (by decide)]
  have hld : loadU64 arr (0 * 8) s = .ok mkt s := by
    simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x s) hhead
  refine bind_step hld (bind_step ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_false hne).symm, rfl⟩) ?_)
  simp only [Bool.false_eq_true, ↓reduceIte, UInt64.zero_add]
  rw [findMktInArrLoop, dite_eq_right (by decide)]
  rfl

/-- Trailing account cursors stay above `STACK_MEM_HI`, do not wrap `UInt64`, and have headers
disjoint from `Wall`. -/
def TrailCursorsSafe (s : SvmState) (Wall : Ptr → Prop) : Ptr → Nat → Prop
  | _, 0 => True
  | cur, r + 1 =>
    STACK_MEM_HI.toNat ≤ cur.toNat ∧ cur.toNat + 88 ≤ 2 ^ 64 ∧
    (∀ x, inSpan cur 88 x → ¬ Wall x) ∧
    ∃ nxt, AccountView.nextCursor cur s = .ok nxt s ∧ TrailCursorsSafe s Wall nxt r

theorem nextCursor_congr {s t : SvmState} {Wall : Ptr → Prop}
    (hfr : MemStackOr s t Wall) {cur nxt : Ptr}
    (hlo : STACK_MEM_HI.toNat ≤ cur.toNat) (hnw : cur.toNat + 88 ≤ 2 ^ 64)
    (hdisj : ∀ x, inSpan cur 88 x → ¬ Wall x)
    (hrun : AccountView.nextCursor cur s = .ok nxt s) :
    AccountView.nextCursor cur t = .ok nxt t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hmem : ∀ x, inSpan cur 88 x → t.mem x = s.mem x := fun x hx =>
    hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans hlo hx.1)) (hdisj x hx))
  have hb0 : t.mem cur = s.mem cur := hmem cur ⟨Nat.le_refl _, by omega⟩
  have h80 : t.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    have hdl : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hmem x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  unfold AccountView.nextCursor at hrun ⊢
  obtain ⟨_, _, hr0, hrest⟩ := (bind_ok_iff ..).mp hrun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj ((rfl : rawLoadU8 cur s = .ok (s.readU8 cur) s).symm.trans hr0)
  refine bind_step (congrArg (fun b => SvmStep.ok b t) hb0 : rawLoadU8 cur t = .ok (s.readU8 cur) t) ?_
  by_cases hd : (s.readU8 cur == ABI.nonDupMarker) = true
  · simp only [hd, ↓reduceIte] at hrest ⊢
    obtain ⟨_, _, hr1, hret⟩ := (bind_ok_iff ..).mp hrest
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj ((rfl : rawLoadU64 _ s = .ok (s.readU64 _) s).symm.trans hr1)
    exact bind_step (congrArg (fun v => SvmStep.ok v t) h80 : rawLoadU64 _ t = .ok (s.readU64 _) t)
      (congrArg (fun v => SvmStep.ok v t) ((pure_ok_iff ..).mp hret).1.symm)
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
    exact congrArg (fun v => SvmStep.ok v t) ((pure_ok_iff ..).mp hrest).1.symm

private theorem findMktInTrailLoop_congr {s t : SvmState} {Wall : Ptr → Prop}
    (hfr : MemStackOr s t Wall) (cur lpKey m : Ptr) (rem : UInt64)
    (hsafe : TrailCursorsSafe s Wall cur rem.toNat)
    (hlpLo : STACK_MEM_HI.toNat ≤ lpKey.toNat) (hlpNW : lpKey.toNat + 32 ≤ 2 ^ 64)
    (hlpDisj : ∀ x, inSpan lpKey 32 x → ¬ Wall x)
    (hrun : findMktInTrailLoop cur lpKey rem s = .ok m s) :
    findMktInTrailLoop cur lpKey rem t = .ok m t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  induction hn : rem.toNat generalizing cur rem with
  | zero =>
    have hrem : ¬ rem > 0 := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    rw [findMktInTrailLoop, dite_eq_right hrem] at hrun ⊢
    exact ((pure_ok_iff ..).mp hrun).1 ▸ rfl
  | succ r ih =>
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hsub : (rem - 1).toNat = r := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    rw [hn] at hsafe
    obtain ⟨hlo, hnw, hdisj, nxt, hnxt, hsafeNxt⟩ := hsafe
    have hmemCur : t.mem cur = s.mem cur :=
      hfr cur (not_or_intro (Nat.not_lt.mpr hlo) (hdisj cur ⟨Nat.le_refl _, by omega⟩))
    have hkeyCur : readPubkey t (AccountView.keyPtr cur) = readPubkey s (AccountView.keyPtr cur) := by
      have hk8 : (AccountView.keyPtr cur).toNat = cur.toNat + 8 := u64_add_toNat_noWrap (by
        change cur.toNat + 8 < 2 ^ 64
        omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1))
          (hdisj x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩))
    have hkeyLp : readPubkey t lpKey = readPubkey s lpKey :=
      readPubkey_eq_of_memEqRange hlpNW fun x hx =>
        hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans hlpLo hx.1)) (hlpDisj x hx))
    have hnxtT := nextCursor_congr hfr hlo hnw hdisj hnxt
    rw [findMktInTrailLoop, dite_eq_left hpos] at hrun ⊢
    obtain ⟨_, _, hr0, hrest⟩ := (bind_ok_iff ..).mp hrun
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj ((rfl : rawLoadU8 cur s = .ok (s.readU8 cur) s).symm.trans hr0)
    refine bind_step (congrArg (fun b => SvmStep.ok b t) hmemCur : rawLoadU8 cur t = .ok (s.readU8 cur) t) ?_
    by_cases hd : (s.readU8 cur == ABI.nonDupMarker) = true
    · simp only [hd, ↓reduceIte] at hrest ⊢
      obtain ⟨_, _, hpeq, hrest2⟩ := (bind_ok_iff ..).mp hrest
      by_cases hpeqB : readPubkey s (AccountView.keyPtr cur) = readPubkey s lpKey
      · obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj
          (((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hpeqB).symm, rfl⟩).symm.trans hpeq)
        simp only [↓reduceIte] at hrest2 ⊢
        exact bind_step ((pubkeyEq_ok_iff ..).mpr
          ⟨(decide_eq_true (hkeyCur.trans (hpeqB.trans hkeyLp.symm))).symm, rfl⟩)
          (((pure_ok_iff ..).mp hrest2).1 ▸ rfl)
      · obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj
          (((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hpeqB).symm, rfl⟩).symm.trans hpeq)
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest2 ⊢
        obtain ⟨_, _, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrest2
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hnxt.symm.trans hnxt')
        refine bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false fun e =>
          hpeqB (hkeyCur.symm.trans (e.trans hkeyLp))).symm, rfl⟩) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      obtain ⟨_, _, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrest
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hnxt.symm.trans hnxt')
      exact bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub)

theorem legPtrAt_disj_op17Wall {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i) {x : Ptr}
    (hx : inSpan (legPtrAt p j) Leg.size x) : ¬ Op17Wall d m p (legPtrAt p i) x := by
  intro hw
  rcases hw with hd | hm | hh | hl
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hd (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hm (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)
  · have := legPtrAt_toNat pf hj
    change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 144 at hh
    change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104 at hx
    omega
  · have := legPtrAt_toNat pf hi
    have := legPtrAt_toNat pf hj
    have : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    change (legPtrAt p i).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p i).toNat + 104 at hl
    change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104 at hx
    omega

/-- Market resolution & liveness data for an active open sibling leg `j ≠ i` on a multi-leg
portfolio. Covers sibling legs on the target market `mkt` as well as sibling legs on separate
markets supplied in trailing accounts (`trailStart, trailCnt`). -/
structure SiblingMarketAt (d m p : Ptr) (mkt : AccountView) (pid slot trailStart trailCnt : UInt64)
    (i j : UInt64) (s : SvmState) where
  mkt_j : AccountView
  nz : mkt_j ≠ 0
  route : (mkt_j = mkt ∧ readPubkey s (AccountView.keyPtr mkt) =
      readPubkey s (legPtrAt p j + Leg.marketOff)) ∨
    (mkt_j ≠ mkt ∧ readPubkey s (AccountView.keyPtr mkt) ≠
      readPubkey s (legPtrAt p j + Leg.marketOff) ∧ 0 < trailCnt.toNat ∧
      findMktInTrailLoop trailStart (legPtrAt p j + Leg.marketOff) trailCnt s = .ok mkt_j s ∧
      TrailCursorsSafe s (Op17Wall d m p (legPtrAt p i)) trailStart trailCnt.toNat ∧
      ∀ x, (inSpan (AccountView.dataPtr mkt_j) Market.size x ∨
        inSpan (AccountView.keyPtr mkt_j) 32 x ∨
        inSpan (AccountView.ownerPtr mkt_j) 32 x ∨
        inSpan (mkt_j + ABI.accDataLenOffset) 8 x) →
        ¬ Op17Wall d m p (legPtrAt p i) x)
  mktValid : SpanValid (AccountView.dataPtr mkt_j) Market.size
  keyValid : SpanValid (AccountView.keyPtr mkt_j) 32
  ownValid : SpanValid (AccountView.ownerPtr mkt_j) 32
  lenValid : SpanValid (mkt_j + ABI.accDataLenOffset) 8
  stamp : (Leg.read s (legPtrAt p j)).lastRefreshSlot = slot
  facts : LiveMarketFacts p (legPtrAt p j) mkt_j pid slot s
  cachedImEq : (Leg.read s (legPtrAt p j)).cachedIm.toNat =
    newMarginNat (Leg.read s (legPtrAt p j)) (Market.read s (AccountView.dataPtr mkt_j))
      (Market.read s (AccountView.dataPtr mkt_j)).imBps

/-- Any `SiblingMarketAt` from entry `sIn` remains valid and yields a `SuppliedLiveLeg` at `u`
whenever `u` differs from `sIn` by an `Op17Wall` mutation on `(d, m, p, leg_i)` followed by
`freshSetup` and pure-stack checks (`Below a u (fun _ => False)`). -/
theorem sibling_supplied_at {d m p : Ptr} (pf : PFrame d m p) {mkt : AccountView}
    {pid slot trailStart trailCnt i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {sIn t u : SvmState} (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i)))
    (hb : Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False))
    (roomT : StackRoom t 208)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (mktFactsPost : hsib.mkt_j = mkt →
      LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (tImFit : hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      let Hu := PortfolioHeader.read u p
      (if Hu.totalMm ≥ Lj.cachedMm then Hu.totalMm - Lj.cachedMm else 0).toNat +
        newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if Hu.totalIm ≥ Lj.cachedIm then Hu.totalIm - Lj.cachedIm else 0).toNat +
        newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ Hu.totalLockedMm.toNat ∧
      Hu.capital.toNat + Hu.totalLockedMm.toNat < 2 ^ 64) :
    Nonempty (SuppliedLiveLeg p (legPtrAt p j)
      (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u) ∧
    (Leg.read u (legPtrAt p j)).lastRefreshSlot = slot := by
  let a := freshSetupState mkt pid trailStart trailCnt t
  have aeq : freshSetupState mkt pid trailStart trailCnt t = a := rfl
  obtain ⟨-, -, -, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  rw [aeq] at amem
  obtain ⟨u0, u8, u16, u24, u32, uhead, hbelowMem⟩ := freshSetup_below_reads roomT hb
  rw [aeq] at u0 u8 u16 u24 u32 hbelowMem
  have wallAll : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)) :=
    (wT.trans_same (amem.weaken fun _ => False.elim)).trans_same (hbelowMem.weaken fun _ hf => hf.elim)
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wallAll fun _ hx => legPtrAt_disj_op17Wall pf hi hj hne hx
  have hvl := (pf.leg hj).vl
  have h104 : Leg.size.toNat = 104 := rfl
  have hmo : Leg.marketOff.toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hvl1 := hvl.1
  have hvl2 := hvl.2
  have hno : (legPtrAt p j + Leg.marketOff).toNat = (legPtrAt p j).toNat + 16 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [hmo])
  have hLegKeyValid : SpanValid (legPtrAt p j + Leg.marketOff) 32 := ⟨by omega, by omega⟩
  have hLegKeyDisj : ∀ x, inSpan (legPtrAt p j + Leg.marketOff) 32 x →
      ¬ Op17Wall d m p (legPtrAt p i) x := fun x hx =>
    legPtrAt_disj_op17Wall pf hi hj hne ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have hLegKeyEq : readPubkey u (legPtrAt p j + Leg.marketOff) = readPubkey sIn (legPtrAt p j + Leg.marketOff) :=
    congrArg Leg.market hLegU
  have hmktKeyU : readPubkey u (AccountView.keyPtr mkt) = readPubkey sIn (AccountView.keyPtr mkt) :=
    memStackOr_readPubkey wallAll mktHdrValid.1 fun _ hx => mktHdr _ (Or.inl hx)
  refine ⟨?_, (congrArg Leg.lastRefreshSlot hLegU).trans hsib.stamp⟩
  rcases hsib.route with ⟨hmEq, hkeySame⟩ | ⟨hneM, hkeyDiff, hcntPos, htrail, htrailSafe, htrailDisj⟩
  · refine ⟨⟨mkt, mkt, ?_, Or.inl ⟨hmEq ▸ hsib.nz, rfl⟩, hmEq ▸ hsib.nz, ?_⟩⟩
    · rw [aeq, u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_eq _ _ mkt u uhead (hmktKeyU.trans (hkeySame.trans hLegKeyEq.symm))
    · rw [aeq, u0]
      exact mktFactsPost hmEq
  · have hMktJU : Market.read u (AccountView.dataPtr hsib.mkt_j) = Market.read sIn (AccountView.dataPtr hsib.mkt_j) :=
      Market.read_eq_of_memStackOr hsib.mktValid wallAll fun _ hx => htrailDisj _ (Or.inl hx)
    have hOwnU := memStackOr_readPubkey wallAll hsib.ownValid fun _ hx => htrailDisj _ (Or.inr (Or.inr (Or.inl hx)))
    have hPidU := memStackOr_readPubkey wallAll mktHdrValid.2.2.2 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inr hx)))
    have hLenU := memStackOr_readU64 wallAll hsib.lenValid fun _ hx => htrailDisj _ (Or.inr (Or.inr (Or.inr hx)))
    refine ⟨⟨hsib.mkt_j, 0, ?_, Or.inr ⟨rfl, ?_, ?_⟩, hsib.nz, ?_⟩⟩
    · rw [aeq, u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_ne _ _ mkt u uhead fun e => hkeyDiff (hmktKeyU.symm.trans (e.trans hLegKeyEq))
    · rw [aeq, u32]
      exact UInt64.lt_iff_toNat_lt.mpr hcntPos
    · rw [aeq, u24, u32]
      exact findMktInTrailLoop_congr wallAll trailStart _ hsib.mkt_j trailCnt htrailSafe
        hLegKeyValid.1 (Nat.le_of_lt hLegKeyValid.2) hLegKeyDisj htrail
    · rw [aeq, u0]
      obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
      obtain ⟨f1, f2, f3, f4⟩ := tImFit hneM
      exact ⟨vl, hOwnU.trans (own.trans hPidU.symm), hLenU.trans sz, hMktJU ▸ magic, hLegU ▸ os,
        hLegU ▸ pos, hLegU ▸ bk, hLegU ▸ hMktJU ▸ entry, hMktJU ▸ oracle, hMktJU ▸ hLegU ▸ post,
        hLegU ▸ hMktJU ▸ mm, hLegU ▸ hMktJU ▸ ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1,
          fits.2.2.2.2.1, f1, f2, f3, f4⟩⟩

/-- Multi-leg freshness scan over ALL 8 leg slots (`0..7`), succeeding for any valid mix of
active open target/sibling legs on `mkt` and trailing markets while preserving `Ctx`, `Below`,
and stack headroom. -/
theorem checkAllLegsFreshLoop_multiLeg_exists {d m p : Ptr} (pf : PFrame d m p)
    {mkt : AccountView} {pid slot trailStart trailCnt i : UInt64} (hi : i.toNat < 8)
    {s0 sIn t : SvmState} {D : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (ct : Ctx s0 t d m p (legPtrAt p i) D M' H' L')
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i)))
    {rem : Nat} (roomT : StackRoom t (256 + rem))
    (targetStamp : L'.lastRefreshSlot = slot)
    (targetSupplied : ∀ u, Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p i)
        (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u))
    (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      let lj := Leg.read sIn (legPtrAt p j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (sibSameMkt : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn),
      hsib.mkt_j = mkt → ∀ u,
      Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (sibTrailFit : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn),
      hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat +
        newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat +
        newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32) :
    let a := freshSetupState mkt pid trailStart trailCnt t
    ∃ b, checkAllLegsFreshLoop p a.stackSp slot 0 false a = .ok () b ∧
      Ctx s0 b d m p (legPtrAt p i) D M' H' L' ∧ Below a b (fun _ => False) ∧
      StackRoom b rem := by
  let a := freshSetupState mkt pid trailStart trailCnt t
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  have aroom : StackRoom a (208 + rem) := StackStep.room_after (roomT.mono (by omega)) ast
  let P (n : Nat) (u : SvmState) : Prop :=
    Ctx s0 u d m p (legPtrAt p i) D M' H' L' ∧ Below a u (fun _ => False) ∧
    StackRoom u (208 + rem - n * 24)
  have sibLegEq {j : UInt64} {u : SvmState} (hj : j.toNat < 8) (jne : j ≠ i) (hu : P j.toNat u) :
      Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl
      ((wT.trans_same (amem.weaken fun _ => False.elim)).trans_same
        ((MemBelowSpOr.to_memStackOr hu.2.1.1 aroom.2).weaken fun _ hf => hf.elim))
      fun _ hx => legPtrAt_disj_op17Wall pf hi hj jne hx
  obtain ⟨b, run, post⟩ := checkAllLegsFreshLoop_live_exists p a.stackSp slot 0 a P
    ⟨ct.stackOnly (pf.leg hi) (amem.weaken fun _ => False.elim), ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩,
      by simpa only [UInt64.toNat_zero, Nat.zero_mul, Nat.sub_zero] using aroom⟩ nz
    (fun _ _ _ _ hu => ⟨hu.1, hu.2.1, hu.2.2.mono (by omega)⟩)
    (fun _ _ _ hj hu => hu.2.2.mono (by omega))
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · exact jeq ▸ hu.1.rl ▸ targetStamp
      · have hLegU := sibLegEq hj jeq hu
        rw [hLegU] at ha hs ⊢
        exact (siblings j hj jeq ha hs).stamp)
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · exact jeq ▸ targetSupplied u hu.2.1
      · have hLegU := sibLegEq hj jeq hu
        have hsib := siblings j hj jeq (hLegU ▸ ha) (hLegU ▸ hs)
        exact (sibling_supplied_at pf hi hj jeq hsib wT hu.2.1 (roomT.mono (by omega))
          mktHdr mktHdrValid (fun h => sibSameMkt j hj jeq hsib h u hu.2.1)
          (fun hneM => hu.1.rh ▸ sibTrailFit j hj jeq hsib hneM)).1)
    (fun j _ _ _ hj hu run step =>
      ⟨hu.1.stackOnly (pf.leg hi) step.2.1,
       hu.2.1.trans (verifyLegMktFresh_belowSp (hu.2.2.mono (by omega)) run),
       StackStep.room_after (need := 208 + rem - (j.toNat + 1) * 24) (k := 24)
         (hu.2.2.mono (by omega)) step.1⟩)
  simp only [UInt64.toNat_zero, Nat.max_eq_right (Nat.zero_le 8)] at post
  exact ⟨b, run, post.1, post.2.1, post.2.2.mono (by omega)⟩

/-! ### 3. Multi-Leg Mode 0 Constructive Liquidation (`mode = 0`) -/

private theorem ctx_set_Market_status {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt8) :
    ∃ s', Market.set_status m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with status := v } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_status m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩

private theorem ite_unit_k {β : Type} {c : Prop} [Decidable c]
    {a : SolanaM Unit} {k : SolanaM β} {s s1 s2 : SvmState} {y : β}
    (h1 : (if c then a else pure ()) s = .ok () s1) (h2 : k s1 = .ok y s2) :
    (if c then a >>= fun _ => k else k) s = .ok y s2 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h1 ⊢
    exact bind_step h1 h2
  · simp only [hc, ↓reduceIte] at h1 ⊢
    exact ((pure_ok_iff ..).mp h1).2 ▸ h2

private theorem ite_act_k {α β : Type} {c : Prop} [Decidable c]
    {a : SolanaM α} {k : SolanaM β} {s s1 s2 : SvmState} {y : β}
    (h1 : (if c then a >>= fun _ => pure () else pure ()) s = .ok () s1) (h2 : k s1 = .ok y s2) :
    (if c then a >>= fun _ => k else k) s = .ok y s2 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h1 ⊢
    obtain ⟨_, _, ha, hp⟩ := (bind_ok_iff ..).mp h1
    exact bind_step ha (((pure_ok_iff ..).mp hp).2 ▸ h2)
  · simp only [hc, ↓reduceIte] at h1 ⊢
    exact ((pure_ok_iff ..).mp h1).2 ▸ h2

private theorem ctx_mkt_sub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M M' : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Market.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Market.fieldSpans)
    (v : UInt64) {fld : Market → UInt64} (hf : ∀ u, fld (Market.read u m) = u.readU64 (m + off))
    (hv : v.toNat ≤ (fld M).toNat)
    (hAfter : ∀ r s', subU64At m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s') :
    ∃ r s', subU64At m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off)
    (delta := v) (s := s) (by simpa only [← hf, c.rm] using hv)
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩

private theorem ctx_mkt_add {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M M' : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Market.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Market.fieldSpans)
    (v : UInt64) {fld : Market → UInt64} (hf : ∀ u, fld (Market.read u m) = u.readU64 (m + off))
    (hv : (fld M).toNat + v.toNat < 2 ^ 64)
    (hAfter : ∀ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s') :
    ∃ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off)
    (delta := v) (s := s) (by simpa only [← hf, c.rm] using hv)
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩

private theorem ctx_dex_add {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D D' : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Dex.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Dex.fieldSpans)
    (v : UInt64) {fld : Dex → UInt64} (hf : ∀ u, fld (Dex.read u d) = u.readU64 (d + off))
    (hv : (fld D).toNat + v.toNat < 2 ^ 64)
    (hAfter : ∀ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s') :
    ∃ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off)
    (delta := v) (s := s) (by simpa only [← hf, c.rd] using hv)
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩

private theorem ctx_dex_sub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D D' : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Dex.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Dex.fieldSpans)
    (v : UInt64) {fld : Dex → UInt64} (hf : ∀ u, fld (Dex.read u d) = u.readU64 (d + off))
    (hv : v.toNat ≤ (fld D).toNat)
    (hAfter : ∀ r s', subU64At d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s') :
    ∃ r s', subU64At d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off)
    (delta := v) (s := s) (by simpa only [← hf, c.rd] using hv)
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩

/-- Market record after `creditMarketFromLoser d m capDeb`. -/
def creditMkt (M : Market) (capDeb : UInt64) : Market :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { M with insFronted := M.insFronted - repay
           insurance := M.insurance + repay
           cumRepaid := if repay > 0 then M.cumRepaid + repay else M.cumRepaid
           realizedPool := M.realizedPool + toR }

/-- DEX record after `creditMarketFromLoser d m capDeb`. -/
def creditDex (D : Dex) (M : Market) (capDeb : UInt64) : Dex :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { D with totalInsurance := D.totalInsurance + repay
           totalResidual := D.totalResidual + toR }

private theorem minU_zero_left (x : UInt64) : (if (0 : UInt64) < x then (0 : UInt64) else x) = 0 := by
  split
  · rfl
  · exact u64_eq_zero_of_not_pos ‹_›

private theorem creditMkt_zero (M : Market) : creditMkt M 0 = M := by
  simp [creditMkt, minU_zero_left]

private theorem creditDex_zero (D : Dex) (M : Market) : creditDex D M 0 = D := by
  simp [creditDex, minU_zero_left]

private theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + capDeb.toNat < 2 ^ 64)
    (hDIns : D.totalInsurance.toNat + capDeb.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + capDeb.toNat < 2 ^ 64)
    (hDRes : D.totalResidual.toNat + capDeb.toNat < 2 ^ 64) :
    ∃ s', creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditDex D M capDeb) (creditMkt M capDeb) H L := by
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  have hmin : repay.toNat = min capDeb.toNat M.insFronted.toNat := minU_toNat capDeb M.insFronted
  have hrepay : repay.toNat ≤ capDeb.toNat ∧ repay.toNat ≤ M.insFronted.toNat := by omega
  have htoR : toR.toNat = capDeb.toNat - repay.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepay.1)
  let D1 := { D with totalInsurance := D.totalInsurance + repay }
  let M1 := { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
                     cumRepaid := if repay > 0 then M.cumRepaid + repay else M.cumRepaid }
  obtain ⟨s4, hRepayRun, hsp4, c4⟩ : ∃ s4, (if repay > 0 then (do
        let _ ← Market.sub_insFronted m repay
        let _ ← Market.add_insurance m repay
        let _ ← Dex.add_totalInsurance d repay
        let __do_lift ← Market.get_cumRepaid m
        Market.set_cumRepaid m (__do_lift + repay)) else pure ()) s = .ok () s4 ∧
      s4.stackSp = s.stackSp ∧ Ctx s0 s4 d m p lp D1 M1 H L := by
    by_cases hrp : repay > 0
    · obtain ⟨_, s1, h1, hsp1, c1⟩ := ctx_mkt_sub f c Market.insFrontedOff (by decide) (by decide)
          repay (fld := Market.insFronted) (fun _ => rfl) hrepay.2 fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_insFronted _ _ _ _ _ _ f.vm hk
        exact ⟨c.rm ▸ rd, w⟩
      obtain ⟨_, s2, h2, hsp2, c2⟩ := ctx_mkt_add f c1 Market.insuranceOff (by decide) (by decide)
          repay (fld := Market.insurance) (fun _ => rfl)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hIns) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm hk
        exact ⟨c1.rm ▸ rd, w⟩
      obtain ⟨_, s3, h3, hsp3, c3⟩ := ctx_dex_add f c2 Dex.totalInsuranceOff (by decide) (by decide)
          repay (fld := Dex.totalInsurance) (fun _ => rfl)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hDIns) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk
        exact ⟨c2.rd ▸ rd, w⟩
      obtain ⟨rd4, w4⟩ := Market.read_after_set_cumRepaid m (M.cumRepaid + repay) s3 _ f.vm rfl
      refine ⟨_, ?_, by rw [writeU64_stackSp, hsp3, hsp2, hsp1],
        (c3.wM f (by decide) (by decide) (c3.rm ▸ rd4) w4).cc rfl (by simp [M1, hrp]) rfl rfl⟩
      simp only [hrp, ↓reduceIte]
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step (fieldRun Market.cumRepaid c3.rm) rfl)))
    · have hrpZ : repay = 0 := u64_eq_zero_of_not_pos hrp
      exact ⟨s, by simp [hrp], rfl, c.cc (by simp [D1, hrpZ]) (by simp [M1, hrpZ]) rfl rfl⟩
  obtain ⟨s6, hToRRun, hsp6, c6⟩ : ∃ s6, (if toR > 0 then (do
        let _ ← Market.add_realizedPool m toR
        let _ ← Dex.add_totalResidual d toR
        pure ()) else pure ()) s4 = .ok () s6 ∧
      s6.stackSp = s4.stackSp ∧ Ctx s0 s6 d m p lp (creditDex D M capDeb) (creditMkt M capDeb) H L := by
    by_cases htr : toR > 0
    · obtain ⟨_, s5, h5, hsp5, c5⟩ := ctx_mkt_add f c4 Market.realizedPoolOff (by decide) (by decide)
          toR (fld := Market.realizedPool) (fun _ => rfl)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hReal) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_realizedPool _ _ _ _ _ f.vm hk
        exact ⟨c4.rm ▸ rd, w⟩
      obtain ⟨_, s6, h6, hsp6, c6⟩ := ctx_dex_add f c5 Dex.totalResidualOff (by decide) (by decide)
          toR (fld := Dex.totalResidual) (fun _ => rfl)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hDRes) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalResidual _ _ _ _ _ f.vd hk
        exact ⟨c5.rd ▸ rd, w⟩
      exact ⟨s6, by
        simp only [htr, ↓reduceIte]
        exact bind_step h5 (bind_step h6 rfl), hsp6.trans hsp5,
        c6.cc (by simp [creditDex, D1, repay, toR]) (by simp [creditMkt, M1, repay, toR]) rfl rfl⟩
    · have htrZ : toR = 0 := u64_eq_zero_of_not_pos htr
      exact ⟨s4, by simp [htr], rfl, c4.cc (by simp [creditDex, D1, repay, htrZ, show capDeb - repay = toR from rfl])
        (by simp [creditMkt, M1, repay, htrZ, show capDeb - repay = toR from rfl]) rfl rfl⟩
  refine ⟨s6, ?_, hsp6.trans hsp4, c6⟩
  unfold creditMarketFromLoser
  exact bind_step (fieldRun Market.insFronted c.rm) (by simpa only [bind_assoc] using ite_unit_k hRepayRun hToRRun)

private theorem sync_act_pub {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ s', syncLegMargins m p i curSlot s = .ok () s' := by
  obtain ⟨_, s', run, _⟩ := TypedLiqMode1Helpers.sync_act pf hi curSlot c hSp hs hr hF
  exact ⟨s', run⟩

private theorem floor_run_pub {s : SvmState} {a b d : UInt64} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  exact ⟨t, ((UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)) ▸ run,
    memStackOr_false_of_stack mem, stack⟩

private theorem deriveAdl_run_pub (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · exact ⟨s, by simp [Core.Kernels.deriveAdlU64, wdAdl, stop], MemStackOr.refl _ _⟩
  · have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr fun h => stop (Or.inr h)))
    have product := Nat.mul_le_mul_right ADL_ONE.toNat le
    rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
    obtain ⟨t, run, mem, _⟩ := floor_run_pub room (fun h => stop (Or.inl h))
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
    exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem oiRed_run_pub (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  · split
    · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
    · have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
      have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
      obtain ⟨t, run, mem, stack⟩ := floor_run_pub room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
      exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

private theorem close_wd_run_pub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
          Market.adlShortOff rawB true) s = .ok () s' ∧
      StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run_pub oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi : _ = SvmStep.ok oi s := TypedMultiMarketOutageExit.load_sideSel s m side Market.oiLongOff
    Market.oiShortOff _ _ (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)
  have readRaw : _ = SvmStep.ok raw s := TypedMultiMarketOutageExit.load_sideSel s m side Market.rawBasisLongOff
    Market.rawBasisShortOff _ _ (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisLong f c1 (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisShort f c1 (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp2.trans sp1)
    obtain ⟨_, adl, fw⟩ := deriveAdl_run_pub (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c2.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

/-- DEX record after Mode 0 loss settlement (`settleFirewallLoss`). -/
def lossDex (D : Dex) (M : Market) (c capDeb : UInt64) : Dex :=
  let D1 := { D with totalBuffer := D.totalBuffer - c }
  let M1 := { M with buffer := M.buffer - c }
  let D2 := creditDex D1 M1 c
  let M2 := creditMkt M1 c
  let D3 := { D2 with totalCapital := D2.totalCapital - capDeb }
  creditDex D3 M2 capDeb

/-- Market record after Mode 0 loss settlement (`settleFirewallLoss` + status flip on empty buffer). -/
def lossMkt (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) : Market :=
  let M0 := { M with totalPosPnl := M.totalPosPnl - pnlBurned, buffer := M.buffer - c,
                     cumBadDebtPaid := if c > 0 then M.cumBadDebtPaid + c else M.cumBadDebtPaid }
  let M1 := creditMkt M0 c
  let M2 := creditMkt M1 capDeb
  if toWd then { M2 with status := STATUS_WINDDOWN } else M2

private theorem lossMkt_margin_fields (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) :
    let M' := lossMkt M pnlBurned c capDeb toWd
    M'.magic = M.magic ∧ M'.marketId = M.marketId ∧ M'.dex = M.dex ∧
    M'.markPrice = M.markPrice ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    M'.maxStaleness = M.maxStaleness ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.liqFeeBps = M.liqFeeBps ∧ M'.minMm = M.minMm ∧
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.activeLegs = M.activeLegs ∧
    M'.status = (if toWd then STATUS_WINDDOWN else M.status) := by
  unfold lossMkt creditMkt
  dsimp only
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem syncFits_transfer {L L' : Leg} {M M' : Market} {H H' : PortfolioHeader}
    (fits : SyncFits L M H)
    (hSide : L'.side = L.side) (hRaw : L'.rawBasis = L.rawBasis)
    (hMark : M'.markPrice = M.markPrice) (hMin : M'.minMm = M.minMm)
    (hMmB : M'.mmBps = M.mmBps) (hImB : M'.imBps = M.imBps)
    (hOiL : M'.oiLong = M.oiLong) (hOiS : M'.oiShort = M.oiShort)
    (hRawL : M'.rawBasisLong = M.rawBasisLong) (hRawS : M'.rawBasisShort = M.rawBasisShort)
    (hMmFit : (if H'.totalMm ≥ L'.cachedMm then H'.totalMm - L'.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hImFit : (if H'.totalIm ≥ L'.cachedIm then H'.totalIm - L'.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hLk : L'.lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCap : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    effNat L' M' = effNat L M ∧
    (∀ b, newMarginNat L' M' b = newMarginNat L M b) ∧
    SyncFits L' M' H' := by
  have heff : effNat L' M' = effNat L M := by simp [effNat, hSide, hRaw, hOiL, hOiS, hRawL, hRawS]
  have hnew (b : UInt64) : newMarginNat L' M' b = newMarginNat L M b := by
    simp [newMarginNat, heff, hSide, hRaw, hMark, hMin, hOiL, hOiS, hRawL, hRawS]
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, -⟩ := fits
  refine ⟨heff, hnew, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLk, hCap⟩
  · simpa only [heff, hMark] using f1
  · simpa only [heff, hMark, hMmB] using f2
  · simpa only [heff, hMark, hMmB, hSide, hOiL, hOiS, hRawL, hRawS] using f3
  · simpa only [heff, hMark, hImB] using f4
  · simpa only [heff, hMark, hImB, hSide, hOiL, hOiS, hRawL, hRawS] using f5
  · simpa only [hnew, hMmB] using hMmFit
  · simpa only [hnew, hImB] using hImFit

private theorem u64_add_le_of_le {a b c : UInt64} (hbc : b.toNat ≤ c.toNat)
    (hfit : a.toNat + c.toNat < 2 ^ 64) : (a + b).toNat ≤ a.toNat + c.toNat := by
  rw [u64_add_toNat_noWrap (by omega)]
  omega

/-- Generalized Mode 0 loss settlement (`settleAndRefreshLeg`) allowing arbitrary `L.posPnl`,
`H.capital`, `L.lockedMm`, and `M.buffer` (requiring only `L.posPnl + H.capital + L.lockedMm < loss`
so `shortfall > 0`). Only leg `i`'s isolated firewall is debited, sibling legs are untouched. -/
theorem multiLeg_settleAndRefreshLeg_loss_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : kSideOf L M < L.entryK) (ha : M.status = STATUS_ACTIVE) (fits : SyncFits L M H)
    (hshort : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < legLossNat L M)
    (hTotPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCapD : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat)
    (hBufD : M.buffer.toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDIns : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDRes : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) :
    ∃ sf t nM nI,
      settleAndRefreshLeg d m p i curSlot true s = .ok sf t ∧ 0 < sf.toNat ∧
      sf.toNat = legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) ∧
      let chg := minU sf M.buffer
      let capDeb := H.capital + L.lockedMm
      let toWd := decide (M.buffer.toNat ≤ sf.toNat)
      Ctx s0 t d m p (legPtrAt p i) (lossDex D M chg capDeb) (lossMkt M L.posPnl chg capDeb toWd)
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := 0
                 totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧
      StackStep s t 56 ∧ nM.toNat = newMarginNat L M M.mmBps ∧
      nI.toNat = newMarginNat L M M.imBps := by
  have f := pf.leg hi
  obtain ⟨loss, s1, hLossRun, hLossVal, hLossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have hLossNat : loss.toNat = legLossNat L M := by rw [hLossVal, legLossNat, ite_eq_left hk]
  clear hLossVal
  have c1 := c.stackOnly f hLossStep.2.1
  have room1 : StackRoom s1 48 := hLossStep.1.room_after (room.mono (by omega))
  have hltPnl : L.posPnl < loss := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hrem1 : (loss - L.posPnl).toNat = loss.toNat - L.posPnl.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltPnl)
  have hltCap : H.capital < loss - L.posPnl := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hrem2 : (loss - L.posPnl - H.capital).toNat = loss.toNat - L.posPnl.toNat - H.capital.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltCap), hrem1]
  have hltLock : L.lockedMm < loss - L.posPnl - H.capital := UInt64.lt_iff_toNat_lt.mpr (by omega)
  let sf := loss - L.posPnl - H.capital - L.lockedMm
  have hsfNat : sf.toNat = loss.toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltLock), hrem2]
  have hsfPosNat : 0 < sf.toNat := by omega
  have hsfNe : (sf == 0) = false := beq_eq_false_iff_ne.mpr
    fun h => Nat.ne_of_gt hsfPosNat (congrArg UInt64.toNat h)
  -- Burn posPnl
  obtain ⟨s2, hBurnRun, hsp2, c2⟩ : ∃ s2,
      (if L.posPnl > 0 then (Market.sub_totalPosPnl m L.posPnl Err.arithmeticOverflow >>= fun _ => pure ())
       else pure ()) s1 = .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl } H L := by
    by_cases hp : L.posPnl > 0
    · obtain ⟨_, s2, hsub, hsp, c2⟩ := ctx_mkt_sub f c1 Market.totalPosPnlOff (by decide) (by decide)
          L.posPnl (fld := Market.totalPosPnl) (fun _ => rfl) hTotPnl fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
        exact ⟨c1.rm ▸ rd, w⟩
      exact ⟨s2, by
        simp only [hp, ↓reduceIte]
        exact bind_step hsub rfl, hsp, c2⟩
    · have hpZ : L.posPnl = 0 := u64_eq_zero_of_not_pos hp
      exact ⟨s1, by simp [hp], rfl, by simpa only [hpZ, UInt64.sub_zero] using c1⟩
  -- Debit free capital
  obtain ⟨s3, hFreeRun, hsp3, c3⟩ : ∃ s3,
      (if H.capital > 0 then PortfolioHeader.set_capital p (H.capital - H.capital) else pure ()) s2 = .ok () s3 ∧
      s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0 } L := by
    by_cases hc : H.capital > 0
    · obtain ⟨s3, hset, hsp, c3⟩ := ctx_set_PortfolioHeader_capital f c2 0
      exact ⟨s3, by simpa only [hc, UInt64.sub_self, ↓reduceIte] using hset, hsp, c3⟩
    · have hcZ : H.capital = 0 := u64_eq_zero_of_not_pos hc
      have hH0 : H = { H with capital := 0 } := by
        cases H
        simp_all
      exact ⟨s2, by simp [hc], rfl, c2.cc rfl rfl hH0 rfl⟩
  -- Debit lockedMm
  obtain ⟨s4, hLockRun, hsp4, c4⟩ : ∃ s4,
      (if L.lockedMm > 0 then (do
        Leg.set_lockedMm (legPtrAt p i) (L.lockedMm - L.lockedMm)
        let _ ← PortfolioHeader.sub_totalLockedMm p L.lockedMm
        pure ()) else pure ()) s3 = .ok () s4 ∧ s4.stackSp = s3.stackSp ∧
      Ctx s0 s4 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm } { L with lockedMm := 0 } := by
    by_cases hl : L.lockedMm > 0
    · obtain ⟨s3a, hsetL, hsp3a, c3a⟩ := ctx_set_Leg_lockedMm f c3 0
      obtain ⟨_, s4, hsubL, hsp4, c4⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c3a L.lockedMm hLock
      exact ⟨s4, by
        simp only [hl, UInt64.sub_self, ↓reduceIte]
        exact bind_step hsetL (bind_step hsubL rfl), hsp4.trans hsp3a, c4⟩
    · have hlZ : L.lockedMm = 0 := u64_eq_zero_of_not_pos hl
      have hL0 : L = { L with lockedMm := 0 } := by
        cases L
        simp_all
      exact ⟨s3, by simp [hl], rfl, c3.cc rfl rfl (by simp [hlZ]) hL0⟩
  -- Write off shortfall against buffer
  let chg := minU sf M.buffer
  have hchgLe : chg.toNat ≤ sf.toNat ∧ chg.toNat ≤ M.buffer.toNat := by
    have hm : chg.toNat = min sf.toNat M.buffer.toNat := minU_toNat sf M.buffer
    omega
  let D1 := { D with totalBuffer := D.totalBuffer - chg }
  let M1 := { M with totalPosPnl := M.totalPosPnl - L.posPnl, buffer := M.buffer - chg,
                     cumBadDebtPaid := if chg > 0 then M.cumBadDebtPaid + chg else M.cumBadDebtPaid }
  let D2 := creditDex D1 M1 chg
  let M2 := creditMkt M1 chg
  let H4 := { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm }
  let L4 := { L with lockedMm := 0 }
  obtain ⟨s5, hBufRun, hsp5, c5⟩ : ∃ s5, writeOffShortfall d m sf true s4 = .ok sf s5 ∧
      s5.stackSp = s4.stackSp ∧ Ctx s0 s5 d m p (legPtrAt p i) D2 M2 H4 L4 := by
    by_cases hcp : chg > 0
    · obtain ⟨_, s4a, h4a, hsp4a, c4a⟩ := ctx_mkt_sub f c4 Market.bufferOff (by decide) (by decide)
          chg (fld := Market.buffer) (fun _ => rfl) hchgLe.2 fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_buffer _ _ _ _ _ _ f.vm hk
        exact ⟨c4.rm ▸ rd, w⟩
      obtain ⟨_, s4b, h4b, hsp4b, c4b⟩ := ctx_dex_sub f c4a Dex.totalBufferOff (by decide) (by decide)
          chg (fld := Dex.totalBuffer) (fun _ => rfl) (Nat.le_trans hchgLe.2 hBufD) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ f.vd hk
        exact ⟨c4a.rd ▸ rd, w⟩
      obtain ⟨rd4c, w4c⟩ := Market.read_after_set_cumBadDebtPaid m (M.cumBadDebtPaid + chg) s4b _ f.vm rfl
      have c4c' : Ctx s0 _ d m p (legPtrAt p i) D1 M1 H4 L4 :=
        (c4b.wM f (by decide) (by decide) (c4b.rm ▸ rd4c) w4c).cc rfl (by simp [M1, hcp]) rfl rfl
      obtain ⟨s5, hcr, hsp5, c5⟩ := creditMarketFromLoser_exists f c4c' chg
        (by dsimp only [M1]
            omega)
        (by dsimp only [D1]
            omega)
        (by dsimp only [M1]
            omega)
        (by dsimp only [D1]
            omega)
      refine ⟨s5, ?_, by rw [hsp5, writeU64_stackSp, hsp4b, hsp4a], c5⟩
      unfold writeOffShortfall
      simp only [hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer c4.rm) ?_
      rw [show (if sf < M.buffer then sf else M.buffer) = chg from rfl]
      simp only [hcp, ↓reduceIte]
      exact bind_step h4a (bind_step h4b (bind_step (fieldRun Market.cumBadDebtPaid c4b.rm)
        (bind_step (rfl : Market.set_cumBadDebtPaid m _ s4b = _) (bind_step hcr rfl))))
    · have hchgZ : chg = 0 := u64_eq_zero_of_not_pos hcp
      refine ⟨s4, ?_, rfl, c4.cc (by simp [D2, D1, hchgZ, creditDex_zero])
        (by simp [M2, M1, hchgZ, creditMkt_zero]) rfl rfl⟩
      unfold writeOffShortfall
      simp only [hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer c4.rm) ?_
      rw [show (if sf < M.buffer then sf else M.buffer) = chg from rfl]
      simp only [hcp, ↓reduceIte]
      rfl
  -- Debit capital + lockedMm from Dex totalCapital and credit market
  let capDeb := H.capital + L.lockedMm
  have hcapDebNat : capDeb.toNat = H.capital.toNat + L.lockedMm.toNat :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt hCapD D.totalCapital.toNat_lt)
  let D3 := creditDex { D2 with totalCapital := D2.totalCapital - capDeb } M2 capDeb
  let M3 := creditMkt M2 capDeb
  obtain ⟨s6, hCapRun, hsp6, c6⟩ : ∃ s6,
      (if capDeb > 0 then (do
        let _ ← Dex.sub_totalCapital d capDeb
        creditMarketFromLoser d m capDeb) else pure ()) s5 = .ok () s6 ∧
      s6.stackSp = s5.stackSp ∧ Ctx s0 s6 d m p (legPtrAt p i) D3 M3 H4 L4 := by
    have hrepayLe : (if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat := by
      have hm : (if chg < M1.insFronted then chg else M1.insFronted).toNat = min chg.toNat M1.insFronted.toNat :=
        minU_toNat chg M1.insFronted
      omega
    have htoRLe : (chg - if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepayLe)]
      omega
    have hM2Ins := u64_add_le_of_le (a := M.insurance) hrepayLe (by omega)
    have hM2Real := u64_add_le_of_le (a := M.realizedPool) htoRLe (by omega)
    have hD2Ins := u64_add_le_of_le (a := D.totalInsurance) hrepayLe (by omega)
    have hD2Res := u64_add_le_of_le (a := D.totalResidual) htoRLe (by omega)
    by_cases hcd : capDeb > 0
    · obtain ⟨_, s5a, h5a, hsp5a, c5a⟩ := ctx_dex_sub f c5 Dex.totalCapitalOff (by decide) (by decide)
          capDeb (fld := Dex.totalCapital) (fun _ => rfl) (by
            dsimp only [D2, creditDex, D1]
            omega) fun _ _ hk => by
        obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
        exact ⟨c5.rd ▸ rd, w⟩
      obtain ⟨s6, h6, hsp6, c6⟩ := creditMarketFromLoser_exists f c5a capDeb
        (by dsimp only [M2, creditMkt]
            change (M.insurance + _).toNat + capDeb.toNat < 2 ^ 64
            omega)
        (by dsimp only [D2, creditDex, D1]
            change (D.totalInsurance + _).toNat + capDeb.toNat < 2 ^ 64
            omega)
        (by dsimp only [M2, creditMkt]
            change (M.realizedPool + _).toNat + capDeb.toNat < 2 ^ 64
            omega)
        (by dsimp only [D2, creditDex, D1]
            change (D.totalResidual + _).toNat + capDeb.toNat < 2 ^ 64
            omega)
      exact ⟨s6, by
        simp only [hcd, ↓reduceIte]
        exact bind_step h5a h6, hsp6.trans hsp5a, c6⟩
    · have hcdZ : capDeb = 0 := u64_eq_zero_of_not_pos hcd
      exact ⟨s5, by simp [hcd], rfl,
        c5.cc (by simp [D3, hcdZ, creditDex_zero]) (by simp [M3, hcdZ, creditMkt_zero]) rfl rfl⟩
  -- Conditional wind-down status flip if buffer became 0
  let toWd := decide (M.buffer.toNat ≤ sf.toNat)
  have hBufZero : (M3.buffer == 0) = toWd := by
    have hbuf3 : M3.buffer = M.buffer - chg := by simp [M3, M2, M1, creditMkt]
    rw [hbuf3]
    by_cases hle : M.buffer.toNat ≤ sf.toNat
    · have hchgE : chg = M.buffer := ite_eq_right (UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr hle))
      simp [toWd, hle, hchgE]
    · have hlt : sf < M.buffer := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hchgE : chg = sf := ite_eq_left hlt
      have hnz : M.buffer - sf ≠ 0 := fun h => by
        have h1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
        have h2 : (M.buffer - sf).toNat = 0 := congrArg UInt64.toNat h
        omega
      simp [toWd, hle, hchgE, hnz]
  have hSt3 : M3.status = STATUS_ACTIVE := by simpa [M3, M2, M1, creditMkt] using ha
  let M4 := if toWd then { M3 with status := STATUS_WINDDOWN } else M3
  obtain ⟨s7, hWdRun, hsp7, c7⟩ : ∃ s7,
      (if (M3.status == STATUS_ACTIVE && M3.buffer == 0) = true then Market.set_status m STATUS_WINDDOWN
       else pure ()) s6 = .ok () s7 ∧ s7.stackSp = s6.stackSp ∧ Ctx s0 s7 d m p (legPtrAt p i) D3 M4 H4 L4 := by
    by_cases hwd : toWd = true
    · obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_status f c6 STATUS_WINDDOWN
      exact ⟨s7, by simpa only [hSt3, beq_self_eq_true, Bool.true_and, hBufZero, hwd, ↓reduceIte] using h7,
        hsp7, c7.cc rfl (by simp [M4, hwd]) rfl rfl⟩
    · exact ⟨s6, by simp [hSt3, hBufZero, Bool.eq_false_iff.mpr hwd], rfl, c6.cc rfl (by simp [M4, hwd]) rfl rfl⟩
  -- Set entryK, skip realizeWinnerPnl (0), set posPnl = 0
  obtain ⟨s8, hEkRun, hsp8, c8⟩ := ctx_set_Leg_entryK f c7 (kSideOf L M)
  obtain ⟨s9, hPpRun, hsp9, c9⟩ := ctx_set_Leg_posPnl f c8 0
  have room9 : StackRoom s9 40 :=
    (room1.mono (by omega)).of_sp_eq (by rw [hsp9, hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2])
  let L9 := { L4 with entryK := kSideOf L M, posPnl := 0 }
  obtain ⟨-, -, -, hMark, hSlot, -, hImBps, hMmBps, -, hMinMm, hOiL, hOiS, hRawL, hRawS, -, -, -, -⟩ :=
    lossMkt_margin_fields M L.posPnl chg capDeb toWd
  have ⟨_, hnew9, fits9⟩ := syncFits_transfer (L' := L9) (M' := M4) (H' := H4) fits rfl rfl
    hMark hMinMm hMmBps hImBps hOiL hOiS hRawL hRawS fits.2.2.2.2.2.1 fits.2.2.2.2.2.2.1 (Nat.zero_le _)
    (by
      dsimp only [H4]
      rw [UInt64.toNat_zero, Nat.zero_add]
      exact (H.totalLockedMm - L.lockedMm).toNat_lt)
  obtain ⟨t, hSyncRun⟩ := sync_act_pub pf hi curSlot c9 room9 hs hr fits9
  obtain ⟨nM, nI, hnM, hnI, cSync, -, -⟩ :=
    syncLegMargins_spec pf hi curSlot s9 t c9.rd c9.rm c9.rh c9.rl room9 hSyncRun
  have hlockZ : ∀ nm tlm : UInt64, lockRebal 0 nm 0 tlm = (0, 0, tlm) := fun nm tlm => by
    unfold lockRebal minU
    by_cases hgt : nm > 0
    all_goals simp [hgt]
  have hkSide : loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
      .ok (TypedGeneralLiveness.kSideOf L M) s := by
    by_cases hL : L.side = SIDE_LONG
    · simpa [hL, TypedGeneralLiveness.kSideOf] using
        (loadU64_ok_iff m Market.kLongOff M.kLong s s).mpr ⟨congrArg Market.kLong c.rm.symm, rfl⟩
    · simpa [hL, TypedGeneralLiveness.kSideOf] using
        (loadU64_ok_iff m Market.kShortOff M.kShort s s).mpr ⟨congrArg Market.kShort c.rm.symm, rfl⟩
  have hRunFull : settleAndRefreshLeg d m p i curSlot true s = .ok sf t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
    refine bind_step hkSide (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [ite_eq_right (by simpa [UInt64.lt_iff_toNat_lt] using Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp hk)),
      ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using hk)]
    refine bind_step hLossRun ?_
    have hSfl : settleFirewallLoss d m p (legPtrAt p i) L.posPnl loss true s1 = .ok (0, sf) s6 := by
      unfold settleFirewallLoss
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltPnl)), UInt64.sub_self]
      dsimp only
      refine ite_act_k hBurnRun (bind_step (fieldRun PortfolioHeader.capital c2.rh) ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltCap))]
      refine ite_unit_k hFreeRun (bind_step (fieldRun Leg.lockedMm c3.rl) ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hltLock))]
      have hTail : (do
          let rem ← writeOffShortfall d m sf true
          if capDeb > 0 then
            let _ ← Dex.sub_totalCapital d capDeb
            creditMarketFromLoser d m capDeb
            pure ((0 : UInt64), rem)
          else pure ((0 : UInt64), rem)) s4 = .ok ((0 : UInt64), sf) s6 :=
        bind_step hBufRun (by simpa only [bind_assoc] using ite_unit_k hCapRun (k := pure ((0 : UInt64), sf)) rfl)
      simpa only [bind_assoc, pure_bind] using ite_unit_k hLockRun hTail
    refine bind_step hSfl ?_
    dsimp only
    have hsfPos : (0 : UInt64) < sf := UInt64.lt_iff_toNat_lt.mpr hsfPosNat
    rw [ite_eq_left hsfPos]
    exact bind_step (fieldRun Market.status c6.rm) (bind_step (fieldRun Market.buffer c6.rm)
      (ite_unit_k hWdRun (bind_step hEkRun (bind_step (rfl : realizeWinnerPnl d m p 0 s8 = .ok 0 s8)
        (bind_step hPpRun (bind_step hSyncRun rfl))))))
  refine ⟨sf, t, nM, nI, hRunFull, hsfPosNat, ?_,
    (c9.trans cSync).cc rfl rfl (by simp [H4, L4, hlockZ]) (by
      have hS : M4.lastOracleSlot = M.lastOracleSlot := hSlot
      simp [L4, H4, hlockZ, hS]),
    ((TypedTradeWire1.settle_idk pf hi curSlot true).run (fun _ => room) hRunFull).1,
    hnM.trans (hMmBps ▸ hnew9 M.mmBps), hnI.trans (hImBps ▸ hnew9 M.imBps)⟩
  rw [hsfNat, hLossNat]
  omega

/-- Generalized `debitFreeK` allowing arbitrary `L.lockedMm ≤ H.totalLockedMm`. Flattens leg `i`,
decrements `activeLegs`, releases `L.lockedMm` back to `H.capital`, frees leg `i` to `zeroLeg`,
and preserves all 7 sibling leg slots `j ≠ i` identically. -/
theorem multiLeg_debitFreeK_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (active : L.active ≠ 0)
    (pnl : L.posPnl = 0) (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
                 capital := H.capital + L.lockedMm
                 totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ :=
    sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im hlock cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  have hReb : lockRebal L.lockedMm 0 H.capital H.totalLockedMm =
      (0, H.capital + L.lockedMm, H.totalLockedMm - L.lockedMm) := by
    unfold lockRebal
    by_cases hgt : L.lockedMm > 0
    · simp only [hgt, UInt64.sub_zero, ↓reduceIte]
    · have hz : L.lockedMm = 0 := u64_eq_zero_of_not_pos hgt
      simp only [hz, UInt64.add_zero, UInt64.sub_zero, show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte]
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have db : debitLegRaw m p i L.rawBasis curSlot s = .ok () u := by
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
    simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
    exact bind_step raw (bind_step side (bind_step debit sync))
  refine ⟨t, bind_step db free, dex.trans cu.rd, mkt.trans cu.rm, hdr.trans (cu.rh ▸ by simp [hReb]),
    zero (cu.rl ▸ by simp [active, pnl, hReb]),
    fun j hj ne => (other j hj ne).trans (Ctx.other_leg pf hi hj (Ne.symm ne) cu),
    (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)⟩

private theorem proportionalOiForRawU64_run_pub (rawClose oiSide rawSide : UInt64)
    {s : SvmState} (room : StackRoom s 8) (hrc : rawClose.toNat ≤ rawSide.toNat) :
    ∃ eff t, proportionalOiForRawU64 rawClose oiSide rawSide s = .ok eff t ∧
      eff.toNat ≤ oiSide.toNat ∧
      (0 < oiSide.toNat → 0 < rawSide.toNat → rawClose.toNat * oiSide.toNat ≤ eff.toNat * rawSide.toNat) ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  unfold proportionalOiForRawU64
  by_cases hz : (oiSide == 0 || rawSide == 0) = true
  · refine ⟨0, s, by simp [hz], Nat.zero_le _, fun ho hr => ?_, MemStackOr.refl _ _, StackStep.refl _ _⟩
    rcases (Bool.or_eq_true ..).mp hz with h1 | h2
    · exact absurd (congrArg UInt64.toNat (beq_iff_eq.mp h1)) (Nat.ne_of_gt ho)
    · exact absurd (congrArg UInt64.toNat (beq_iff_eq.mp h2)) (Nat.ne_of_gt hr)
  · rw [ite_eq_right hz]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    have hoiPos : 0 < oiSide.toNat := Nat.pos_of_ne_zero fun e => hz.1 (UInt64.toNat_inj.mp e)
    have hrawPos : 0 < rawSide.toNat := Nat.pos_of_ne_zero fun e => hz.2 (UInt64.toNat_inj.mp e)
    by_cases heq : oiSide = rawSide
    · rw [ite_eq_left (beq_iff_eq.mpr heq)]
      refine ⟨minU rawClose oiSide, s, rfl,
        by simpa only [minU_toNat] using Nat.min_le_right rawClose.toNat oiSide.toNat,
        fun _ _ => by simpa only [minU_toNat, heq, Nat.min_eq_left hrc] using Nat.le_refl _,
        MemStackOr.refl _ _, StackStep.refl _ _⟩
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hceilLe : (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) / rawSide.toNat ≤ oiSide.toNat := by
        have hmul := Nat.mul_le_mul_right oiSide.toNat hrc
        have hmul2 : (oiSide.toNat + 1) * rawSide.toNat = rawSide.toNat * oiSide.toNat + rawSide.toNat := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        have hlt : rawClose.toNat * oiSide.toNat + rawSide.toNat - 1 < (oiSide.toNat + 1) * rawSide.toNat := by omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hrawPos).mpr hlt)
      obtain ⟨q, t, run, eq, _, step, mem, _⟩ :=
        mulDiv64Ceil_succeeds_full rawClose oiSide rawSide s hz.2 (Nat.lt_of_le_of_lt hceilLe oiSide.toNat_lt) room
      let c1 := if q == 0 then (1 : UInt64) else q
      have hqMul : rawClose.toNat * oiSide.toNat ≤ q.toNat * rawSide.toNat := by
        unfold ceilMulDiv ceilDiv at eq
        have hmod := Nat.div_add_mod (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) rawSide.toNat
        have hrem := Nat.mod_lt (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) hrawPos
        rw [Nat.mul_comm rawSide.toNat _] at hmod
        rw [eq]
        omega
      have hc1Le : c1.toNat ≤ oiSide.toNat := by
        dsimp only [c1]
        split
        · exact hoiPos
        · exact eq ▸ hceilLe
      have hc1Ge : q.toNat ≤ c1.toNat := by
        dsimp only [c1]
        split
        · simp [beq_iff_eq.mp ‹_›]
        · exact Nat.le_refl _
      have heffEq : (if c1 < oiSide then c1 else oiSide) = c1 := by
        split
        · rfl
        · exact UInt64.toNat_inj.mp (Nat.le_antisymm hc1Le (UInt64.not_lt.mp ‹_›)).symm
      exact ⟨if c1 < oiSide then c1 else oiSide, t, bind_step run rfl, heffEq.symm ▸ hc1Le,
        fun _ _ => heffEq.symm ▸ Nat.le_trans hqMul (Nat.mul_le_mul_right _ hc1Ge),
        memStackOr_false_of_stack mem, step⟩

/-- Pure predicate mirroring `TypedLiqPhases.adlActive`'s `belowFloor` check. -/
def adlBelowFloor (M : Market) (side : UInt8) (rawClose eff : UInt64) : Bool :=
  let minOi := if M.oiLong < M.oiShort then M.oiLong else M.oiShort
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  let remOi := minOi - eff
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  (eff == minOi && decide (sameSideRem > 0)) || (decide (eff < minOi) &&
    ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
     (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))

/-- Exact market record produced by `TypedLiqPhases.adlActive`. -/
def adlActiveM (M : Market) (side : UInt8) (rawClose eff : UInt64) : Market :=
  if adlBelowFloor M side rawClose eff then
    closeWdM { M with status := STATUS_WINDDOWN } side rawClose
  else
    let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
    let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
    let oiL' := M.oiLong - eff
    let oiS' := M.oiShort - eff
    { M with oiLong := oiL'
             oiShort := oiS'
             rawBasisLong := rL'
             rawBasisShort := rS'
             adlLong := wdAdl oiL' rL'
             adlShort := wdAdl oiS' rS' }

private theorem adlActiveM_fields (M : Market) (side : UInt8) (rawClose eff : UInt64)
    (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    let M' := adlActiveM M side rawClose eff
    M'.activeLegs = M.activeLegs ∧ M'.minMm = M.minMm ∧
    (if side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort) =
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) - rawClose := by
  unfold adlActiveM closeWdM
  split
  all_goals rcases hs with rfl | rfl
  all_goals simp [SIDE_LONG, SIDE_SHORT]

private theorem sub_oi_le_sub_raw {oi raw rc eff : Nat} (hoi : oi ≤ raw)
    (hmul : 0 < oi → 0 < raw → rc * oi ≤ eff * raw) : oi - eff ≤ raw - rc := by
  by_cases h0 : oi = 0
  · simp [h0]
  · have hRPos : 0 < raw := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hoi
    have hM := hmul (Nat.pos_of_ne_zero h0) hRPos
    have hSub1 := Nat.sub_mul oi eff raw
    have hSub2 := Nat.mul_sub_left_distrib oi raw rc
    have hMul2 := Nat.mul_le_mul_right (raw - rc) hoi
    have hComm1 := Nat.mul_comm rc oi
    have hComm2 := Nat.mul_comm (raw - rc) raw
    exact Nat.le_of_mul_le_mul_right (by omega) hRPos

/-- Constructive `adlActive` execution on any active balanced-OI market (`M.oiLong = M.oiShort`),
supporting both the ADL haircut path and the `ADL_MIN`-floor wind-down transition. -/
theorem multiLeg_adlActive_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (side : UInt8) (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) (rawClose : UInt64)
    (hr : rawClose.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hBal : M.oiLong = M.oiShort) (hOiL : M.oiLong.toNat ≤ M.rawBasisLong.toNat)
    (hOiS : M.oiShort.toNat ≤ M.rawBasisShort.toNat) :
    ∃ eff t, TypedLiqPhases.adlActive m side rawClose s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D (adlActiveM M side rawClose eff) H L ∧
      StackStep s t 48 := by
  have f := pf.leg hi
  have hMinOi : (if M.oiLong < M.oiShort then M.oiLong else M.oiShort) = M.oiLong := by
    rw [hBal]
    simp
  have hOiSide : (if side = SIDE_LONG then M.oiLong else M.oiShort) = M.oiLong := by
    rcases hs with rfl | rfl
    all_goals simp [hBal]
  obtain ⟨effProp, s1, hPropRun, hEffLe, hEffMul, hPropMem, hPropStep⟩ :=
    proportionalOiForRawU64_run_pub rawClose
      (if side = SIDE_LONG then M.oiLong else M.oiShort)
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) (room.mono (by omega)) hr
  have c1 := c.stackOnly f hPropMem
  have room1 : StackRoom s1 40 := hPropStep.room_after (room.mono (by omega))
  let eff := if effProp < M.oiLong then effProp else M.oiLong
  have hEffEq : eff = effProp := by
    dsimp only [eff]
    rw [hOiSide] at hEffLe
    split
    · rfl
    · exact UInt64.toNat_inj.mp (Nat.le_antisymm hEffLe (UInt64.not_lt.mp ‹_›)).symm
  have hEffLeOi : eff.toNat ≤ M.oiLong.toNat := hEffEq ▸ hOiSide ▸ hEffLe
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  have hrL : (if side = SIDE_LONG then rawClose else 0).toNat ≤ M.rawBasisLong.toNat := by
    rcases hs with rfl | rfl
    · simpa only [↓reduceIte] using hr
    · simp [SIDE_LONG, SIDE_SHORT]
  have hrS : (if side = SIDE_SHORT then rawClose else 0).toNat ≤ M.rawBasisShort.toNat := by
    rcases hs with rfl | rfl
    · simp [SIDE_LONG, SIDE_SHORT]
    · simpa only [show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte] using hr
  let remOi := M.oiLong - eff
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  let bf := adlBelowFloor M side rawClose eff
  have hBfEq : bf = ((eff == M.oiLong && decide (sameSideRem > 0)) ||
      (decide (eff < M.oiLong) &&
        ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
         (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))) := by
    dsimp only [bf, adlBelowFloor, sameSideRem, rL', rS', remOi]
    rw [hMinOi]
  obtain ⟨s2, hAdlL, hMemL⟩ := deriveAdl_run_pub remOi rL' (room1.mono (by omega))
  obtain ⟨_, _, hStepL, _⟩ := deriveAdlU64_spec (room1.mono (by omega)) hAdlL
  have room2 : StackRoom s2 32 := hStepL.room_after (room1.mono (by omega))
  obtain ⟨sB, hAdlS, hMemS⟩ := deriveAdl_run_pub remOi rS' (room2.mono (by omega))
  obtain ⟨_, _, hStepS, _⟩ := deriveAdlU64_spec (room2.mono (by omega)) hAdlS
  have hStepB : StackStep s1 sB 16 := hStepL.trans hStepS
  have cB := (c1.stackOnly f hMemL).stackOnly f hMemS
  have roomB : StackRoom sB 24 := hStepB.room_after (room1.mono (by omega))
  have evalPrefix : ∀ {u : SvmState},
      (if bf = true then do
        Market.set_status m STATUS_WINDDOWN
        if (side == SIDE_LONG) = true then
          closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else do
        SolanaM.require (decide (M.oiLong - eff ≤ rL') && decide (M.oiShort - eff ≤ rS')) PErr.invalidParams
        Market.set_oiLong m (M.oiLong - eff)
        Market.set_oiShort m (M.oiShort - eff)
        Market.set_rawBasisLong m rL'
        Market.set_rawBasisShort m rS'
        let __do_lift ← deriveAdlU64 (M.oiLong - eff) rL'
        Market.set_adlLong m __do_lift
        let __do_lift_1 ← deriveAdlU64 (M.oiShort - eff) rS'
        Market.set_adlShort m __do_lift_1) sB = .ok () u →
      TypedLiqPhases.adlActive m side rawClose s = .ok () u := by
    intro u htail
    unfold TypedLiqPhases.adlActive
    refine bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.oiShort c.rm)
      (bind_step (fieldRun Market.rawBasisLong c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm) ?_)))
    rw [hMinOi,
      show (if (side == SIDE_LONG) = true then M.oiLong else M.oiShort) =
        (if side = SIDE_LONG then M.oiLong else M.oiShort) by simp,
      show (if (side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort) =
        (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) by simp]
    refine bind_step hPropRun ?_
    change (checkedSub64 M.rawBasisLong (if (side == SIDE_LONG) = true then rawClose else 0) >>= fun rL'1 =>
      checkedSub64 M.rawBasisShort (if (side == SIDE_SHORT) = true then rawClose else 0) >>= fun rS'1 => _) s1 = _
    rw [show (if (side == SIDE_LONG) = true then rawClose else 0) =
        (if side = SIDE_LONG then rawClose else 0) by simp,
      show (if (side == SIDE_SHORT) = true then rawClose else 0) =
        (if side = SIDE_SHORT then rawClose else 0) by simp]
    refine bind_step (checkedSub64_succeeds M.rawBasisLong _ _ s1 hrL)
      (bind_step (checkedSub64_succeeds M.rawBasisShort _ _ s1 hrS) ?_)
    dsimp only
    rw [show (if effProp < M.oiLong then effProp else M.oiLong) = eff from rfl,
      show (if (side == SIDE_LONG) = true then rL' else rS') = sameSideRem by simp [sameSideRem]]
    exact bind_step hAdlL (bind_step hAdlS (hBfEq ▸ htail))
  by_cases hbf : bf = true
  · obtain ⟨s4, hWd, hsp4, c4⟩ := ctx_set_Market_status f cB STATUS_WINDDOWN
    obtain ⟨t, hClose, hCloseStep, ct⟩ := close_wd_run_pub f c4 side rawClose
      ((roomB.mono (by omega)).of_sp_eq hsp4) (by simpa using hr)
    refine ⟨eff, t, evalPrefix (by
        simp only [hbf, ↓reduceIte]
        exact bind_step hWd hClose),
      ct.cc rfl (by simp [adlActiveM, bf, hbf]) rfl rfl,
      ((hPropStep.trans hStepB).trans ((StackStep.of_sp (StackStep.refl sB 0) hsp4).trans hCloseStep)).mono
        (by omega)⟩
  · have hbfF : bf = false := Bool.eq_false_iff.mpr hbf
    have hReq : (M.oiLong - eff <= rL' && M.oiShort - eff <= rS') = true := by
      dsimp only [rL', rS']
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEffLeOi),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hBal ▸ hEffLeOi)),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrL),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrS)]
      rcases hs with rfl | rfl
      · simp only [↓reduceIte, show SIDE_LONG ≠ SIDE_SHORT by decide, UInt64.toNat_zero, Nat.sub_zero] at hEffMul hr ⊢
        exact ⟨sub_oi_le_sub_raw hOiL (hEffEq ▸ hEffMul), by omega⟩
      · simp only [↓reduceIte, show SIDE_SHORT ≠ SIDE_LONG by decide, UInt64.toNat_zero, Nat.sub_zero] at hEffMul hr ⊢
        exact ⟨by omega, sub_oi_le_sub_raw hOiS (hEffEq ▸ hEffMul)⟩
    obtain ⟨s4, h4, hsp4, c4⟩ := ctx_set_Market_oiLong f cB (M.oiLong - eff)
    obtain ⟨s5, h5, hsp5, c5⟩ := ctx_set_Market_oiShort f c4 (M.oiShort - eff)
    obtain ⟨s6, h6, hsp6, c6⟩ := ctx_set_Market_rawBasisLong f c5 rL'
    obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_rawBasisShort f c6 rS'
    have room7 : StackRoom s7 16 := (roomB.mono (by omega)).of_sp_eq (by rw [hsp7, hsp6, hsp5, hsp4])
    obtain ⟨s8, hAdl1, hMem1⟩ := deriveAdl_run_pub (M.oiLong - eff) rL' (room7.mono (by omega))
    obtain ⟨_, _, hStep1, _⟩ := deriveAdlU64_spec (room7.mono (by omega)) hAdl1
    obtain ⟨s9, h9, hsp9, c9⟩ := ctx_set_Market_adlLong f (c7.stackOnly f hMem1) (wdAdl (M.oiLong - eff) rL')
    have room9 : StackRoom s9 8 := (hStep1.room_after (room7.mono (by omega))).of_sp_eq hsp9
    obtain ⟨s10, hAdl2, hMem2⟩ := deriveAdl_run_pub (M.oiShort - eff) rS' room9
    obtain ⟨_, _, hStep2, _⟩ := deriveAdlU64_spec room9 hAdl2
    obtain ⟨t, h11, hsp11, ct⟩ := ctx_set_Market_adlShort f (c9.stackOnly f hMem2) (wdAdl (M.oiShort - eff) rS')
    have hStepEnd : StackStep sB t 16 :=
      ((StackStep.of_sp (StackStep.refl sB 0) (by rw [hsp7, hsp6, hsp5, hsp4])).trans
        ((hStep1.trans (StackStep.of_sp (StackStep.refl s8 0) hsp9)).trans hStep2)).trans
        (StackStep.of_sp (StackStep.refl s10 0) hsp11)
    refine ⟨eff, t, evalPrefix (by
        simp only [hbfF, Bool.false_eq_true, ↓reduceIte]
        exact bind_step (guard hReq) (bind_step h4 (bind_step h5 (bind_step h6 (bind_step h7
          (bind_step hAdl1 (bind_step h9 (bind_step hAdl2 h11)))))))),
      ct.cc rfl (by simp [adlActiveM, bf, hbfF, rL', rS']) rfl rfl,
      ((hPropStep.trans hStepB).trans hStepEnd).mono (by omega)⟩

private theorem legSum_single_le {s : SvmState} {p : Ptr} (f : Leg → UInt64) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ Specs.legSum f s p := by
  have h := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun k => (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat) (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat] at h
  unfold Specs.legSum
  omega

private theorem legSum_pair_le {s : SvmState} {p : Ptr} (f : Leg → UInt64) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i) :
    (f (Leg.read s (legPtrAt p i))).toNat + (f (Leg.read s (legPtrAt p j))).toNat ≤ Specs.legSum f s p := by
  let g := fun k => (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat
  have a := list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have b := list_sum_map_split_mem ((List.range 8).erase i.toNat) (List.Nodup.erase _ List.nodup_range) g
    ((List.mem_erase_of_ne fun e => hne (UInt64.toNat_inj.mp e)).mpr (List.mem_range.mpr hj))
  simp only [g, UInt64.ofNat_toNat] at a b
  unfold Specs.legSum
  omega

theorem coherent_single_le_totals {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i : UInt64} (hi : i.toNat < 8) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat ≤ (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat ≤ (PortfolioHeader.read s p).totalIm.toNat :=
  ⟨coh.lockExact.symm ▸ legSum_single_le Leg.lockedMm hi,
   coh.mmExact.symm ▸ legSum_single_le Leg.cachedMm hi,
   coh.imExact.symm ▸ legSum_single_le Leg.cachedIm hi⟩

theorem coherent_leg_le_totals {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : j ≠ i) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p j)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat +
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤ (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat +
      (Leg.read s (legPtrAt p j)).cachedIm.toNat ≤ (PortfolioHeader.read s p).totalIm.toNat :=
  ⟨coh.lockExact.symm ▸ legSum_pair_le Leg.lockedMm hi hj hne,
   coh.mmExact.symm ▸ legSum_pair_le Leg.cachedMm hi hj hne,
   coh.imExact.symm ▸ legSum_pair_le Leg.cachedIm hi hj hne⟩

theorem activeLegCount_after_zero {s sPost : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8) (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true)
    (hzero : Leg.read sPost (legPtrAt p i) = zeroLeg)
    (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      Leg.read sPost (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLegCount sPost p + 1 = activeLegCount s p := by
  let fS : Nat → Nat := fun k => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  let fP : Nat → Nat := fun k => if legIsOpen (Leg.read sPost (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  have spS := list_sum_map_split_mem (List.range 8) List.nodup_range fS (List.mem_range.mpr hi)
  have spP := list_sum_map_split_mem (List.range 8) List.nodup_range fP (List.mem_range.mpr hi)
  have hS : fS i.toNat = 1 := by simp [fS, UInt64.ofNat_toNat, hopen]
  have hP : fP i.toNat = 0 := by simp [fP, UInt64.ofNat_toNat, hzero, show legIsOpen zeroLeg = false by decide]
  have hEr : ((List.range 8).erase i.toNat).map fP = ((List.range 8).erase i.toNat).map fS :=
    List.map_congr_left fun k hk => by
      have hk8 := List.mem_range.mp (List.mem_of_mem_erase hk)
      have heq := hoth (UInt64.ofNat k) (Specs.ofNat_lt8 hk8)
        (Specs.ofNat_ne hk8 fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hk))
      simp only [fP, fS, heq]
  change ((List.range 8).map fP).sum + 1 = ((List.range 8).map fS).sum
  rw [spS, spP, hS, hP, hEr]
  omega

theorem multiLeg_sibFacts_of_settled {d m p : Ptr} (pf : PFrame d m p)
    {mkt : AccountView} {pid slot trailStart trailCnt i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {s0 sIn u : SvmState} {D : Dex} {M M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (cu : Ctx s0 u d m p (legPtrAt p i) D M' H' L')
    (wU : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)))
    (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (hmData : m = AccountView.dataPtr mkt)
    (hmEq : hsib.mkt_j = mkt)
    (hmFields : M'.magic = M.magic ∧ M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧
      M'.lastOracleSlot = M.lastOracleSlot ∧ M'.maxStaleness = M.maxStaleness ∧
      M'.markPrice = M.markPrice ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
      M'.minMm = M.minMm ∧ M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
      M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort)
    (hmIn : Market.read sIn m = M)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    LiveMarketFacts p (legPtrAt p j) mkt pid slot u := by
  obtain ⟨hMag, hKL, hKS, hSlot, hStale, hMark, hImB', hMmB', hMinMm, hOiL, hOiS, hRawL, hRawS⟩ := hmFields
  obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
  have hmktU : Market.read u (AccountView.dataPtr mkt) = M' := hmData ▸ cu.rm
  have hmIn' : Market.read sIn (AccountView.dataPtr mkt) = M := hmData ▸ hmIn
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wU fun _ hx => legPtrAt_disj_op17Wall pf hi hj hne hx
  have hOwnU := memStackOr_readPubkey wU mktHdrValid.2.1 fun _ hx => mktHdr _ (Or.inr (Or.inl hx))
  have hPidU := memStackOr_readPubkey wU mktHdrValid.2.2.2 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inr hx)))
  have hLenU := memStackOr_readU64 wU mktHdrValid.2.2.1 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inl hx)))
  rw [hmEq] at own sz magic entry oracle post mm fits
  rw [hmIn'] at magic entry oracle post mm fits
  have hcachedIm : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat =
      newMarginNat (Leg.read sIn (legPtrAt p j)) M M.imBps := by
    simpa only [hmEq, hmIn'] using hsib.cachedImEq
  have hgeM : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm := UInt64.le_iff_toNat_le.mpr hMmB
  have hgeI : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm := UInt64.le_iff_toNat_le.mpr hImB
  have ⟨_, hmNew, hFits'⟩ := syncFits_transfer (L' := Leg.read sIn (legPtrAt p j)) (M' := M') (H' := H')
    fits rfl rfl hMark hMinMm hMmB' hImB' hOiL hOiS hRawL hRawS
    (by
      rw [ite_eq_left hgeM, UInt64.toNat_sub_of_le _ _ hgeM, ← mm]
      have := H'.totalMm.toNat_lt
      omega)
    (by
      rw [ite_eq_left hgeI, UInt64.toNat_sub_of_le _ _ hgeI, ← hcachedIm]
      have := H'.totalIm.toNat_lt
      omega) hLkB hCapB
  have hK : TypedGeneralLiveness.kSideOf (Leg.read sIn (legPtrAt p j)) M' =
      TypedGeneralLiveness.kSideOf (Leg.read sIn (legPtrAt p j)) M := by
    simp [TypedGeneralLiveness.kSideOf, hKL, hKS]
  have hOracle : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness := by
    rw [hSlot, hStale]
    exact oracle
  exact ⟨vl, hOwnU.trans (own.trans hPidU.symm), hLenU.trans sz,
    hmktU.symm ▸ hMag.symm ▸ magic, hLegU ▸ os, hLegU ▸ pos, hLegU ▸ bk,
    hLegU ▸ hmktU ▸ hK ▸ entry, hmktU.symm ▸ hOracle,
    hLegU ▸ hmktU ▸ hSlot ▸ post, hLegU ▸ hmktU ▸ (hmNew M'.mmBps) ▸ hMmB' ▸ mm,
    hLegU ▸ hmktU ▸ cu.rh ▸ hFits'⟩

theorem multiLeg_sibTrailFit_of_settled {d m p : Ptr}
    {mkt : AccountView} {pid slot trailStart trailCnt i j : UInt64}
    {sIn : SvmState} {H' : PortfolioHeader}
    (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    let Lj := Leg.read sIn (legPtrAt p j)
    let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
    (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat +
      newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
    (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat +
      newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
    Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧
    H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 := by
  have hgeM : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm := UInt64.le_iff_toNat_le.mpr hMmB
  have hgeI : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm := UInt64.le_iff_toNat_le.mpr hImB
  refine ⟨?_, ?_, hLkB, hCapB⟩
  · rw [ite_eq_left hgeM, UInt64.toNat_sub_of_le _ _ hgeM, ← hsib.facts.mm]
    have := H'.totalMm.toNat_lt
    omega
  · rw [ite_eq_left hgeI, UInt64.toNat_sub_of_le _ _ hgeI, ← hsib.cachedImEq]
    have := H'.totalIm.toNat_lt
    omega

/-- Mode 0 freshness prefix with arbitrary trailing accounts (`nAcc ≥ 7`). -/
def multiLegMode0Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView)
    (nAcc : UInt64) : SolanaM Ptr := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let tc := if nAcc > 7 then nAcc - 7 else 0
  let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 ts
  storeU64 freshCtx 32 tc
  pure freshCtx

private theorem multiLeg_mode0_setup {mkt : AccountView} {pid : Ptr} {tp : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49)
    (hcur : ∀ X, MemStackOr t X (fun _ => False) →
      (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tp else pure 0) X =
        .ok trailStart X) :
    multiLegMode0Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t) := by
  have lo := room.1
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  let t1 : SvmState := ({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt
  have c1 := hcur t1 (fun p hp => LeanSVM.Verify.WireAuto.CpiBufAuto.stackOnly_writeU64
    (s := { t with stackSp := t.stackSp - 8 }) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega) p hp)
  unfold multiLegMode0Setup
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step (TypedLiqMode1Exists.alloc_ok t 8 8 (by decide)) (bind_step (st _ _ 0 _) ?_)
  dsimp only
  rw [u64_add_0]
  by_cases htc : (if nAcc > 7 then nAcc - 7 else 0) > 0
  all_goals
    simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step (TypedLiqMode1Exists.alloc_ok _ 40 40 (by decide)) ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, t1, u64_add_0, writeU64_stackSp]

/-- Multi-leg Mode 0 liquidation preconditions directly tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
Supports arbitrary active legs (`1 ≤ activeLegCount ≤ 8`), trailing markets (`nAcc ≥ 7`),
pending PnL, capital, locked margin, market buffer, and liquidation fee bps. -/
structure MultiLegMode0Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 512
  trailRun : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tokProg else pure 0) u =
      .ok trailStart u
  pubkeys : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat
  loss : kSideOf L M < L.entryK
  lossCoversMm : L.cachedMm.toNat ≤ legLossNat L M
  fits : SyncFits L M H
  totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat
  bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat
  insMktFit : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  insDexFit : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  realMktFit : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  feeLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  balOi : M.oiLong = M.oiShort
  oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat
  oiShortLe : M.oiShort.toNat ≤ M.rawBasisShort.toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 7 then nAcc - 7 else 0) i j sIn
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact multi-leg Mode 0 outcome, including strict reduction of `rawBasis` and portfolio
`totalMm`, exact DEX/market/header updates, and preservation of all 7 sibling leg slots. -/
def MultiLegMode0Post {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s)
    (t : SvmState) : Prop :=
  let p := AccountView.dataPtr h.victim
  let sf := UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat))
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let mSettled := lossMkt h.M h.L.posPnl chg capDeb toWd
  1 ≤ activeLegCount h.sIn p ∧ activeLegCount h.sIn p ≤ 8 ∧
  activeLegCount t p + 1 = activeLegCount h.sIn p ∧
  Dex.read t (AccountView.dataPtr h.dex) = lossDex h.D h.M chg capDeb ∧
  (∃ eff, Market.read t (AccountView.dataPtr h.mkt) =
    { (if toWd then closeWdM mSettled h.L.side h.L.rawBasis
       else adlActiveM mSettled h.L.side h.L.rawBasis eff) with
      activeLegs := h.M.activeLegs - 1 }) ∧
  PortfolioHeader.read t p =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } ∧
  (PortfolioHeader.read t p).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read t (legPtrAt p h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt p j) = Leg.read h.sIn (legPtrAt p j))

/-- Core multi-leg Mode 0 preconditions keyed directly to positive target `cachedMm` and positive
live settlement shortfall (`L.posPnl + H.capital + L.lockedMm < legLossNat L M`). Shared between
`TypedLiqMultiLegExists.multiLeg_mode0_constructive_framed` and
`TypedLiqMultiLegComplete.multiLeg_mode0_constructive_framed`. -/
structure MultiLegMode0Core (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 512
  trailRun : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tokProg else pure 0) u =
      .ok trailStart u
  pubkeys : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  cachedPositive : 0 < L.cachedMm.toNat
  shortfallPos : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < legLossNat L M
  fits : SyncFits L M H
  totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat
  bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat
  insMktFit : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  insDexFit : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  realMktFit : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  feeLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  balOi : M.oiLong = M.oiShort
  oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat
  oiShortLe : M.oiShort.toNat ≤ M.rawBasisShort.toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 7 then nAcc - 7 else 0) i j sIn
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

def MultiLegMode0CorePost {input : Ptr} {s : SvmState} (h : MultiLegMode0Core input s)
    (t : SvmState) : Prop :=
  let p := AccountView.dataPtr h.victim
  let sf := UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat))
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let mSettled := lossMkt h.M h.L.posPnl chg capDeb toWd
  1 ≤ activeLegCount h.sIn p ∧ activeLegCount h.sIn p ≤ 8 ∧
  activeLegCount t p + 1 = activeLegCount h.sIn p ∧
  Dex.read t (AccountView.dataPtr h.dex) = lossDex h.D h.M chg capDeb ∧
  (∃ eff, Market.read t (AccountView.dataPtr h.mkt) =
    { (if toWd then closeWdM mSettled h.L.side h.L.rawBasis
       else adlActiveM mSettled h.L.side h.L.rawBasis eff) with
      activeLegs := h.M.activeLegs - 1 }) ∧
  PortfolioHeader.read t p =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } ∧
  (PortfolioHeader.read t p).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read t (legPtrAt p h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt p j) = Leg.read h.sIn (legPtrAt p j))

private theorem multiLeg_mode0_core_wire_prefix {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Core input s)
    {sf : UInt64} {t post : SvmState} {D' : Dex} {M' : Market} {nM nI : UInt64}
    (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) D' M'
      { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
                 totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
      { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
                 postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 })
    (next : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
          h.i h.L.side h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have sideBool := bne_iff_ne.mpr sideNe
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self,
    (show ((0 : UInt8) == 1) = false from rfl), Bool.false_eq_true]
  refine (Eq.mp ?_ next)
  congr 1
  simp only [multiLegMode0Setup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen,
    TypedLiqPhases.mode0Phase, TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool,
    Bool.true_or, ↓reduceIte, (show ((0 : UInt8) == 1) = false from rfl),
    (show ¬ (0 : UInt64) > 0 by decide), TypedLiqPhases.ite_bind_solana]
  all_goals rfl

/-- Shared constructive multi-leg Mode 0 liquidation from `MultiLegMode0Core`. -/
theorem multiLeg_mode0_core_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Core input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0CorePost h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  let d := AccountView.dataPtr h.dex
  let m := AccountView.dataPtr h.mkt
  let p := AccountView.dataPtr h.victim
  let tc := if h.nAcc > 7 then h.nAcc - 7 else 0
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hLockLe : h.L.lockedMm.toNat ≤ h.H.totalLockedMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.1
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.cachedPositive
  have hShortfallPos : h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat < legLossNat h.L h.M :=
    h.shortfallPos
  have hLoss : kSideOf h.L h.M < h.L.entryK := by
    by_cases losing : kSideOf h.L h.M < h.L.entryK
    · exact losing
    · have zero : legLossNat h.L h.M = 0 := by rw [legLossNat, ite_eq_right losing]
      omega
  obtain ⟨sf, t, nM, nI, settle, posSf, valSf, ct, stepSettle, valM, valI⟩ :=
    multiLeg_settleAndRefreshLeg_loss_exists h.frame h.idx h.slot h.reads (h.room.mono (by omega))
      sideNe h.risk hLoss h.activeMarket h.fits hShortfallPos h.totPnl hLockLe
      h.capDex h.bufDex h.insMktFit h.insDexFit h.realMktFit h.resDexFit
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let D1 := lossDex h.D h.M chg capDeb
  let M1 := lossMkt h.M h.L.posPnl chg capDeb toWd
  let H1 : PortfolioHeader :=
    { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
               totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
  let L1 : Leg :=
    { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
               lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
               postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 }
  have roomT : StackRoom t 456 := stepSettle.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  have aeq : freshSetupState h.mkt h.pid h.trailStart tc t = a := rfl
  obtain ⟨-, -, stepA, memA⟩ := freshSetup_exists h.mkt h.pid h.trailStart tc t (roomT.mono (by omega))
  rw [aeq] at stepA memA
  have wT : MemStackOr h.sIn t (Op17Wall d m p (legPtrAt p h.i)) := op17_wall_of_ctx f ct
  have setupM : multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc t = .ok a.stackSp a :=
    multiLeg_mode0_setup (roomT.mono (by omega)) fun X hX =>
      h.trailRun X (wT.trans_same (hX.weaken fun _ => False.elim))
  have ca := ct.stackOnly f (memA.weaken fun _ => False.elim)
  have hmFields :
      M1.magic = h.M.magic ∧ M1.marketId = h.M.marketId ∧ M1.dex = h.M.dex ∧
      M1.markPrice = h.M.markPrice ∧ M1.lastOracleSlot = h.M.lastOracleSlot ∧
      M1.maxStaleness = h.M.maxStaleness ∧ M1.imBps = h.M.imBps ∧ M1.mmBps = h.M.mmBps ∧
      M1.liqFeeBps = h.M.liqFeeBps ∧ M1.minMm = h.M.minMm ∧
      M1.oiLong = h.M.oiLong ∧ M1.oiShort = h.M.oiShort ∧
      M1.rawBasisLong = h.M.rawBasisLong ∧ M1.rawBasisShort = h.M.rawBasisShort ∧
      M1.kLong = h.M.kLong ∧ M1.kShort = h.M.kShort ∧ M1.activeLegs = h.M.activeLegs ∧
      M1.status = (if toWd then STATUS_WINDDOWN else h.M.status) :=
    lossMkt_margin_fields h.M h.L.posPnl chg capDeb toWd
  obtain ⟨hMagic, -, -, hMark, hSlot, hStale, hImBps, hMmBps, hFeeBps, hMinMm,
    hOiL, hOiS, hRawL, hRawS, hKL, hKS, hLegs, hSt⟩ := hmFields
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64 :=
    valM.symm ▸ h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64 :=
    valI.symm ▸ h.fits.2.2.2.2.2.2.1
  have hBackMm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := tot_back _ nM hfmFit
  have hBackIm : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := tot_back _ nI hfiFit
  have ⟨hEffL1, hNewL1, hfitT⟩ := syncFits_transfer (L' := L1) (M' := M1) (H' := H1) h.fits rfl rfl
    hMark hMinMm hMmBps hImBps hOiL hOiS hRawL hRawS (hBackMm ▸ h.fits.2.2.2.2.2.1) (hBackIm ▸ h.fits.2.2.2.2.2.2.1)
    (Nat.zero_le _) (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    change (Leg.read h.sIn (legPtrAt p h.i)).lockedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤
        (PortfolioHeader.read h.sIn p).totalLockedMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p h.i)).cachedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤
        (PortfolioHeader.read h.sIn p).totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p h.i)).cachedIm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤
        (PortfolioHeader.read h.sIn p).totalIm.toNat at h2
    rw [h.reads.rl, h.reads.rh] at h2
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    dsimp only [H1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]
      omega
    · rw [UInt64.toNat_zero, Nat.zero_add]
      exact (h.H.totalLockedMm - h.L.lockedMm).toNat_lt
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p h.i) a.stackSp h.slot u) := fun u hb => by
    obtain ⟨u0, u8, u16, -, -, uhead, wAu⟩ := freshSetup_below_reads (roomT.mono (by omega)) hb
    rw [aeq] at u0 u8 u16 wAu
    have wU := (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
    have cu : Ctx h.sIn u d m p (legPtrAt p h.i) D1 M1 H1 L1 := ca.stackOnly f wAu
    obtain ⟨own, sz, mkey⟩ := h.pubkeys u wU
    have factsT := liveFacts cu f.vl (pid := u.readU64 a.stackSp) (slot := h.slot)
      (u0.symm ▸ own) sz (hMagic ▸ h.magic) sideNe h.risk rfl
      (by simp only [L1, TypedGeneralLiveness.kSideOf, hKL, hKS]) (hSlot.symm ▸ rfl)
      (hSlot.symm ▸ hStale.symm ▸ h.fresh) (by simp only [L1, hNewL1, hMmBps, valM]) hfitT
    exact ⟨suppliedOf h.mkt h.nonzero factsT u16 u8 uhead (mkey.trans (congrArg Leg.market cu.rl.symm))⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists h.frame h.idx ct
    wT (roomT := roomT.mono (by omega)) (rem := 152) rfl hTargetSup h.siblings
    (fun j hj hne hsib hmEq u hbu => by
      obtain ⟨-, -, -, -, -, -, wAu⟩ := freshSetup_below_reads (roomT.mono (by omega)) hbu
      rw [aeq] at wAu
      have wU := (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibFacts_of_settled h.frame h.idx hj hne (ca.stackOnly f wAu) wU hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        h.reads.rm h.mktHdr h.mktHdrValid hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    (fun j hj hne hsib _ =>
      let hb1 := h1Bound j hj hne
      multiLeg_sibTrailFit_of_settled hsib hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    h.mktHdr h.mktHdrValid
  obtain ⟨effFee, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L1 sideNe h.risk (roomB.mono (by omega))
  have roomE : StackRoom e 144 := effStep.1.room_after (roomB.mono (by omega))
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ := mulDiv64Ceil_succeeds_full effFee M1.markPrice POS_SCALE e
    (by decide) ((hEffL1 ▸ effVal).symm ▸ hMark.symm ▸ h.fits.1) (roomE.mono (by omega))
  have cv := (cb.stackOnly f effStep.2.1).stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 136 := notStep.room_after (roomE.mono (by omega))
  have hFeeProd : notional.toNat * M1.liqFeeBps.toNat / BPS_DEN.toNat < 2 ^ 64 := by
    rw [hFeeBps]
    have hmul : notional.toNat * h.M.liqFeeBps.toNat ≤ BPS_DEN.toNat * notional.toNat := by
      rw [Nat.mul_comm BPS_DEN.toNat notional.toNat]
      exact Nat.mul_le_mul_left notional.toNat h.feeLe
    exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul hmul) notional.toNat_lt
  obtain ⟨maxFee, vf, feeRun, _, _, feeStep, feeMem, _⟩ :=
    mulDiv64_succeeds_full notional M1.liqFeeBps BPS_DEN v (by decide) hFeeProd (roomV.mono (by omega))
  have cvf := cv.stackOnly f (memStackOr_false_of_stack feeMem)
  have roomVf : StackRoom vf 128 := feeStep.room_after (roomV.mono (by omega))
  have hM1Raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat := by
    simpa only [L1, hRawL, hRawS] using h.rawFits
  obtain ⟨effAdl, mClosed, sMid, phaseRun, cMid, hClosedEq, stepMid⟩ : ∃ effAdl mClosed sMid,
      (if M1.status == STATUS_WINDDOWN then
         if h.L.side == SIDE_LONG then
           closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff h.L.rawBasis true
         else
           closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff h.L.rawBasis true
       else TypedLiqPhases.adlActive m h.L.side h.L.rawBasis) vf = .ok () sMid ∧
      Ctx h.sIn sMid d m p (legPtrAt p h.i) D1 mClosed H1 L1 ∧
      mClosed = (if toWd then closeWdM M1 h.L.side h.L.rawBasis else adlActiveM M1 h.L.side h.L.rawBasis effAdl) ∧
      StackStep vf sMid 48 := by
    by_cases hwd : toWd = true
    · obtain ⟨sMid, hClose, hStepC, cMid⟩ :=
        close_wd_run_pub f cvf h.L.side h.L.rawBasis (roomVf.mono (by omega)) hM1Raw
      refine ⟨0, closeWdM M1 h.L.side h.L.rawBasis, sMid, ?_, cMid, by simp [hwd], hStepC.mono (by omega)⟩
      rw [show M1.status = STATUS_WINDDOWN by simp [hSt, hwd], ite_eq_left (by decide)]
      exact hClose
    · have hwdF : toWd = false := Bool.eq_false_iff.mpr hwd
      obtain ⟨effAdl, sMid, hAdl, cMid, hStepA⟩ := multiLeg_adlActive_exists h.frame h.idx cvf
        (roomVf.mono (by omega)) h.L.side h.openLeg h.L.rawBasis hM1Raw
        (hOiL.trans (h.balOi.trans hOiS.symm)) (hOiL.symm ▸ hRawL.symm ▸ h.oiLongLe)
        (hOiS.symm ▸ hRawS.symm ▸ h.oiShortLe)
      refine ⟨effAdl, adlActiveM M1 h.L.side h.L.rawBasis effAdl, sMid, ?_, cMid, by simp [hwdF], hStepA⟩
      have hstAct : M1.status = STATUS_ACTIVE := by simp [hSt, hwdF, h.activeMarket]
      rw [ite_eq_right (hstAct.symm ▸ by decide)]
      exact hAdl
  have roomMid : StackRoom sMid 80 := stepMid.room_after (roomVf.mono (by omega))
  have hmClosedFields : mClosed.activeLegs = M1.activeLegs ∧ mClosed.minMm = M1.minMm := by
    rw [hClosedEq]
    split
    · unfold closeWdM
      split
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨(adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).1,
        (adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).2.1⟩
  obtain ⟨sPost, debRun, dexPost, mktPost, hdrPost, legPost, othPost, wallPost⟩ :=
    multiLeg_debitFreeK_exists h.frame h.idx h.slot cMid (roomMid.mono (by omega))
      h.activeLeg rfl (Nat.zero_le _) (hmClosedFields.1.symm ▸ hLegs.symm ▸ h.count)
      (hmClosedFields.2.symm ▸ hMinMm.symm ▸ hBackMm.symm ▸ h.mm)
      (hmClosedFields.2.symm ▸ hMinMm.symm ▸ hBackIm.symm ▸ h.im)
      (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have sfPos : sf > 0 := UInt64.lt_iff_toNat_lt.mpr posSf
  have sfBool : decide (sf > 0) = true := decide_eq_true sfPos
  have after : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop p ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt p h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot)) t = .ok () sPost := by
    refine bind_step setupM (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero, sfBool, Bool.true_or]
    refine bind_step (guard rfl) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm)
      (bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step feeRun ?_))))))
    rw [ite_eq_right (fun hn => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp hn))]
    unfold TypedLiqPhases.liqFeeThen TypedLiqPhases.mode0Phase
    refine bind_step (fieldRun Market.status cvf.rm) ?_
    rw [← TypedLiqPhases.ite_bind_solana, ← TypedLiqPhases.ite_bind_solana]
    exact bind_step phaseRun debRun
  have run := multiLeg_mode0_core_wire_prefix h sfPos settle ct after
  have hHdrEq : PortfolioHeader.read sPost p =
      { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
                 totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } := by
    rw [hdrPost, hBackMm, hBackIm]
    simp only [H1, L1, UInt64.zero_add, UInt64.sub_zero]
  have hMmDropStrict : (PortfolioHeader.read sPost p).totalMm.toNat < h.H.totalMm.toNat := by
    rw [hHdrEq]
    have hge := UInt64.le_iff_toNat_le.mpr hMmLe
    rw [ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
    omega
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt p h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  have hSfEq : sf = UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat)) :=
    UInt64.toNat_inj.mp (valSf.trans (Nat.mod_eq_of_lt (valSf ▸ sf.toNat_lt)).symm)
  have disp : Core.dispatch input s = .ok () sPost := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact run
  exact ⟨sPost, run, disp,
    ⟨activeLegCount_pos_of_open h.idx hOpenIn, activeLegCount_le_8 h.sIn p,
     activeLegCount_after_zero h.idx hOpenIn legPost othPost, by rw [dexPost, ← hSfEq],
     ⟨effAdl, by rw [mktPost, hmClosedFields.1, hLegs, hClosedEq, ← hSfEq]⟩, hHdrEq, hMmDropStrict,
     legPost, legPost.symm ▸ h.risk, othPost⟩, wallPost⟩

/-- Constructive multi-leg Mode 0 liquidation (`mode = 0`) with explicit `Op17Wall` frame. -/
theorem multiLeg_mode0_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  have hTargetBreach := target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.reads.rl ▸ hTargetBreach.2.1
  have hUnderMm : h.H.capital.toNat + h.L.lockedMm.toNat + h.L.posPnl.toNat < h.L.cachedMm.toNat :=
    h.reads.rh ▸ h.reads.rl ▸ hTargetBreach.2.2
  have hShortfallPos : h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat < legLossNat h.L h.M := by
    have := h.lossCoversMm
    omega
  exact multiLeg_mode0_core_framed
    { dex := h.dex, mkt := h.mkt, victim := h.victim, liqTok := h.liqTok, mint := h.mint
      vault := h.vault, tokProg := h.tokProg, ix := h.ix, pid := h.pid, sIn := h.sIn
      nAcc := h.nAcc, trailStart := h.trailStart, D := h.D, M := h.M, H := h.H, L := h.L
      i := h.i, slot := h.slot, unpack := h.unpack, num := h.num, mode := h.mode, qty := h.qty
      checks := h.checks, marketDex := h.marketDex, victimDex := h.victimDex
      vaultMint := h.vaultMint, distinct := h.distinct, statusRead := h.statusRead
      clock := h.clock, oracle := h.oracle, scan := h.scan, marketKey := h.marketKey
      frame := h.frame, idx := h.idx, reads := h.reads, room := h.room, trailRun := h.trailRun
      pubkeys := h.pubkeys, nonzero := h.nonzero, mktHdr := h.mktHdr, mktHdrValid := h.mktHdrValid
      activeMarket := h.activeMarket, magic := h.magic, fresh := h.fresh, activeLeg := h.activeLeg
      openLeg := h.openLeg, risk := h.risk, liveOi := h.liveOi, coherent := h.coherent
      cachedPositive := hPosCachedMm, shortfallPos := hShortfallPos, fits := h.fits
      totPnl := h.totPnl, capDex := h.capDex, bufDex := h.bufDex, insMktFit := h.insMktFit
      insDexFit := h.insDexFit, realMktFit := h.realMktFit, resDexFit := h.resDexFit
      feeLe := h.feeLe, rawFits := h.rawFits, balOi := h.balOi, oiLongLe := h.oiLongLe
      oiShortLe := h.oiShortLe, count := h.count, mm := h.mm, im := h.im, siblings := h.siblings
      parse := h.parse, ixLen := h.ixLen, opcode := h.opcode }

/-- Multi-leg Mode 0 constructive liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode0_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost := by
  obtain ⟨t, handler, disp, post, _⟩ := multiLeg_mode0_constructive_framed h
  exact ⟨t, handler, disp, post⟩

theorem u64_cases8 {j : UInt64} (hj : j.toNat < 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  simp only [← UInt64.toNat_inj]
  change j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
    j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7
  omega

/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Underwater Mode 0 Chain Witness -/

section TwoLegWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.FrameAuto (slotSize)
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain

def witSlot : UInt64 := 100
private def witPid : Pubkey := ⟨10, 0, 0, 0⟩
private def witDexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def witM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def witPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def witLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def witMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def witVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
private def witM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def witOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩

def witSparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

theorem witSparseBytes_size (n : Nat) (cells : List (Nat × UInt8)) :
    (witSparseBytes n cells).size = n := by
  simp [witSparseBytes, ByteArray.size]

def witU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

def witU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

def witPubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  witU64 off k.w0 ++ witU64 (off + 8) k.w1 ++ witU64 (off + 16) k.w2 ++ witU64 (off + 24) k.w3

private def witDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat witMintKey ++
    witPubkey Dex.vaultPdaOff.toNat witVaultKey ++
    witU64 Dex.totalCapitalOff.toNat 200 ++
    witU64 Dex.totalBufferOff.toNat 10)

private def witMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat witDexKey ++
    witU64 Market.markPriceOff.toNat 10000 ++
    witU64 Market.lastOracleSlotOff.toNat witSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

private def witPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 150 ++
    witPubkey PortfolioHeader.dexOff.toNat witDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat witOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 0 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 400 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) witM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) (1001 * K_SCALE) ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 200 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) witSlot ++
    witU64 (144 + Leg.lockedMmOff.toNat) 50 ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) witM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 200 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) witSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

private def witDexAcct : ChainAcct := WitnessAuto.mkAcct witDexKey witPid 1 witDexData
private def witM0Acct : ChainAcct := WitnessAuto.mkAcct witM0Key witPid 1 (witMktData 1)
private def witM1Acct : ChainAcct := WitnessAuto.mkAcct witM1Key witPid 1 (witMktData 2)
private def witPflAcct : ChainAcct := WitnessAuto.mkAcct witPflKey witPid 1 witPflData
private def witEmptyAcct (k : Pubkey) : ChainAcct := WitnessAuto.mkAcct k splTokenProgId 1 ByteArray.empty

abbrev witMetas : List TxAccMeta :=
  [⟨witDexKey, true⟩, ⟨witM0Key, true⟩, ⟨witPflKey, true⟩, ⟨witLiqTokKey, true⟩,
   ⟨witMintKey, false⟩, ⟨witVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨witM1Key, false⟩]

def witChain : Chain :=
  WitnessAuto.mkChain witSlot
    [witDexAcct, witM0Acct, witPflAcct, witEmptyAcct witLiqTokKey,
     witEmptyAcct witMintKey, witEmptyAcct witVaultKey, witEmptyAcct splTokenProgId, witM1Acct]

private theorem witDex_size : witDexData.size = Dex.size.toNat := by
  simp [witDexData, witSparseBytes_size, Dex.size]
private theorem witMkt_size (mid : UInt64) : (witMktData mid).size = Market.size.toNat := by
  simp [witMktData, witSparseBytes_size, Market.size]
private theorem witPfl_size : witPflData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl

/-- Generic `LocalTxSetup` builder for a `WitnessAuto.mkChain` fixture. -/
theorem mkChain_localTxSetup {slot : UInt64} {accts : List ChainAcct}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hSz : ∀ a ∈ accts, a.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hLen : metas.length ≤ MAX_TX_ACCOUNTS) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hNodup : (metas.map TxAccMeta.key).Nodup) :
    LocalTxSetup (WitnessAuto.mkChain slot accts) metas sg ix pid :=
  LocalTxSetup.ofLookups (fun _ _ a ha => hSz a (List.mem_of_find?_eq_some ha)) hLen hIx hNodup

theorem witSetup : LocalTxSetup witChain witMetas [] liqMode0Ix witPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq witDex_size) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq (witMkt_size 1)) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq witPfl_size) (by decide)
    · decide
    · decide
    · decide
    · decide
    · exact Nat.le_trans (Nat.le_of_eq (witMkt_size 2)) (by decide))
    (by decide) (by decide) (by decide)

/-- Generic header-field `SpanValid` for any non-duplicate slot in a `TxSlotBundle`. -/
theorem slotHdrSpan {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt) (j : Fin n)
    {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88) : SpanValid (b.slotPtr j.val + off) w := by
  have hf := (facts j).fits
  have ha := (facts j).above
  have hnw : (b.slotPtr j.val + off).toNat = (b.slotPtr j.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

/-- Generic dirty-slot progId disjointness. -/
theorem bundle_dirty_disj_progId {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (hnd : b.nonDup i = true) {dirty : List Nat} {x : Ptr}
    (hx : inSpan b.progIdPtr 32 x) : ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, _, nj, hj⟩
  have bj := b.disj_progId nj
  have ij := b.slot_info nj
  have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  change b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hj
  change (b.dataPtr j.val).toNat = _ at dp
  have := b.slot_info hnd
  omega

/-- Generic dirty-slot header-field disjointness. -/
theorem bundle_dirty_disj_slotField {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {k : Fin n} (hnd : b.nonDup k = true) {dirty : List Nat} {off w : UInt64}
    (hw : off.toNat + w.toNat ≤ 88) {x : Ptr} (hx : inSpan (b.slotPtr k.val + off) w x) :
    ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hnw : (b.slotPtr k.val + off).toNat = (b.slotPtr k.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine hdr_disj_dirty b hnd dirty x ?_
  change (b.slotPtr k.val + off).toNat ≤ x.toNat ∧
    x.toNat < (b.slotPtr k.val + off).toNat + w.toNat at hx
  change (b.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr k.val).toNat + (88 : UInt64).toNat
  have h88 : (88 : UInt64).toNat = 88 := rfl
  omega

/-- Generic dirty-slot non-dirty data disjointness. -/
theorem bundle_dirty_disj_data {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {k : Fin n} (hnd : b.nonDup k = true) {dirty : List Nat} (hk : k.val ∉ dirty) {w : UInt64}
    (hw : w.toNat ≤ (b.acct k).data.size) {x : Ptr} (hx : inSpan (b.dataPtr k.val) w x) :
    ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, hjd, hjnd, hjIn⟩
  have hne : k ≠ j := fun e => hk (e ▸ hjd)
  have hd := b.disj_data hne hnd hjnd
  have hJ := b.slot_info hjnd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSzK : (b.acct k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta k) (List.getElem_mem (Nat.lt_of_lt_of_le k.isLt b.hLen))
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have nwJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct j).data.size + 10240 := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
  have nwK : (UInt64.ofNat (b.acct k).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct k).data.size + 10240 := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
  unfold spansDisjoint at hd
  rw [nwJ, nwK] at hd
  change (b.dataPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr k.val).toNat + w.toNat at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hjIn
  omega

/-- Generic `Op17Wall` containment in `b.inDirtyDataSlots [0, 1, 2]`. -/
theorem op17Wall_sub_dirty012 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (h3 : 3 ≤ n) (nd0 : b.nonDup ⟨0, by omega⟩ = true)
    (nd1 : b.nonDup ⟨1, by omega⟩ = true) (nd2 : b.nonDup ⟨2, by omega⟩ = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size)
    {x : Ptr} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  have mk (j : Fin n) (hj : j.val ∈ [0, 1, 2]) (hnd : b.nonDup j = true) {w : UInt64}
      (hw : w.toNat ≤ (b.acct j).data.size) (hin : inSpan (b.dataPtr j.val) w x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    ⟨j, hj, hnd, hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_trans hw (Nat.le_add_right ..)) _)⟩
  rcases hx with hd | hm | hp | hl
  · exact mk ⟨0, by omega⟩ (by simp) nd0 ds hd
  · exact mk ⟨1, by omega⟩ (by simp) nd1 ms hm
  · exact mk ⟨2, by omega⟩ (by simp) nd2 (Nat.le_trans (by decide) fs) hp
  · apply mk ⟨2, by omega⟩ (by simp) nd2 fs
    change (legPtrAt (b.dataPtr 2) 0).toNat ≤ x.toNat ∧
      x.toNat < (legPtrAt (b.dataPtr 2) 0).toNat + 104 at hl
    rw [legPtrAt_toNat pf (by decide : (0 : UInt64).toNat < 8)] at hl
    change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
    have h0n : (0 : UInt64).toNat = 0 := rfl
    omega

/-- Evaluate any 8-slot leg sum when legs 0 and 1 are concrete and slots 2..7 are `zeroLeg`. -/
theorem legSum_two {s : SvmState} {p : Ptr} {L0 L1 : Leg}
    (h0 : Leg.read s (legPtrAt p 0) = L0) (h1 : Leg.read s (legPtrAt p 1) = L1)
    (hZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read s (legPtrAt p j) = zeroLeg)
    (f : Leg → Nat) :
    ((List.range 8).map fun j => f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).sum =
      f L0 + f L1 + 6 * f zeroLeg := by
  have hRange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hRange8]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, h0, h1,
    hZ (UInt64.ofNat 2) (by decide) (by decide), hZ (UInt64.ofNat 3) (by decide) (by decide),
    hZ (UInt64.ofNat 4) (by decide) (by decide), hZ (UInt64.ofNat 5) (by decide) (by decide),
    hZ (UInt64.ofNat 6) (by decide) (by decide), hZ (UInt64.ofNat 7) (by decide) (by decide)]
  omega

/-- Generic `PortfolioMarginCoherent` for a two-leg portfolio with slots 2..7 equal to `zeroLeg`. -/
theorem portfolioMarginCoherent_two {s : SvmState} {p : Ptr} {H : PortfolioHeader} {L0 L1 : Leg}
    (rh : PortfolioHeader.read s p = H)
    (h0 : Leg.read s (legPtrAt p 0) = L0) (h1 : Leg.read s (legPtrAt p 1) = L1)
    (hZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read s (legPtrAt p j) = zeroLeg)
    (hLock : H.totalLockedMm.toNat = L0.lockedMm.toNat + L1.lockedMm.toNat)
    (hMm : H.totalMm.toNat = L0.cachedMm.toNat + L1.cachedMm.toNat)
    (hIm : H.totalIm.toNat = L0.cachedIm.toNat + L1.cachedIm.toNat)
    (hOpen0 : ¬ (L0.active = 0 ∨ L0.side = SIDE_FLAT ∨ L0.rawBasis = 0))
    (hOpen1 : ¬ (L1.active = 0 ∨ L1.side = SIDE_FLAT ∨ L1.rawBasis = 0)) :
    PortfolioMarginCoherent s p := by
  refine ⟨?_, ?_, ?_, fun j hj hdisj => ?_⟩
  · unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum
    rw [rh, legSum_two h0 h1 hZ (fun L => L.lockedMm.toNat)]
    exact hLock
  · unfold sumCachedMm Specs.legSum
    rw [rh, legSum_two h0 h1 hZ (fun L => L.cachedMm.toNat)]
    exact hMm
  · unfold sumCachedIm Specs.legSum
    rw [rh, legSum_two h0 h1 hZ (fun L => L.cachedIm.toNat)]
    exact hIm
  · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0] at hdisj
      exact absurd hdisj hOpen0
    · rw [h1] at hdisj
      exact absurd hdisj hOpen1
    all_goals
      rw [hZ _ (by decide) (by decide)]
      decide

/-- Generic `SiblingMarketAt` for a 2-leg witness whose sibling leg 1 lives on trailing slot `sIdx`. -/
def twoLeg_siblingMarketAt {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (nd : ∀ j : Fin n, b.nonDup j = true) (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt)
    (sIdx : Fin n) (hsGe : 3 ≤ sIdx.val) (hnLt : 3 ≤ n)
    {clk : SvmState} {slot : UInt64} {D : Dex} {M1 : Market} {H : PortfolioHeader} {L1 : Leg}
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (clockFrame : MemStackOr b.sPre clk (fun _ => False))
    (wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x → b.inDirtyDataSlots [0, 1, 2] x)
    (rd : Dex.read clk (b.dataPtr 0) = D) (rh : PortfolioHeader.read clk (b.dataPtr 2) = H)
    (leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = L1)
    (legZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat →
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg)
    (mkt1Clk : Market.read clk (b.dataPtr sIdx.val) = M1)
    (ms1 : Market.size.toNat ≤ (b.acct sIdx).data.size)
    (hSzS : (b.acct sIdx).data.size = Market.size.toNat)
    (hOwnS : (b.acct sIdx).owner = pid)
    (hKey1 : L1.market = b.key sIdx) (hKeyNe : b.key sIdx ≠ b.key ⟨1, by omega⟩)
    (hSideNe : L1.side ≠ SIDE_FLAT)
    (hMktMagic : M1.magic = MAGIC_MARKET) (hBk : L1.bankruptMark = 0)
    (hFresh : (if slot ≥ M1.lastOracleSlot then slot - M1.lastOracleSlot else 0) ≤ M1.maxStaleness)
    (hRefresh : L1.lastRefreshSlot = slot)
    (hEntry : L1.entryK = TypedGeneralLiveness.kSideOf L1 M1)
    (hPostOracle : L1.postOracle = if M1.lastOracleSlot == slot then 1 else 0) (hRaw : 0 < L1.rawBasis.toNat)
    (hMm : L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps)
    (hIm : L1.cachedIm.toNat = newMarginNat L1 M1 M1.imBps)
    (hFits : SyncFits L1 M1 H) :
    ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      let lj := Leg.read clk (legPtrAt (b.dataPtr 2) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.slotPtr 1)
        b.progIdPtr slot (b.slotPtr sIdx.val) 1 0 j clk := by
  intro j hj hne lj hact _
  by_cases h0 : j = 0
  · exact absurd h0 hne
  by_cases h1 : j = 1
  · subst h1
    have aboveS : STACK_MEM_HI.toNat ≤ (b.slotPtr sIdx.val).toNat := (facts sIdx).above
    have fitsS : (b.slotPtr sIdx.val).toNat + 88 + (b.acct sIdx).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts sIdx).fits
    have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hnzS : b.slotPtr sIdx.val ≠ 0 := fun e => by
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      rw [e] at aboveS
      omega
    have liftClk : MemStackOr b.sPre clk (b.inDirtyDataSlots [0, 1, 2]) :=
      clockFrame.weaken fun _ hf => hf.elim
    have hdrI (k : Fin n) :=
      b.slot_hdr_info_of_unchanged (nd k) (b.hdr_unchanged_of_inDirtyDataSlots liftClk (nd k))
    have hkEq1 : readPubkey clk (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = b.key sIdx :=
      (congrArg Leg.market leg1Eq).trans hKey1
    have hkM0 : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = b.key ⟨1, by omega⟩ :=
      (hdrI ⟨1, by omega⟩).1
    have hkMS : readPubkey clk (AccountView.keyPtr (b.slotPtr sIdx.val)) = b.key sIdx :=
      (hdrI sIdx).1
    have hFind1 : findMktInTrailLoop (b.slotPtr sIdx.val)
        (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) 1 clk = .ok (b.slotPtr sIdx.val) clk := by
      unfold findMktInTrailLoop
      simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
      have hmS : clk.mem (b.slotPtr sIdx.val) = ABI.nonDupMarker :=
        (clockFrame (b.slotPtr sIdx.val)
          (not_or_intro (Nat.not_lt.mpr aboveS) (fun hf => hf))).trans (facts sIdx).marker
      refine bind_step (congrArg (fun x => SvmStep.ok x clk) hmS) ?_
      simp only [beq_self_eq_true, ↓reduceIte]
      exact bind_step (fwd_pubkeyEq_true _ _ clk (hkMS.trans hkEq1.symm)).run rfl
    have hSafe1 : TrailCursorsSafe clk
        (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))
        (b.slotPtr sIdx.val) 1 :=
      ⟨aboveS, by omega, fun x hx hwl => bundle_dirty_disj_slotField b (nd sIdx) (off := 0) (w := 88)
        (by decide) (by rwa [u64_add_0]) (wall012 hwl), b.slotPtr (sIdx.val + 1),
        nextCursor_congr clockFrame aboveS (by omega) (fun _ _ hf => hf)
          ((nextCursor_chain_ok b).1 sIdx.val sIdx.isLt), trivial⟩
    have hDisjS : ∀ x, (inSpan (AccountView.dataPtr (b.slotPtr sIdx.val)) Market.size x ∨
        inSpan (AccountView.keyPtr (b.slotPtr sIdx.val)) 32 x ∨
        inSpan (AccountView.ownerPtr (b.slotPtr sIdx.val)) 32 x ∨
        inSpan (b.slotPtr sIdx.val + ABI.accDataLenOffset) 8 x) →
        ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      intro x hx hwl
      rcases hx with hdS | hkS | hoS | hlS
      · exact bundle_dirty_disj_data b (nd sIdx) (dirty := [0, 1, 2])
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            omega) ms1 hdS (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accKeyOffset) (w := 32)
          (by decide) hkS (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accOwnerOffset) (w := 32)
          (by decide) hoS (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accDataLenOffset) (w := 8)
          (by decide) hlS (wall012 hwl)
    have spM1 : SpanValid (b.dataPtr sIdx.val) Market.size := (facts sIdx).dataSpan.mono (by
      change Market.size.toNat ≤ (UInt64.ofNat (b.acct sIdx).data.size).toNat
      rw [hSzS, show Market.size.toNat = 464 from rfl]
      decide)
    have hLenS : clk.readU64 (b.slotPtr sIdx.val + ABI.accDataLenOffset) = Market.size := by
      have hl := (hdrI sIdx).2.2.1
      rw [hSzS] at hl
      exact hl.trans rfl
    have hPidClk : readPubkey clk b.progIdPtr = pid := bundle_progId_stable b liftClk (nd sIdx)
    have hFacts1 : LiveMarketFacts (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1)
        (b.slotPtr sIdx.val) b.progIdPtr slot clk :=
      liveFacts ⟨rd, mkt1Clk, rh, leg1Eq, MemStackOr.refl _ _⟩ (pf.leg (by decide)).vl
        (((hdrI sIdx).2.1).trans (hOwnS.trans hPidClk.symm))
        hLenS hMktMagic hSideNe hRaw hBk hEntry hPostOracle hFresh hMm hFits
    refine ⟨b.slotPtr sIdx.val, hnzS,
      Or.inr ⟨fun e => hKeyNe ((hkMS.symm.trans (congrArg (fun p =>
          readPubkey clk (AccountView.keyPtr p)) e)).trans hkM0),
        fun e => hKeyNe ((hkEq1.symm.trans e.symm).trans hkM0),
        by decide, hFind1, hSafe1, hDisjS⟩,
      spM1, slotHdrSpan b facts sIdx (off := ABI.accKeyOffset) (w := 32) (by decide),
      slotHdrSpan b facts sIdx (off := ABI.accOwnerOffset) (w := 32) (by decide),
      slotHdrSpan b facts sIdx (off := ABI.accDataLenOffset) (w := 8) (by decide),
      leg1Eq.symm ▸ hRefresh, hFacts1, by
        change (Leg.read clk (legPtrAt (b.dataPtr 2) 1)).cachedIm.toNat =
          newMarginNat (Leg.read clk (legPtrAt (b.dataPtr 2) 1))
            (Market.read clk (b.dataPtr sIdx.val)) (Market.read clk (b.dataPtr sIdx.val)).imBps
        rw [leg1Eq, mkt1Clk]
        exact hIm⟩
  · exfalso
    have hj2 : 2 ≤ j.toNat := by
      have hjn0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have hjn1 : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
      omega
    dsimp only [lj] at hact
    rw [legZ j hj hj2] at hact
    exact hact rfl

private def witDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := witMintKey, vaultPda := witVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 0, totalCapital := 200, totalInsurance := 0, totalResidual := 0,
    totalRewards := 0, totalBuffer := 10 }

private def witMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := witDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := witSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 0,
    insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def witHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 150,
    dex := witDexKey, owner := witOwnerKey, capital := 0, totalMm := 200, totalIm := 400,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def witL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := witM0Key, rawBasis := POS_SCALE, entryK := 1001 * K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := witSlot, lockedMm := 50 }

private def witL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := witM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := witSlot, lockedMm := 100 }

private theorem witDex_read_eq : Dex.readBytes witDexData = witDVal := by decide +kernel
private theorem witM0_read_eq : Market.readBytes (witMktData 1) = witMVal 1 := by decide +kernel
private theorem witM1_read_eq : Market.readBytes (witMktData 2) = witMVal 2 := by decide +kernel
private theorem witH_read_eq : PortfolioHeader.readBytes witPflData = witHVal := by decide +kernel
private theorem witL0_read_eq : portfolioLayout.readSlotBytes witPflData 0 = witL0Val := by decide +kernel
private theorem witL1_read_eq : portfolioLayout.readSlotBytes witPflData 1 = witL1Val := by decide +kernel
private theorem witLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j →
    portfolioLayout.readSlotBytes witPflData j = zeroLeg := by decide +kernel

private theorem market_get_status_of_read {p : Ptr} {s : SvmState} {M : Market}
    (hr : Market.read s p = M) : Market.get_status p s = .ok M.status s :=
  fieldRun Market.status hr (action := Market.get_status p)

/-- End-to-end non-vacuity witness: concrete 2-market, 2-leg active cross-margined portfolio
(`activeLegCount = 2`, `equity = 150 < 200 = totalMm`) satisfying all `MultiLegMode0Conditions`,
on which compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed, drop
`activeLegCount` from `2` to `1`, strictly reduce `totalMm` and leg 0 `rawBasis`, and preserve
the healthy sibling leg on market 2 identically. -/
theorem multiLeg_two_leg_mode0_witness :
    Nonempty (MultiLegMode0Conditions ACC_MEM_LO witSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := witSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok witSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) := by
  let S := witSetup
  let b : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 8 := S.slots
  let b7 : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 7 :=
    mkCanonBundle (k := 7) S.bounds (by decide)
  have nd : ∀ j : Fin 8, b.nonDup j = true := fun j => S.nonDup j
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup witChain _ [] S.keys j.val (by
      have := j.isLt
      change j.val < 8
      omega)
  have ad := slot_acct b (i := 0) (rfl : witChain.accts (b.key 0) = some witDexAcct)
  have am := slot_acct b (i := 1) (rfl : witChain.accts (b.key 1) = some witM0Acct)
  have af := slot_acct b (i := 2) (rfl : witChain.accts (b.key 2) = some witPflAcct)
  have am1 := slot_acct b (i := 7) (rfl : witChain.accts (b.key 7) = some witM1Acct)
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by
    rw [ad]
    exact Nat.le_of_eq witDex_size.symm
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    rw [am]
    exact Nat.le_of_eq (witMkt_size 1).symm
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    rw [af]
    exact Nat.le_of_eq witPfl_size.symm
  have ms1 : Market.size.toNat ≤ (b.acct 7).data.size := by
    rw [am1]
    exact Nat.le_of_eq (witMkt_size 2).symm
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := mode0_bundle_frame b7 nd7 ds ms fs
  have facts (j : Fin 8) := S.facts j.val j.isLt
  have rd : Dex.read b.sPre (b.dataPtr 0) = witDVal :=
    (show Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data from
      (facts 0).readStruct (svm_codec Dex) ds).trans (ad.symm ▸ witDex_read_eq)
  have rm : Market.read b.sPre (b.dataPtr 1) = witMVal 1 :=
    (show Market.read b.sPre (b.dataPtr 1) = Market.readBytes (b.acct 1).data from
      (facts 1).readStruct (svm_codec Market) ms).trans (am.symm ▸ witM0_read_eq)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = witHVal :=
    (show PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes (b.acct 2).data from
      (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans (af.symm ▸ witH_read_eq)
  have rm1 : Market.read b.sPre (b.dataPtr 7) = witMVal 2 :=
    (show Market.read b.sPre (b.dataPtr 7) = Market.readBytes (b.acct 7).data from
      (facts 7).readStruct (svm_codec Market) ms1).trans (am1.symm ▸ witM1_read_eq)
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      witDVal (witMVal 1) witHVal witL0Val :=
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        witDVal (witMVal 1) witHVal witL0Val :=
      ⟨rd, rm, rh, (legPre 0 (by decide)).trans witL0_read_eq, MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pf.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have leg0Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 0) = witL0Val := ctx.rl
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = witL1Val := (legs 1 (by decide)).trans witL1_read_eq
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg :=
    (legs j hj).trans (witLZ_read_eq j.toNat hj h2)
  have hSz7 : (b.acct 7).data.size = Market.size.toNat :=
    (congrArg (fun a => a.data.size) am1).trans (witMkt_size 2)
  have spM1 : SpanValid (b.dataPtr 7) Market.size := (facts 7).dataSpan.mono (by
    change Market.size.toNat ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
    rw [hSz7, show Market.size.toNat = 464 from rfl]
    decide)
  have mkt1Clk : Market.read clk (b.dataPtr 7) = witMVal 2 :=
    (Market.read_eq_of_memStackOr spM1 clockFrame (by simp)).trans rm1
  have wr7 : ∀ j : Fin 7, j.val < 3 → metaIsWritable witMetas (b7.key j) = true := fun j hj => by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b7.hLen)
    match j with
    | 0 | 1 | 2 => rfl
    | 3 | 4 | 5 | 6 => exact absurd hj (by decide)
  have key (j : Fin 8) := b.lift_read_keyPtr (i := j) (nd j)
  have hchecks7 := mode0_bundle_checks b7 nd7 wr7 rfl rfl rfl
    ⟨rfl, rfl, rfl⟩ ⟨witDex_size, witMkt_size 1, witPfl_size⟩
    ⟨witDex_read_eq.symm ▸ rfl, witM0_read_eq.symm ▸ rfl, witH_read_eq.symm ▸ rfl⟩
  have hvault7 := mode0_bundle_vault b7 nd7 rd rfl rfl rfl
    (by decide : (b7.acct 4).owner = b7.key 6) (by decide : (b7.acct 5).owner = b7.key 6)
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x → b.inDirtyDataSlots [0, 1, 2] x :=
    fun hx => op17Wall_sub_dirty012 b (by decide) (nd 0) (nd 1) (nd 2) pf ds ms fs hx
  have lift {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0))) : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
  have hdrI (j : Fin 8) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :=
    b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots (lift hu) (nd j))
  have hcoh : PortfolioMarginCoherent clk (b.dataPtr 2) :=
    portfolioMarginCoherent_two ctx.rh leg0Eq leg1Eq legZ rfl rfl rfl (by decide) (by decide)
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, legSum_two leg0Eq leg1Eq legZ (fun L => L.posPnl.toNat)]
    decide
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [legSum_two leg0Eq leg1Eq legZ (fun L => if legIsOpen L then 1 else 0)]
    decide
  have hsib := twoLeg_siblingMarketAt b nd facts 7 (by decide) (by decide) (slot := witSlot)
    pf clockFrame wall012 ctx.rd ctx.rh leg1Eq legZ mkt1Clk ms1 hSz7 (am1.symm ▸ rfl) rfl
    (by decide) (by decide) rfl rfl (by decide) rfl
    (by
      unfold TypedGeneralLiveness.kSideOf
      decide)
    (by decide) (by decide)
    (by
      unfold newMarginNat effNat marginAdlFloorNat
      decide)
    (by
      unfold newMarginNat effNat marginAdlFloorNat
      decide)
    (by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide)
  have hOp : b.sPre.readU8 (ixSlice b).ptr = 12 := by
    have hb0 := readIxByte b 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb0
    exact hb0
  let hCond : MultiLegMode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b
    pid := b.progIdPtr, sIn := clk, nAcc := 8, trailStart := b.slotPtr 7
    D := witDVal, M := witMVal 1, H := witHVal, L := witL0Val, i := 0, slot := witSlot
    unpack := bind_step (fwd_unpack7 b7 PErr.aliasedAccounts (by decide) (fun j _ => nd7 j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) ((b.validInput.numAccsEq).trans rfl)
    mode := congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := hchecks7
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((by decide : (witMVal 1).dex = witDexKey).trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans ((by decide : witHVal.dex = witDexKey).trans (key 0).symm), rfl⟩
    vaultMint := hvault7
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 8) ≠ 5) (nd 3) (nd 5) ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := market_get_status_of_read rm
    clock := clock
    oracle := bind_step (fieldRun Market.lastOracleSlot ctx.rm)
      (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard (by decide)))
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      ⟨by simp only [show (0 : UInt64).toNat = 0 from rfl, witL0_read_eq]
          decide,
       by simp only [show (0 : UInt64).toNat = 0 from rfl, witL0_read_eq]
          decide⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : witL0Val.market = witM0Key).trans
        ((hdrI 1 (MemStackOr.refl clk _)).1).symm), rfl⟩
    frame := pf, idx := by decide, reads := ctx, room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    trailRun := fun u hu => by
      have above6 : STACK_MEM_HI.toNat ≤ (b.slotPtr 6).toNat := (facts 6).above
      have fits6 : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts 6).fits
      have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hData : ABI.accDataOffset.toNat = 88 := rfl
      exact nextCursor_congr ((clockFrame.weaken fun _ hf => hf.elim).trans_same hu) above6 (by omega)
        (fun _ hx hwl => bundle_dirty_disj_slotField b (nd 6) (off := 0) (w := 88) (by decide)
          (by rwa [u64_add_0]) (wall012 hwl))
        ((nextCursor_chain_ok b).1 6 (by decide))
    pubkeys := fun u hu => by
      have hLenEq1 : u.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
        have hr1 := (hdrI 1 hu).2.2.1
        have hSz : (b.acct 1).data.size = 464 := (congrArg (fun a => a.data.size) am).trans (witMkt_size 1)
        rw [hSz] at hr1
        exact hr1.trans rfl
      exact ⟨((hdrI 1 hu).2.1).trans (bundle_progId_stable b (lift hu) (nd 0)).symm, hLenEq1, (hdrI 1 hu).1⟩
    nonzero := fun e => by
      have ha : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := (facts 1).above
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      rw [e] at ha
      omega
    mktHdr := fun _ hx hwl => by
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact bundle_dirty_disj_slotField b (nd 1) (off := ABI.accKeyOffset) (w := 32)
          (by decide) hk1 (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd 1) (off := ABI.accOwnerOffset) (w := 32)
          (by decide) ho1 (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd 1) (off := ABI.accDataLenOffset) (w := 8)
          (by decide) hl1 (wall012 hwl)
      · exact bundle_dirty_disj_progId b (nd 0) hp (wall012 hwl)
    mktHdrValid := ⟨slotHdrSpan b facts 1 (off := ABI.accKeyOffset) (w := 32) (by decide),
      slotHdrSpan b facts 1 (off := ABI.accOwnerOffset) (w := 32) (by decide),
      slotHdrSpan b facts 1 (off := ABI.accDataLenOffset) (w := 8) (by decide),
      ⟨by have := b.disj_progId (nd 0)
          have := (b.disj_stack (nd 0)).1
          omega, (b.disj_progId (nd 0)).2⟩⟩
    activeMarket := rfl, magic := rfl, fresh := by decide, activeLeg := by decide, openLeg := Or.inl rfl
    risk := by decide, liveOi := by decide, coherent := hcoh, equityBreach := hbreach
    sibCovered := fun j hj hne => by
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).cachedMm.toNat ≤
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).lockedMm.toNat +
          (Leg.read clk (legPtrAt (b.dataPtr 2) j)).posPnl.toNat
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [leg1Eq]
        decide
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
    loss := by
      unfold TypedGeneralLiveness.kSideOf
      decide
    lossCoversMm := by
      unfold legLossNat TypedGeneralLiveness.kSideOf
      decide
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    totPnl := by decide, capDex := by decide, bufDex := by decide, insMktFit := by decide
    insDexFit := by decide, realMktFit := by decide, resDexFit := by decide, feeLe := by decide
    rawFits := by decide, balOi := rfl, oiLongLe := by decide, oiShortLe := by decide
    count := by decide, mm := by decide, im := by decide, siblings := hsib
    parse := parseIxOnly_ok b, ixLen := S.ixLen.symm ▸ by decide, opcode := hOp }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode0_constructive hCond
  have hCntPost : activeLegCount sPost (b.dataPtr 2) = 1 := by
    have hc : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount clk (b.dataPtr 2) := hPost.2.2.1
    omega
  exact ⟨⟨hCond⟩, clk, sPost, clock, hcnt, hcoh, hbreach, hHandler, hDisp, hCntPost,
    ctx.rh ▸ hPost.2.2.2.2.2.2.1, ctx.rl ▸ hPost.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2⟩

end TwoLegWitness

end Percolator.Verify.TypedLiqMultiLegExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegExists."
