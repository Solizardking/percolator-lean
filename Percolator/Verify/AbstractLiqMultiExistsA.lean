import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.AbstractLiqMode1ExistsB
import Percolator.Verify.AbstractLiqMode1ChainA
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractCoreExactRules
import LeanSVM.Verify.WitnessAuto
/- Issue #103: constructive multi-leg liquidation existence tied to Core's own `equity < totalMm` check (8 slots). -/
namespace Percolator.Verify.AbstractLiqMultiExistsA
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB AbstractKernelInvPfl LeanSVM.Verify.HandlerAuto
/-- A leg slot holds an active open position with strictly positive raw basis. -/
def legIsOpen (l : Leg) : Bool :=
  l.active != 0 && l.side != SIDE_FLAT && decide (0 < l.rawBasis.toNat)
/-- Number of active open leg slots (`0..7`) on a portfolio account. -/
def activeLegCount (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0).sum
/-- Total pending positive PnL across all 8 leg slots (`0..7`). -/
def sumPosPnl (s : SvmState) (p : Ptr) : Nat := legSum Leg.posPnl s p
/-- Exact Core portfolio margin coherence across all 8 leg slots: `totalLockedMm`, `totalMm`, `totalIm` equal the
sums of the 8 legs' fields, and inactive, flat, or zero-basis legs carry zero locked and cached margins. -/
structure PortfolioMarginCoherent (s : SvmState) (p : Ptr) : Prop where
  lockExact : PflMmExactRead s p
  mmExact : (PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p
  imExact : (PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p
  inactiveZero : ∀ j : UInt64, j.toNat < 8 →
    let l := Leg.read s (legPtrAt p j)
    l.active = 0 ∨ l.side = SIDE_FLAT ∨ l.rawBasis = 0 → l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0
/-- Portfolio equity as Core aggregates collateral and pending leg PnL: `capital + totalLockedMm + sumPosPnl`. -/
def portfolioEquityNat (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat + sumPosPnl s p
/-- Portfolio maintenance margin requirement summed across all active legs (`totalMm`). -/
def portfolioMmNat (s : SvmState) (p : Ptr) : Nat := (PortfolioHeader.read s p).totalMm.toNat
/-- Saturating mark-to-market loss computed by `Core.Kernels.settleAndRefreshLeg` for leg `L` against market `M`. -/
def legLossNat (L : Leg) (M : Market) : Nat :=
  if kSideOf L M < L.entryK then
    min (2 ^ 64 - 1) ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  else 0
/-- Portfolio equity net of leg `i`'s unsettled mark-to-market loss against `M`. -/
def portfolioEquityWithLossInt (s : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Int :=
  (portfolioEquityNat s p : Int) - (legLossNat (Leg.read s (legPtrAt p i)) M : Int)
/-- Exact maintenance-breach check of `Core.TradeAndLiqOps.handleLiquidate` after settle and freshness scan. -/
def coreIsLiquidatableCheck (freeCap legLock posPnl legMm shortfall : UInt64) : SolanaM Unit := do
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
theorem list_sum_map_le_of_all_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
private theorem exists_lt_of_sum_lt {α : Type} (l : List α) (f g : α → Nat)
    (h : (l.map f).sum < (l.map g).sum) : ∃ x ∈ l, f x < g x :=
  Classical.byContradiction fun hnone =>
    Nat.not_lt_of_ge (list_sum_map_le_of_all_le l g f fun x hx => Nat.le_of_not_lt fun hlt => hnone ⟨x, hx, hlt⟩) h
theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simpa only [List.map_cons, List.sum_cons, ih] using Nat.add_add_add_comm ..
theorem list_sum_map_split_mem (l : List Nat) (nd : l.Nodup) (f : Nat → Nat) {k : Nat} (hk : k ∈ l) :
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
theorem activeLegCount_le_8 (s : SvmState) (p : Ptr) : activeLegCount s p ≤ 8 :=
  Nat.le_trans (list_sum_map_le_of_all_le (List.range 8)
    (fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0) (fun _ => 1) fun _ _ => by
      split
      all_goals first | exact Nat.le_refl 1 | exact Nat.zero_le 1) (by decide)
theorem activeLegCount_pos_of_open {s : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true) : 1 ≤ activeLegCount s p := by
  have hsp := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0) (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat, hopen, ↓reduceIte] at hsp
  unfold activeLegCount
  omega
theorem legIsOpen_iff_parts (l : Leg) :
    legIsOpen l = true ↔ l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat := by
  simp only [legIsOpen, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, and_assoc]
theorem legIsOpen_of_pos_cachedMm {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p) {i : UInt64}
    (hi : i.toNat < 8) (hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true :=
  Classical.byContradiction fun hnot => Nat.ne_of_gt hpos (congrArg UInt64.toNat (coh.inactiveZero i hi
    (Classical.byContradiction fun h => hnot <| (legIsOpen_iff_parts _).mpr
      ⟨fun ha => h (Or.inl ha), fun hs => h (Or.inr (Or.inl hs)),
       UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr fun hr => h (Or.inr (Or.inr hr)))⟩)).2.1)
private theorem portfolioEquity_eq_cap_add_sum {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p) :
    portfolioEquityNat s p = (PortfolioHeader.read s p).capital.toNat + ((List.range 8).map fun j =>
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
        (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat).sum := by
  unfold portfolioEquityNat sumPosPnl Specs.legSum
  rw [coh.lockExact, Nat.add_assoc, list_sum_map_add]
  rfl
/-- Under exact margin coherence and zero free capital, any portfolio-level maintenance breach (`equity < totalMm`)
yields an active open leg `i` whose locked margin plus pending PnL is strictly below its maintenance requirement. -/
theorem portfolio_breach_implies_underwater_leg {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  rw [portfolioEquity_eq_cap_add_sum coh, hcap, UInt64.toNat_zero, Nat.zero_add, portfolioMmNat, coh.mmExact] at hbreach
  obtain ⟨j, hjMem, hlt⟩ := exists_lt_of_sum_lt (List.range 8) _
    (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat) hbreach
  have hi8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 (List.mem_range.mp hjMem)
  have hpos : 0 < (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat := by omega
  exact ⟨UInt64.ofNat j, hi8, legIsOpen_of_pos_cachedMm coh hi8 hpos, hpos,
    by simpa only [hcap, UInt64.toNat_zero, Nat.zero_add] using hlt⟩
/-- When sibling legs `j ≠ i` cover their own cached maintenance margins, a portfolio-level maintenance breach
(`equity < totalMm`, even with `capital > 0` and `lockedMm > 0`) implies target leg `i` is strictly underwater. -/
theorem target_breach_of_portfolio_equity_lt_mm {s : SvmState} {p : Ptr} {i : UInt64}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true ∧ 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j =>
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat + (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hSibLe : (((List.range 8).erase i.toNat).map g).sum ≤ (((List.range 8).erase i.toNat).map f).sum :=
    list_sum_map_le_of_all_le _ _ _ fun j hj =>
      let hj8 := List.mem_range.mp (List.mem_of_mem_erase hj)
      hsib (UInt64.ofNat j) (Specs.ofNat_lt8 hj8) (Specs.ofNat_ne hj8 fun e =>
        List.Nodup.not_mem_erase List.nodup_range (e ▸ hj))
  rw [portfolioEquity_eq_cap_add_sum coh, show portfolioMmNat s p = ((List.range 8).map g).sum from coh.mmExact,
    list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi),
    list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)] at hbreach
  have hlt : (PortfolioHeader.read s p).capital.toNat + f i.toNat < g i.toNat := by omega
  simp only [f, g, UInt64.ofNat_toNat] at hlt
  exact ⟨legIsOpen_of_pos_cachedMm coh hi (by omega), by omega, by omega⟩
/-- Core's liquidatability check returns `.ok () s` when `0 < shortfall` or `freeCap + legLock + posPnl < legMm`. -/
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
  simpa only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, h123] using hbreach
/-- Core's portfolio-level `equity < totalMm` (all 8 legs) makes `coreIsLiquidatableCheck` pass for some open leg. -/
theorem core_isLiquidatable_of_portfolio_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hfit : ∀ j : UInt64, j.toNat < 8 →
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat +
        (Leg.read s (legPtrAt p j)).posPnl.toNat < 2 ^ 64)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) (shortfall : UInt64) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      coreIsLiquidatableCheck (PortfolioHeader.read s p).capital (Leg.read s (legPtrAt p i)).lockedMm
        (Leg.read s (legPtrAt p i)).posPnl (Leg.read s (legPtrAt p i)).cachedMm shortfall s = .ok () s :=
  let ⟨i, hi, hopen, _, hlt⟩ := portfolio_breach_implies_underwater_leg coh hcap hbreach
  ⟨i, hi, hopen, core_isLiquidatable_check_true _ _ _ _ shortfall s (hfit i hi) (Or.inr hlt)⟩
private theorem verifyLegMktFresh_stepFrame {p lp ctx slot : Ptr} {s t : SvmState}
    (hSp : StackRoom s 24) (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s t := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at hok
  svm_symexec +split hok using [AbstractTradeAndLiqSpecs.findMktInArrLoop_pure,
    AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame, Specs.ceilSat_frame]
  all_goals
    subst_vars
    first | exact by svm_step_compose | exact AccountFrameAuto.StepFrame.refl _ _ _
/-- A successful `verifyLegMktFresh` preserves stack cells at or above `s.stackSp` and all account memory. -/
theorem verifyLegMktFresh_belowSp {p lp ctx slot : Ptr} {s t : SvmState} (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) : Below s t (fun _ => False) :=
  ⟨(verifyLegMktFresh_stepFrame hSp hok).mem, (verifyLegMktFresh_stepFrame hSp hok).spLe⟩
end Percolator.Verify.AbstractLiqMultiExistsA
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsA."
