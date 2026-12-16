import Percolator.Verify.AbstractExactCoreSpecTradeModel
import LeanSVM.Verify.Hygiene

/-!
# Pure algebra for the `Trade` leg models (`syncLeg`, `debitedLeg`, `creditedRaw`)

Field-exact corollaries of the leg-level record models: which fields the margin sync, the raw-basis
debit and the raw-basis credit pin, and which they leave untouched. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractWindDownLosingLeg Percolator.Verify.AbstractLiqMode1HelpersA
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel

theorem syncLeg_frame (M : Market) (H : PortfolioHeader) (L : Leg) (cur : UInt64) :
    (syncLeg M H L cur).side = L.side ∧ (syncLeg M H L cur).rawBasis = L.rawBasis ∧
    (syncLeg M H L cur).entryK = L.entryK ∧ (syncLeg M H L cur).posPnl = L.posPnl ∧
    (syncLeg M H L cur).active = L.active ∧ (syncLeg M H L cur).market = L.market ∧
    (syncLeg M H L cur).marketId = L.marketId := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem syncHdr_frame (M : Market) (H : PortfolioHeader) (L : Leg) :
    (syncHdr M H L).dex = H.dex ∧ (syncHdr M H L).owner = H.owner ∧
    (syncHdr M H L).portfolioId = H.portfolioId ∧ (syncHdr M H L).legCount = H.legCount ∧
    (syncHdr M H L).matcherCtx = H.matcherCtx ∧ (syncHdr M H L).magic = H.magic := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem syncHdr_capital_conserved (M : Market) (H : PortfolioHeader) (L : Leg) (cur : UInt64)
    (lock : SyncLock M H L) :
    (syncHdr M H L).capital.toNat + (syncHdr M H L).totalLockedMm.toNat =
      H.capital.toNat + H.totalLockedMm.toNat ∧
    (syncHdr M H L).totalLockedMm.toNat + L.lockedMm.toNat =
      H.totalLockedMm.toNat + (syncLeg M H L cur).lockedMm.toNat := by
  exact lock

theorem debitedLeg_rawBasis (L : Leg) (r : UInt64) : (debitedLeg L r).rawBasis = L.rawBasis - r := by
  unfold debitedLeg
  by_cases h : L.rawBasis = r
  · simp [h]
  · simp [h]

theorem debitedLeg_rawBasis_toNat (L : Leg) (r : UInt64) (hle : r ≤ L.rawBasis) :
    (debitedLeg L r).rawBasis.toNat + r.toNat = L.rawBasis.toNat := by
  rw [debitedLeg_rawBasis, u64_sub_toNat (UInt64.le_iff_toNat_le.mp hle)]
  have le := UInt64.le_iff_toNat_le.mp hle
  omega

theorem debitedLeg_side (L : Leg) (r : UInt64) :
    (debitedLeg L r).side = if L.rawBasis = r then SIDE_FLAT else L.side := by
  unfold debitedLeg
  by_cases h : L.rawBasis = r
  · simp [h]
  · simp [h]

theorem debitedLeg_frame (L : Leg) (r : UInt64) :
    (debitedLeg L r).entryK = L.entryK ∧ (debitedLeg L r).posPnl = L.posPnl ∧
    (debitedLeg L r).active = L.active ∧ (debitedLeg L r).market = L.market ∧
    (debitedLeg L r).marketId = L.marketId ∧ (debitedLeg L r).lockedMm = L.lockedMm ∧
    (debitedLeg L r).cachedMm = L.cachedMm ∧ (debitedLeg L r).cachedIm = L.cachedIm := by
  unfold debitedLeg
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem debitedMkt_eq (M : Market) (L : Leg) (r : UInt64) :
    debitedMkt M L r = { M with activeLegs := if L.rawBasis = r then M.activeLegs - 1 else M.activeLegs } := by
  unfold debitedMkt
  by_cases hL : L.rawBasis = r
  · simp [hL]
  · simp [hL]

theorem creditedMkt_eq (M : Market) (L : Leg) :
    creditedMkt M L =
      { M with activeLegs := if L.side = SIDE_FLAT then M.activeLegs + 1 else M.activeLegs } := by
  unfold creditedMkt
  by_cases hL : L.side = SIDE_FLAT
  · simp only [hL, ↓reduceIte]
  · simp only [hL, ↓reduceIte]

theorem creditedRaw_rawBasis (M : Market) (L : Leg) (side : UInt8) (r : UInt64) :
    (creditedRaw M L side r).rawBasis = L.rawBasis + r := by
  unfold creditedRaw creditedLeg
  split
  · rfl
  · rfl

theorem creditedRaw_side (M : Market) (L : Leg) (side : UInt8) (r : UInt64) :
    (creditedRaw M L side r).side = if L.side = SIDE_FLAT then side else L.side := by
  unfold creditedRaw creditedLeg
  by_cases h : L.side = SIDE_FLAT
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem creditedRaw_entryK (M : Market) (L : Leg) (side : UInt8) (r : UInt64) :
    (creditedRaw M L side r).entryK =
      if L.side = SIDE_FLAT then (if side = SIDE_LONG then M.kLong else M.kShort) else L.entryK := by
  unfold creditedRaw creditedLeg
  by_cases h : L.side = SIDE_FLAT
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem creditedRaw_frame (M : Market) (L : Leg) (side : UInt8) (r : UInt64) :
    (creditedRaw M L side r).posPnl = L.posPnl ∧ (creditedRaw M L side r).active = L.active ∧
    (creditedRaw M L side r).market = L.market ∧ (creditedRaw M L side r).marketId = L.marketId ∧
    (creditedRaw M L side r).lockedMm = L.lockedMm ∧ (creditedRaw M L side r).cachedMm = L.cachedMm ∧
    (creditedRaw M L side r).cachedIm = L.cachedIm := by
  unfold creditedRaw creditedLeg
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem debited_side_wf (M : Market) (H : PortfolioHeader) (L : Leg) (r cur : UInt64)
    (hle : r ≤ L.rawBasis) (hs : L.side = SIDE_FLAT ↔ L.rawBasis = 0) :
    (syncLeg M H (debitedLeg L r) cur).side = SIDE_FLAT ↔
      (syncLeg M H (debitedLeg L r) cur).rawBasis = 0 := by
  have fr := syncLeg_frame M H (debitedLeg L r) cur
  rw [fr.1, fr.2.1, debitedLeg_side, debitedLeg_rawBasis]
  by_cases h : L.rawBasis = r
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [hs]
    constructor
    · intro e
      exfalso
      apply h
      have le := UInt64.le_iff_toNat_le.mp hle
      rw [e] at le ⊢
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_zero] at le ⊢
      omega
    · intro e
      exact absurd (sub_zero_iff.mp e) h

theorem credited_side_wf (M M' : Market) (H : PortfolioHeader) (L : Leg) (side : UInt8) (r cur : UInt64)
    (hside : side ≠ SIDE_FLAT) (hne : L.rawBasis + r ≠ 0) :
    (syncLeg M' H (creditedRaw M L side r) cur).side = SIDE_FLAT ↔
      (syncLeg M' H (creditedRaw M L side r) cur).rawBasis = 0 := by
  have fr := syncLeg_frame M' H (creditedRaw M L side r) cur
  rw [fr.1, fr.2.1, creditedRaw_side, creditedRaw_rawBasis]
  by_cases h : L.side = SIDE_FLAT
  · simp only [h, ↓reduceIte]
    exact ⟨fun e => absurd e hside, fun e => absurd e hne⟩
  · simp only [h, ↓reduceIte]
    exact ⟨False.elim, fun e => absurd e hne⟩

end Percolator.Verify.AbstractExactCoreSpecTradeAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeAlgebra."
