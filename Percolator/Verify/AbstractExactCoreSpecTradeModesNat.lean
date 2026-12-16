import Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra

/-!
# Pure leg-level algebra for the `tradeCore` mode models

`freedLeg` (the `freeLegIfEmpty` post-state), exact `Nat` raw-basis deltas of the traded legs in the
open and hand-off modes (from the exported run guards), and list-level `sideRaw` / unrealized-PnL
contributions of a credited leg. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeModesNat
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradePrims Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeStack Percolator.Verify.AbstractExactCoreSpecTradeOpen
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra
open Percolator.Verify.AbstractCoreSpecDefs (LegWellFormed)
open Percolator.Verify.AbstractResolveFrontedDebt (FrontedDebtInv)
open Percolator.Verify.TypedPnlSolvent (legUnreal sideUnreal unrealLong unrealShort)
open Percolator.Verify.TypedChainComposition (AccountDb)


theorem freedLeg_cases (L : Leg) :
    freedLeg L = L ∨ (freedLeg L = zeroLeg ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0) := by
  unfold freedLeg
  split
  next c => exact Or.inr ⟨rfl, c.2.1, c.2.2.1⟩
  next c => exact Or.inl rfl

theorem freedLeg_rawBasis (L : Leg) : (freedLeg L).rawBasis = L.rawBasis := by
  rcases freedLeg_cases L with e | ⟨e, -, z⟩
  · rw [e]
  · rw [e, z]
    rfl

theorem freedLeg_side (L : Leg) : (freedLeg L).side = L.side := by
  rcases freedLeg_cases L with e | ⟨e, sd, -⟩
  · rw [e]
  · rw [e, sd]
    rfl

theorem freedLeg_legUnreal (L : Leg) (k : Nat) : legUnreal k (freedLeg L) = legUnreal k L := by
  unfold legUnreal
  rcases freedLeg_cases L with e | ⟨e, -, z⟩
  · rw [e]
  · rw [e, z]
    show ((0 : UInt64).toNat : Int) * _ = ((0 : UInt64).toNat : Int) * _
    simp

theorem freeL_frame (T : TradeState) :
    (freeL T).mkt = T.mkt ∧ (freeL T).dex = T.dex ∧ (freeL T).hdrL = T.hdrL ∧
    (freeL T).hdrS = T.hdrS ∧ (freeL T).legS = T.legS := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem freeS_frame (T : TradeState) :
    (freeS T).mkt = T.mkt ∧ (freeS T).dex = T.dex ∧ (freeS T).hdrL = T.hdrL ∧
    (freeS T).hdrS = T.hdrS ∧ (freeS T).legL = T.legL := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable (T : TradeState) (mode : UInt8) (qty px cur oiSide x : UInt64)

/-- The seller leg after a hand-off is the debited, re-synced pre-state leg. -/
theorem handoff_legL_eq :
    (handoffModel T mode qty px cur oiSide x).legL =
      syncLeg (debitedMkt T.mkt T.legL x) T.hdrL (debitedLeg T.legL x) cur := by
  obtain ⟨-, eL, -, -⟩ := handoffPaid_frame (debitL T x cur) mode qty px
  obtain ⟨fL, -, -⟩ := feeBuyer_legs (handoffPaid (debitL T x cur) mode qty px)
    (handoffFee T mode qty px cur x) qty px oiSide
  show (feeBuyer _ _ _ _ _).legL = _
  rw [fL, eL]
  rfl

theorem handoff_feed_legS : (handoffFeed T mode qty px cur oiSide x).legS = T.legS := by
  obtain ⟨-, -, eS, -⟩ := handoffPaid_frame (debitL T x cur) mode qty px
  obtain ⟨-, fS, -⟩ := feeBuyer_legs (handoffPaid (debitL T x cur) mode qty px)
    (handoffFee T mode qty px cur x) qty px oiSide
  show (feeBuyer _ _ _ _ _).legS = _
  rw [fS, eS]
  rfl

theorem open_paid_legs :
    (openPaid T qty px).legL = T.legL ∧ (openPaid T qty px).legS = T.legS := by
  unfold openPaid
  unfold feeBoth
  unfold feeCredited
  unfold spreadModel
  unfold payLS
  unfold paySL
  unfold spreadAmt
  unfold feeVal
  unfold openOiRef
  all_goals simp
  all_goals solve | assumption | rfl | simp_all | omega | grind

variable {T mode qty px oiSide x}

/-- Exact `Nat` raw-basis deltas of a hand-off: the seller loses `x`, the buyer gains `x`. -/
theorem handoff_leg_raw_toNat {oi rM : UInt64} (bnd : SideCapOk oi rM T.legL.rawBasis qty x)
    (ok : HandoffOk T mode qty px cur oiSide x) :
    (handoffModel T mode qty px cur oiSide x).legL.rawBasis.toNat + x.toNat = T.legL.rawBasis.toNat ∧
    (handoffModel T mode qty px cur oiSide x).legS.rawBasis.toNat = T.legS.rawBasis.toNat + x.toNat := by
  obtain ⟨eL, eS⟩ := handoff_leg_raw T mode qty px cur oiSide x
  have le : x.toNat ≤ T.legL.rawBasis.toNat := bnd.2.2.2.1
  have ov := ok.credit.raw
  rw [handoff_feed_legS] at ov
  rw [eL, eS, u64_sub_toNat le, u64_add_toNat ov]
  exact ⟨by omega, rfl⟩

/-- A hand-off conserves the two traded legs' total raw basis. -/
theorem handoff_leg_raw_conserved {oi rM : UInt64} (bnd : SideCapOk oi rM T.legL.rawBasis qty x)
    (ok : HandoffOk T mode qty px cur oiSide x) :
    (handoffModel T mode qty px cur oiSide x).legL.rawBasis.toNat +
      (handoffModel T mode qty px cur oiSide x).legS.rawBasis.toNat =
    T.legL.rawBasis.toNat + T.legS.rawBasis.toNat := by
  obtain ⟨hL, hS⟩ := handoff_leg_raw_toNat (bnd := bnd) (ok := ok)
  omega

/-- Exact `Nat` raw-basis deltas of an open: each leg gains its post-ADL increment. -/
theorem open_leg_raw_toNat (ok : OpenOk T qty px) :
    (openModel T qty px cur).legL.rawBasis.toNat =
      T.legL.rawBasis.toNat + (openAddL T.mkt qty).toNat ∧
    (openModel T qty px cur).legS.rawBasis.toNat =
      T.legS.rawBasis.toNat + (openAddS T.mkt qty).toNat := by
  obtain ⟨eL, eS⟩ := open_leg_raw T qty px cur
  obtain ⟨pL, pS⟩ := open_paid_legs T qty px
  have ovL := ok.creditL.raw
  have ovS := ok.creditS.raw
  rw [pL] at ovL
  rw [pS] at ovS
  rw [eL, eS, u64_add_toNat ovL, u64_add_toNat ovS]
  exact ⟨rfl, rfl⟩

/-- The post-ADL raw increments of an open are at least the traded quantity. -/
theorem open_add_ge {M : Market} (g : OpenGuards M qty) :
    qty.toNat ≤ (openAddL M qty).toNat ∧ qty.toNat ≤ (openAddS M qty).toNat := by
  have key : ∀ oi raw : UInt64, qty.toNat ≤ postAdlNat qty oi raw := by
    intro oi raw
    unfold postAdlNat
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · exact Nat.le_max_left _ _
  rw [g.addL, g.addS]
  exact ⟨key _ _, key _ _⟩

/-- A credited leg that ends settled at `k` contributes no unrealized PnL. -/
theorem credited_legUnreal_settled (M M' : Market) (H : PortfolioHeader) (L : Leg) (sd : UInt8)
    (r : UInt64) (k : Nat) (hk : (creditedRaw M L sd r).entryK.toNat = k) :
    legUnreal k (syncLeg M' H (creditedRaw M L sd r) cur) = 0 := by
  unfold legUnreal
  have h := syncLeg_frame M' H (creditedRaw M L sd r) cur
  rw [h.2.2.1]
  rw [hk]
  simp

/-- List-level `sideRaw` delta of a leg credited on side `sd`. -/
theorem credited_sideRaw_single (M M' : Market) (H : PortfolioHeader) (L : Leg) (sd : UInt8) (r : UInt64)
    (hsd : sd ≠ SIDE_FLAT) (hs : L.side = SIDE_FLAT ∨ L.side = sd)
    (wf : L.side = SIDE_FLAT ↔ L.rawBasis = 0) (ov : L.rawBasis.toNat + r.toNat < 2 ^ 64) :
    TypedPnlSolvent.sideRaw sd [syncLeg M' H (creditedRaw M L sd r) cur] =
      TypedPnlSolvent.sideRaw sd [L] + r.toNat := by
  have fr := syncLeg_frame M' H (creditedRaw M L sd r) cur
  have es : (syncLeg M' H (creditedRaw M L sd r) cur).side = sd := by
    rw [fr.1, creditedRaw_side]
    by_cases f : L.side = SIDE_FLAT
    · simp only [f, ↓reduceIte]
    · simp only [f, ↓reduceIte]
      exact hs.resolve_left f
  have er : (syncLeg M' H (creditedRaw M L sd r) cur).rawBasis.toNat = L.rawBasis.toNat + r.toNat := by
    rw [fr.2.1, creditedRaw_rawBasis, u64_add_toNat ov]
  by_cases f : L.side = SIDE_FLAT
  · have z : L.rawBasis = 0 := wf.mp f
    simp [TypedPnlSolvent.sideRaw, PureChainInvariants.sumBy, es, er, f, Ne.symm hsd, z]
  · have e : L.side = sd := hs.resolve_left f
    simp [TypedPnlSolvent.sideRaw, PureChainInvariants.sumBy, es, er, e]

end Percolator.Verify.AbstractExactCoreSpecTradeModesNat

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeModesNat."
