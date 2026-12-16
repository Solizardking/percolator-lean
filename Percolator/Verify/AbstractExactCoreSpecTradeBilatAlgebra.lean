import Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
import Percolator.Verify.AbstractOiLeRawBase
import Percolator.Verify.TypedResolveDebtBase
import Percolator.Verify.TypedLiqPartialBase

/-!
# Pure algebra for `bilatModel` (`bilateralReduceCore`, `tradeCore` mode 1)

Exact deltas of the bilateral reduction on every invariant-relevant field: `oiLong` / `oiShort`,
`rawBasisLong` / `rawBasisShort`, market `sideRaw`, per-leg `rawBasis` and list `sideRaw`, plus
preservation of `OiLeRawMkt`, `LegWellFormed` and `FrontedDebtInv`. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedWindDownLosingLeg Percolator.Verify.AbstractLiqMode1HelpersA
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractOiLeRawBase (OiLeRawMkt)
open Percolator.Verify.TypedResolveDebtBase (LegWellFormed)
open Percolator.Verify.TypedResolveFrontedDebt (FrontedDebtInv)
open Percolator.Verify.TypedPnlSolvent (legUnreal sideUnreal unrealLong unrealShort)
open Percolator.Verify.TypedChainComposition (AccountDb)

variable (T : TradeState) (qty redL redS cur : UInt64)

theorem bilat_mkt_eq :
    (bilatModel T qty redL redS cur).mkt =
      { baseRedMktAdl T.mkt qty redL redS with
        activeLegs := (bilatModel T qty redL redS cur).mkt.activeLegs } := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_activeLegs :
    (bilatModel T qty redL redS cur).mkt.activeLegs =
      (if T.legS.rawBasis = redS then
        (if T.legL.rawBasis = redL then T.mkt.activeLegs - 1 else T.mkt.activeLegs) - 1
       else (if T.legL.rawBasis = redL then T.mkt.activeLegs - 1 else T.mkt.activeLegs)) := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_oi :
    (bilatModel T qty redL redS cur).mkt.oiLong = T.mkt.oiLong - qty ∧
    (bilatModel T qty redL redS cur).mkt.oiShort = T.mkt.oiShort - qty := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_raw :
    (bilatModel T qty redL redS cur).mkt.rawBasisLong = T.mkt.rawBasisLong - redL ∧
    (bilatModel T qty redL redS cur).mkt.rawBasisShort = T.mkt.rawBasisShort - redS := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_adl :
    (bilatModel T qty redL redS cur).mkt.adlLong =
      deriveAdlVal (T.mkt.oiLong - qty) (T.mkt.rawBasisLong - redL) ∧
    (bilatModel T qty redL redS cur).mkt.adlShort =
      deriveAdlVal (T.mkt.oiShort - qty) (T.mkt.rawBasisShort - redS) := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_mkt_money :
    (bilatModel T qty redL redS cur).mkt.realizedPool = T.mkt.realizedPool ∧
    (bilatModel T qty redL redS cur).mkt.insurance = T.mkt.insurance ∧
    (bilatModel T qty redL redS cur).mkt.insFronted = T.mkt.insFronted ∧
    (bilatModel T qty redL redS cur).mkt.buffer = T.mkt.buffer ∧
    (bilatModel T qty redL redS cur).mkt.totalPosPnl = T.mkt.totalPosPnl ∧
    (bilatModel T qty redL redS cur).mkt.cumFronted = T.mkt.cumFronted ∧
    (bilatModel T qty redL redS cur).mkt.cumRepaid = T.mkt.cumRepaid ∧
    (bilatModel T qty redL redS cur).mkt.cumBadDebtPaid = T.mkt.cumBadDebtPaid ∧
    (bilatModel T qty redL redS cur).mkt.rewardAccrued = T.mkt.rewardAccrued ∧
    (bilatModel T qty redL redS cur).mkt.kLong = T.mkt.kLong ∧
    (bilatModel T qty redL redS cur).mkt.kShort = T.mkt.kShort ∧
    (bilatModel T qty redL redS cur).mkt.status = T.mkt.status := by
  simp [bilatModel, debitL, debitS, debitedMkt_eq, baseRedMktAdl]

theorem bilat_dex : (bilatModel T qty redL redS cur).dex = T.dex := by
  rfl

variable {T qty redL redS}

theorem bilat_oi_toNat (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    (bilatModel T qty redL redS cur).mkt.oiLong.toNat + qty.toNat = T.mkt.oiLong.toNat ∧
    (bilatModel T qty redL redS cur).mkt.oiShort.toNat + qty.toNat = T.mkt.oiShort.toNat := by
  obtain ⟨e1, e2⟩ := bilat_oi T qty redL redS cur
  have h1 := UInt64.le_iff_toNat_le.mp g.qtyL
  have h2 := UInt64.le_iff_toNat_le.mp g.qtyS
  rw [e1, e2, u64_sub_toNat h1, u64_sub_toNat h2]
  omega

theorem bilat_raw_toNat (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    (bilatModel T qty redL redS cur).mkt.rawBasisLong.toNat + redL.toNat = T.mkt.rawBasisLong.toNat ∧
    (bilatModel T qty redL redS cur).mkt.rawBasisShort.toNat + redS.toNat = T.mkt.rawBasisShort.toNat := by
  obtain ⟨e1, e2⟩ := bilat_raw T qty redL redS cur
  have h1 := UInt64.le_iff_toNat_le.mp g.mktL
  have h2 := UInt64.le_iff_toNat_le.mp g.mktS
  rw [e1, e2, u64_sub_toNat h1, u64_sub_toNat h2]
  omega

theorem bilat_sideRaw_toNat (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    (TypedLiqPartialBase.sideRaw SIDE_LONG (bilatModel T qty redL redS cur).mkt).toNat + redL.toNat =
      (TypedLiqPartialBase.sideRaw SIDE_LONG T.mkt).toNat ∧
    (TypedLiqPartialBase.sideRaw SIDE_SHORT (bilatModel T qty redL redS cur).mkt).toNat + redS.toNat =
      (TypedLiqPartialBase.sideRaw SIDE_SHORT T.mkt).toNat := by
  exact bilat_raw_toNat cur g

/-- A successful bilateral reduction leaves `oi ≤ rawBasis` on both sides, whatever the pre-state. -/
theorem bilat_oiLeRaw (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    OiLeRawMkt (bilatModel T qty redL redS cur).mkt := by
  obtain ⟨e1, e2⟩ := bilat_oi T qty redL redS cur
  obtain ⟨e3, e4⟩ := bilat_raw T qty redL redS cur
  unfold OiLeRawMkt
  rw [e1, e2, e3, e4]
  exact ⟨UInt64.le_iff_toNat_le.mp g.adlL, UInt64.le_iff_toNat_le.mp g.adlS⟩

variable (T qty redL redS)

theorem bilat_leg_raw :
    (bilatModel T qty redL redS cur).legL.rawBasis = T.legL.rawBasis - redL ∧
    (bilatModel T qty redL redS cur).legS.rawBasis = T.legS.rawBasis - redS := by
  unfold bilatModel debitS debitL
  exact ⟨(syncLeg_frame _ _ _ _).2.1.trans (debitedLeg_rawBasis _ _),
    (syncLeg_frame _ _ _ _).2.1.trans (debitedLeg_rawBasis _ _)⟩

theorem bilat_leg_side :
    (bilatModel T qty redL redS cur).legL.side =
      (if T.legL.rawBasis = redL then SIDE_FLAT else T.legL.side) ∧
    (bilatModel T qty redL redS cur).legS.side =
      (if T.legS.rawBasis = redS then SIDE_FLAT else T.legS.side) := by
  unfold bilatModel debitS debitL
  exact ⟨(syncLeg_frame _ _ _ _).1.trans (debitedLeg_side _ _),
    (syncLeg_frame _ _ _ _).1.trans (debitedLeg_side _ _)⟩

theorem bilat_legL_frame :
    (bilatModel T qty redL redS cur).legL.entryK = T.legL.entryK ∧
    (bilatModel T qty redL redS cur).legL.posPnl = T.legL.posPnl ∧
    (bilatModel T qty redL redS cur).legL.active = T.legL.active ∧
    (bilatModel T qty redL redS cur).legL.market = T.legL.market ∧
    (bilatModel T qty redL redS cur).legL.marketId = T.legL.marketId := by
  unfold bilatModel debitS debitL
  exact ⟨(syncLeg_frame _ _ _ _).2.2.1.trans (debitedLeg_frame _ _).1,
    (syncLeg_frame _ _ _ _).2.2.2.1.trans (debitedLeg_frame _ _).2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.1.trans (debitedLeg_frame _ _).2.2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.2.1.trans (debitedLeg_frame _ _).2.2.2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.2.2.trans (debitedLeg_frame _ _).2.2.2.2.1⟩

theorem bilat_legS_frame :
    (bilatModel T qty redL redS cur).legS.entryK = T.legS.entryK ∧
    (bilatModel T qty redL redS cur).legS.posPnl = T.legS.posPnl ∧
    (bilatModel T qty redL redS cur).legS.active = T.legS.active ∧
    (bilatModel T qty redL redS cur).legS.market = T.legS.market ∧
    (bilatModel T qty redL redS cur).legS.marketId = T.legS.marketId := by
  unfold bilatModel debitS debitL
  exact ⟨(syncLeg_frame _ _ _ _).2.2.1.trans (debitedLeg_frame _ _).1,
    (syncLeg_frame _ _ _ _).2.2.2.1.trans (debitedLeg_frame _ _).2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.1.trans (debitedLeg_frame _ _).2.2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.2.1.trans (debitedLeg_frame _ _).2.2.2.1,
    (syncLeg_frame _ _ _ _).2.2.2.2.2.2.trans (debitedLeg_frame _ _).2.2.2.2.1⟩

variable {T qty redL redS}

theorem bilat_leg_raw_toNat (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    (bilatModel T qty redL redS cur).legL.rawBasis.toNat + redL.toNat = T.legL.rawBasis.toNat ∧
    (bilatModel T qty redL redS cur).legS.rawBasis.toNat + redS.toNat = T.legS.rawBasis.toNat := by
  obtain ⟨e1, e2⟩ := bilat_leg_raw T qty redL redS cur
  have h1 := UInt64.le_iff_toNat_le.mp g.legL
  have h2 := UInt64.le_iff_toNat_le.mp g.legS
  rw [e1, e2, u64_sub_toNat h1, u64_sub_toNat h2]
  omega

/-- `LegWellFormed` survives a debit of at most the leg's raw basis followed by the margin sync. -/
theorem debited_legWellFormed {pid : Pubkey} {c : AccountDb} (M : Market) (H : PortfolioHeader) (L : Leg)
    (r cur : UInt64) (hle : r ≤ L.rawBasis) (wf : LegWellFormed pid c L) :
    LegWellFormed pid c (syncLeg M H (debitedLeg L r) cur) := by
  have fr := syncLeg_frame M H (debitedLeg L r) cur
  have df := debitedLeg_frame L r
  refine ⟨?_, debited_side_wf M H L r cur hle wf.2.1, ?_⟩
  · rw [fr.1, debitedLeg_side]
    split
    · exact Or.inr (Or.inr rfl)
    · exact wf.1
  · rw [fr.2.2.2.2.1, fr.2.2.2.2.2.1, df.2.2.1, df.2.2.2.1]
    exact wf.2.2

/-- `LegWellFormed` survives a non-vanishing credit on an open side followed by the margin sync. -/
theorem credited_legWellFormed {pid : Pubkey} {c : AccountDb} (M M' : Market) (H : PortfolioHeader)
    (L : Leg) (r cur : UInt64) (sd : UInt8) (hside : sd = SIDE_LONG ∨ sd = SIDE_SHORT)
    (hne : L.rawBasis + r ≠ 0) (wf : LegWellFormed pid c L) :
    LegWellFormed pid c (syncLeg M' H (creditedRaw M L sd r) cur) := by
  have fr := syncLeg_frame M' H (creditedRaw M L sd r) cur
  have cf := creditedRaw_frame M L sd r
  have open' : sd ≠ SIDE_FLAT := by
    rcases hside with e | e
    · rw [e]
      decide
    · rw [e]
      decide
  refine ⟨?_, credited_side_wf M M' H L sd r cur open' hne, ?_⟩
  · rw [fr.1, creditedRaw_side]
    split
    · exact hside.elim Or.inl fun e => Or.inr (Or.inl e)
    · exact wf.1
  · rw [fr.2.2.2.2.1, fr.2.2.2.2.2.1, cf.2.1, cf.2.2.1]
    exact wf.2.2

theorem bilat_legWellFormed {pid : Pubkey} {c : AccountDb}
    (g : BilatGuards T.mkt T.legL T.legS qty redL redS)
    (wfL : LegWellFormed pid c T.legL) (wfS : LegWellFormed pid c T.legS) :
    LegWellFormed pid c (bilatModel T qty redL redS cur).legL ∧
    LegWellFormed pid c (bilatModel T qty redL redS cur).legS := by
  unfold bilatModel debitS debitL
  exact ⟨debited_legWellFormed _ _ _ _ _ g.legL wfL, debited_legWellFormed _ _ _ _ _ g.legS wfS⟩

/-- Debiting a settled leg (`entryK = k`) leaves its unrealized PnL contribution unchanged. -/
theorem debited_legUnreal_settled (M : Market) (H : PortfolioHeader) (L : Leg) (r : UInt64) (k : Nat)
    (hk : L.entryK.toNat = k) :
    legUnreal k (syncLeg M H (debitedLeg L r) cur) = legUnreal k L := by
  have fr := syncLeg_frame M H (debitedLeg L r) cur
  unfold legUnreal
  rw [fr.2.2.1, (debitedLeg_frame L r).1, hk]
  simp

/-- List-level `sideRaw` delta of a debited leg held on side `sd`. -/
theorem debited_sideRaw_single (M : Market) (H : PortfolioHeader) (L : Leg) (r : UInt64) (sd : UInt8)
    (hs : L.side = sd) (hsd : sd ≠ SIDE_FLAT) (hle : r ≤ L.rawBasis) :
    TypedPnlSolvent.sideRaw sd [syncLeg M H (debitedLeg L r) cur] + r.toNat =
      TypedPnlSolvent.sideRaw sd [L] := by
  have fr := syncLeg_frame M H (debitedLeg L r) cur
  have le := UInt64.le_iff_toNat_le.mp hle
  subst hs
  by_cases h : L.rawBasis = r
  · have e : (syncLeg M H (debitedLeg L r) cur).side = SIDE_FLAT := by
      rw [fr.1, debitedLeg_side]
      simp only [h, ↓reduceIte]
    simp [TypedPnlSolvent.sideRaw, PureChainInvariants.sumBy, e, Ne.symm hsd, h]
  · have e : (syncLeg M H (debitedLeg L r) cur).side = L.side := by
      rw [fr.1, debitedLeg_side]
      simp only [h, ↓reduceIte]
    have er : (syncLeg M H (debitedLeg L r) cur).rawBasis.toNat + r.toNat = L.rawBasis.toNat := by
      rw [fr.2.1]
      exact debitedLeg_rawBasis_toNat L r hle
    simp [TypedPnlSolvent.sideRaw, PureChainInvariants.sumBy, e]
    omega

/-- `FrontedDebtInv` transfers across the bilateral reduction once the per-side unrealized sums agree. -/
theorem bilat_frontedDebt {legs legs' : List Leg} {U : Nat}
    (hL : sideUnreal SIDE_LONG T.mkt.kLong.toNat legs' = sideUnreal SIDE_LONG T.mkt.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs' = sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs)
    (h : FrontedDebtInv T.mkt legs U) :
    FrontedDebtInv (bilatModel T qty redL redS cur).mkt legs' U := by
  obtain ⟨rp, -, insF, -, tpp, -, -, -, -, kl, ks, -⟩ := bilat_mkt_money T qty redL redS cur
  unfold FrontedDebtInv unrealLong unrealShort at h ⊢
  rw [rp, insF, tpp, kl, ks, hL, hS]
  exact h

end Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra."
