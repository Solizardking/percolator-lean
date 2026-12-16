import Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra
import Percolator.Verify.AbstractExactCoreSpecTradeClose
import Percolator.Verify.AbstractExactCoreSpecTradeOpen

/-!
# Pure algebra for the `tradeCore` mode models (`openModel`, `closeModel`, `handoffModel`)

Exact deltas of each `tradeCore` mode on `oiLong` / `oiShort`, `rawBasisLong` / `rawBasisShort`, the
per-leg `rawBasis`, and the debt-relevant market fields, plus `OiLeRawMkt` for every mode. The hand-off
leaves all six OI / rawBasis / ADL market fields bit-for-bit invariant. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractOp23LpGrowModel (hoUpdateEwmaM)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradePrims Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeStack Percolator.Verify.AbstractExactCoreSpecTradeOpen
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractCoreSpecDefs (OiLeRawMkt)

/-- `updatePremiumEwma` only ever rewrites the `premiumEwma` field. -/
theorem hoUpdateEwmaM_eq (M : Market) (qty px mark oiRef : UInt64) :
    hoUpdateEwmaM M qty px mark oiRef =
      { M with premiumEwma := (hoUpdateEwmaM M qty px mark oiRef).premiumEwma } := by
  unfold hoUpdateEwmaM
  split
  · rfl
  · rfl

/-- The fee block only rewrites `rewardAccrued` and `premiumEwma` on the market. -/
theorem feeCredited_mkt_eq (T : TradeState) (tot qty px oiRef : UInt64) :
    (feeCredited T tot qty px oiRef).mkt =
      { T.mkt with rewardAccrued := T.mkt.rewardAccrued + tot
                   premiumEwma := (feeCredited T tot qty px oiRef).mkt.premiumEwma } := by
  unfold feeCredited
  exact hoUpdateEwmaM_eq _ _ _ _ _

theorem feeBuyer_mkt_eq (T : TradeState) (fee qty px oiRef : UInt64) :
    (feeBuyer T fee qty px oiRef).mkt =
      { T.mkt with rewardAccrued := (feeBuyer T fee qty px oiRef).mkt.rewardAccrued
                   premiumEwma := (feeBuyer T fee qty px oiRef).mkt.premiumEwma } := by
  unfold feeBuyer
  split
  · rw [feeCredited_mkt_eq]
  · rfl

theorem feeBoth_mkt_eq (T : TradeState) (fee qty px oiRef : UInt64) :
    (feeBoth T fee qty px oiRef).mkt =
      { T.mkt with rewardAccrued := (feeBoth T fee qty px oiRef).mkt.rewardAccrued
                   premiumEwma := (feeBoth T fee qty px oiRef).mkt.premiumEwma } := by
  unfold feeBoth
  split
  · rw [feeCredited_mkt_eq]
  · rfl

theorem feeBuyer_legs (T : TradeState) (fee qty px oiRef : UInt64) :
    (feeBuyer T fee qty px oiRef).legL = T.legL ∧ (feeBuyer T fee qty px oiRef).legS = T.legS ∧
    (feeBuyer T fee qty px oiRef).hdrL = T.hdrL := by
  unfold feeBuyer feeCredited
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem feeBoth_legs (T : TradeState) (fee qty px oiRef : UInt64) :
    (feeBoth T fee qty px oiRef).legL = T.legL ∧ (feeBoth T fee qty px oiRef).legS = T.legS := by
  unfold feeBoth feeCredited
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The exec spread conserves the two headers' total capital. -/
theorem spread_capital_conserved {T : TradeState} {qty px : UInt64} (ok : SpreadOk T qty px) :
    (spreadModel T qty px).hdrL.capital.toNat + (spreadModel T qty px).hdrS.capital.toNat =
      T.hdrL.capital.toNat + T.hdrS.capital.toNat := by
  unfold SpreadOk at ok
  obtain ⟨-, ok⟩ := ok
  unfold spreadModel payLS paySL
  generalize spreadAmt T.mkt qty px = a at ok ⊢
  by_cases hgt : px > T.mkt.markPrice
  · simp only [hgt, ↓reduceIte] at ok ⊢
    by_cases hz : a = 0
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      have le := UInt64.le_iff_toNat_le.mp ok.1
      rw [u64_sub_toNat le, u64_add_toNat ok.2]
      omega
  · simp only [hgt, ↓reduceIte] at ok ⊢
    by_cases hz : a = 0
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      have le := UInt64.le_iff_toNat_le.mp ok.1
      rw [u64_sub_toNat le, u64_add_toNat ok.2]
      omega

/-- Equality of the six OI / rawBasis / ADL fields and the five debt-relevant fields of two markets. -/
def MktCore (A B : Market) : Prop :=
  A.oiLong = B.oiLong ∧ A.oiShort = B.oiShort ∧ A.rawBasisLong = B.rawBasisLong ∧
  A.rawBasisShort = B.rawBasisShort ∧ A.adlLong = B.adlLong ∧ A.adlShort = B.adlShort ∧
  A.realizedPool = B.realizedPool ∧ A.insFronted = B.insFronted ∧ A.totalPosPnl = B.totalPosPnl ∧
  A.kLong = B.kLong ∧ A.kShort = B.kShort

theorem MktCore.trans {A B C : Market} (x : MktCore A B) (y : MktCore B C) : MktCore A C :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, x.2.2.1.trans y.2.2.1, x.2.2.2.1.trans y.2.2.2.1,
    x.2.2.2.2.1.trans y.2.2.2.2.1, x.2.2.2.2.2.1.trans y.2.2.2.2.2.1,
    x.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.trans y.2.2.2.2.2.2.2.2.2.2⟩

theorem debitedMkt_core (M : Market) (L : Leg) (r : UInt64) : MktCore (debitedMkt M L r) M := by
  rw [debitedMkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem creditedMkt_core (M : Market) (L : Leg) : MktCore (creditedMkt M L) M := by
  rw [creditedMkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem feeBuyer_core (T : TradeState) (fee qty px oiRef : UInt64) :
    MktCore (feeBuyer T fee qty px oiRef).mkt T.mkt := by
  rw [feeBuyer_mkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem feeBoth_core (T : TradeState) (fee qty px oiRef : UInt64) :
    MktCore (feeBoth T fee qty px oiRef).mkt T.mkt := by
  rw [feeBoth_mkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem handoffPaid_frame (T : TradeState) (mode : UInt8) (qty px : UInt64) :
    (handoffPaid T mode qty px).mkt = T.mkt ∧ (handoffPaid T mode qty px).legL = T.legL ∧
    (handoffPaid T mode qty px).legS = T.legS ∧ (handoffPaid T mode qty px).dex = T.dex := by
  have a := spreadModel_frame T.swap qty px
  have b := spreadModel_frame T qty px
  unfold handoffPaid
  split
  · exact ⟨a.2.1, a.2.2.2, a.2.2.1, a.1⟩
  · exact ⟨b.2.1, b.2.2.1, b.2.2.2, b.1⟩

variable (T : TradeState) (mode : UInt8) (qty px cur oiSide x redL redS : UInt64)

theorem handoff_core : MktCore (handoffModel T mode qty px cur oiSide x).mkt T.mkt := by
  have e := (handoffPaid_frame (debitL T x cur) mode qty px).1
  have k := feeBuyer_core (handoffPaid (debitL T x cur) mode qty px)
    (feeVal (handoffPaid (debitL T x cur) mode qty px).mkt qty) qty px oiSide
  have j : MktCore (handoffPaid (debitL T x cur) mode qty px).mkt T.mkt := by
    rw [e]
    exact debitedMkt_core _ _ _
  exact (creditedMkt_core _ _).trans (k.trans j)

/-- A hand-off leaves `oiLong`, `oiShort`, `rawBasisLong`, `rawBasisShort`, `adlLong`, `adlShort`
    bit-for-bit invariant. -/
theorem handoff_mkt_oi :
    (handoffModel T mode qty px cur oiSide x).mkt.oiLong = T.mkt.oiLong ∧
    (handoffModel T mode qty px cur oiSide x).mkt.oiShort = T.mkt.oiShort ∧
    (handoffModel T mode qty px cur oiSide x).mkt.rawBasisLong = T.mkt.rawBasisLong ∧
    (handoffModel T mode qty px cur oiSide x).mkt.rawBasisShort = T.mkt.rawBasisShort ∧
    (handoffModel T mode qty px cur oiSide x).mkt.adlLong = T.mkt.adlLong ∧
    (handoffModel T mode qty px cur oiSide x).mkt.adlShort = T.mkt.adlShort := by
  obtain ⟨a, b, c, d, e, f, -⟩ := handoff_core T mode qty px cur oiSide x
  exact ⟨a, b, c, d, e, f⟩

theorem handoff_mkt_money :
    (handoffModel T mode qty px cur oiSide x).mkt.realizedPool = T.mkt.realizedPool ∧
    (handoffModel T mode qty px cur oiSide x).mkt.insFronted = T.mkt.insFronted ∧
    (handoffModel T mode qty px cur oiSide x).mkt.totalPosPnl = T.mkt.totalPosPnl ∧
    (handoffModel T mode qty px cur oiSide x).mkt.kLong = T.mkt.kLong ∧
    (handoffModel T mode qty px cur oiSide x).mkt.kShort = T.mkt.kShort := by
  obtain ⟨-, -, -, -, -, -, g⟩ := handoff_core T mode qty px cur oiSide x
  exact g

theorem handoff_oiLeRaw (h : OiLeRawMkt T.mkt) :
    OiLeRawMkt (handoffModel T mode qty px cur oiSide x).mkt := by
  obtain ⟨a, b, c, d, -⟩ := handoff_core T mode qty px cur oiSide x
  unfold OiLeRawMkt at h ⊢
  rw [a, b, c, d]
  exact h

/-- A hand-off moves exactly `x` of raw basis from the seller leg to the buyer leg. -/
theorem handoff_leg_raw :
    (handoffModel T mode qty px cur oiSide x).legL.rawBasis = T.legL.rawBasis - x ∧
    (handoffModel T mode qty px cur oiSide x).legS.rawBasis = T.legS.rawBasis + x := by
  obtain ⟨-, eL, eS, -⟩ := handoffPaid_frame (debitL T x cur) mode qty px
  obtain ⟨fL, fS, -⟩ := feeBuyer_legs (handoffPaid (debitL T x cur) mode qty px)
    (handoffFee T mode qty px cur x) qty px oiSide
  unfold handoffModel handoffFeed creditS
  refine ⟨?_, (syncLeg_frame _ _ _ _).2.1.trans ((creditedRaw_rawBasis _ _ _ _).trans ?_)⟩
  · show (feeBuyer _ _ _ _ _).legL.rawBasis = _
    rw [fL, eL]
    exact (syncLeg_frame _ _ _ _).2.1.trans (debitedLeg_rawBasis _ _)
  · rw [fS, eS]
    rfl

/-- The mode 1 close has exactly the market and legs of the bilateral reduction. -/
theorem close_frame :
    (closeModel T qty px cur redL redS).mkt = (bilatModel T qty redL redS cur).mkt ∧
    (closeModel T qty px cur redL redS).legL = (bilatModel T qty redL redS cur).legL ∧
    (closeModel T qty px cur redL redS).legS = (bilatModel T qty redL redS cur).legS ∧
    (closeModel T qty px cur redL redS).dex = T.dex := by
  obtain ⟨a, b, c, d⟩ := spreadModel_frame (bilatModel T qty redL redS cur).swap qty px
  exact ⟨b, d, c, a⟩

theorem close_oiLeRaw (g : BilatGuards T.mkt T.legL T.legS qty redL redS) :
    OiLeRawMkt (closeModel T qty px cur redL redS).mkt := by
  rw [(close_frame T qty px cur redL redS).1]
  exact bilat_oiLeRaw cur g

theorem open_core (T : TradeState) (qty px cur : UInt64) :
    MktCore (openModel T qty px cur).mkt (openMkt T.mkt (openPaid T qty px).mkt qty) :=
  (creditedMkt_core _ _).trans (creditedMkt_core _ _)

theorem open_mkt_oi :
    (openModel T qty px cur).mkt.oiLong = T.mkt.oiLong + qty ∧
    (openModel T qty px cur).mkt.oiShort = T.mkt.oiShort + qty ∧
    (openModel T qty px cur).mkt.rawBasisLong = T.mkt.rawBasisLong + openAddL T.mkt qty ∧
    (openModel T qty px cur).mkt.rawBasisShort = T.mkt.rawBasisShort + openAddS T.mkt qty := by
  obtain ⟨a, b, c, d, -⟩ := open_core T qty px cur
  rw [a, b, c, d]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem open_mkt_money :
    (openModel T qty px cur).mkt.realizedPool = T.mkt.realizedPool ∧
    (openModel T qty px cur).mkt.insFronted = T.mkt.insFronted ∧
    (openModel T qty px cur).mkt.totalPosPnl = T.mkt.totalPosPnl ∧
    (openModel T qty px cur).mkt.kLong = T.mkt.kLong ∧
    (openModel T qty px cur).mkt.kShort = T.mkt.kShort := by
  obtain ⟨-, -, -, -, -, -, g⟩ := open_core T qty px cur
  obtain ⟨-, -, -, -, -, -, k⟩ := feeBoth_core (spreadModel T qty px) (feeVal T.mkt qty) qty px
    (openOiRef T.mkt qty)
  rw [(spreadModel_frame T qty px).2.1] at k
  exact ⟨g.1.trans k.1, g.2.1.trans k.2.1, g.2.2.1.trans k.2.2.1, g.2.2.2.1.trans k.2.2.2.1,
    g.2.2.2.2.trans k.2.2.2.2⟩

theorem open_oi_toNat (g : OpenGuards T.mkt qty) :
    (openModel T qty px cur).mkt.oiLong.toNat = T.mkt.oiLong.toNat + qty.toNat ∧
    (openModel T qty px cur).mkt.oiShort.toNat = T.mkt.oiShort.toNat + qty.toNat := by
  obtain ⟨a, b, -⟩ := open_mkt_oi T qty px cur
  rw [a, b, u64_add_toNat g.oiL, u64_add_toNat g.oiS]
  exact ⟨rfl, rfl⟩

theorem open_raw_toNat (g : OpenGuards T.mkt qty) :
    (openModel T qty px cur).mkt.rawBasisLong.toNat =
      T.mkt.rawBasisLong.toNat + (openAddL T.mkt qty).toNat ∧
    (openModel T qty px cur).mkt.rawBasisShort.toNat =
      T.mkt.rawBasisShort.toNat + (openAddS T.mkt qty).toNat := by
  obtain ⟨-, -, c, d⟩ := open_mkt_oi T qty px cur
  rw [c, d, u64_add_toNat g.rawL, u64_add_toNat g.rawS]
  exact ⟨rfl, rfl⟩

/-- A successful open leaves `oi ≤ rawBasis` on both sides, whatever the pre-state. -/
theorem open_oiLeRaw (g : OpenGuards T.mkt qty) : OiLeRawMkt (openModel T qty px cur).mkt := by
  obtain ⟨a, b, c, d⟩ := open_mkt_oi T qty px cur
  unfold OiLeRawMkt
  rw [a, b, c, d]
  exact ⟨UInt64.le_iff_toNat_le.mp g.adlL, UInt64.le_iff_toNat_le.mp g.adlS⟩

/-- An open credits exactly the post-ADL raw increments to the two legs. -/
theorem open_leg_raw :
    (openModel T qty px cur).legL.rawBasis = T.legL.rawBasis + openAddL T.mkt qty ∧
    (openModel T qty px cur).legS.rawBasis = T.legS.rawBasis + openAddS T.mkt qty := by
  obtain ⟨fL, fS⟩ := feeBoth_legs (spreadModel T qty px) (feeVal T.mkt qty) qty px (openOiRef T.mkt qty)
  obtain ⟨-, -, eL, eS⟩ := spreadModel_frame T qty px
  unfold openModel creditS creditL
  refine ⟨(syncLeg_frame _ _ _ _).2.1.trans ((creditedRaw_rawBasis _ _ _ _).trans ?_),
    (syncLeg_frame _ _ _ _).2.1.trans ((creditedRaw_rawBasis _ _ _ _).trans ?_)⟩
  · show (openPaid T qty px).legL.rawBasis + _ = _
    unfold openPaid
    rw [fL, eL]
  · show (openPaid T qty px).legS.rawBasis + _ = _
    unfold openPaid
    rw [fS, eS]

end Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra."
