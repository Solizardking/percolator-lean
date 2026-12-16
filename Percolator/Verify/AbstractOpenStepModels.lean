import Percolator.Verify.AbstractOpenStepAlgebra

/-!
# Equity summaries of the exact `tradeCore` mode models

For each exact record model of `AbstractExactCoreSpecTrade*` (`openModel`, `closeModel`,
`handoffModel`) this leaf derives, from the exported run guards alone, the per-portfolio `SideTail`
equity summary, the `Credited` / `Debited` field summary of the traded legs, and the preservation of the
price / bps / `K` / id fields of the market. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOpenStepModels

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradePrims Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeOpen Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff
open Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra Percolator.Verify.AbstractExactCoreSpecTradeModesNat
open Percolator.Verify.AbstractReduceOnlyCoreHelpers (debitedLeg debitedMkt)
open Percolator.Verify.TypedAdlReduceMath (baseRedMktAdl)
open Percolator.Verify.AbstractOpenStepAlgebra

theorem creditedMkt_px (M : Market) (L : Leg) : MktPriceBpsKEq (creditedMkt M L) M := by
  rw [creditedMkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem debitedMkt_px (M : Market) (L : Leg) (r : UInt64) : MktPriceBpsKEq (debitedMkt M L r) M := by
  rw [debitedMkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem feeBoth_px (T : TradeState) (fee qty px oiRef : UInt64) :
    MktPriceBpsKEq (feeBoth T fee qty px oiRef).mkt T.mkt := by
  rw [feeBoth_mkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem feeBuyer_px (T : TradeState) (fee qty px oiRef : UInt64) :
    MktPriceBpsKEq (feeBuyer T fee qty px oiRef).mkt T.mkt := by
  rw [feeBuyer_mkt_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {T : TradeState} {qty px redL redS oiSide x : UInt64} {mode : UInt8}

/-- An open keeps the price, bps, `K` and id fields of the market. -/
theorem open_px (T : TradeState) (qty px cur : UInt64) : MktPriceBpsKEq (openModel T qty px cur).mkt T.mkt := by
  have k := feeBoth_px (spreadModel T qty px) (feeVal T.mkt qty) qty px (openOiRef T.mkt qty)
  rw [(spreadModel_frame T qty px).2.1] at k
  exact (creditedMkt_px _ _).trans ((creditedMkt_px _ _).trans k)

/-- Equity summary of an open on both portfolios. -/
theorem open_sideTail (cur : UInt64) (ok : OpenOk T qty px) (band : Band T.mkt px) :
    SideTail T.mkt qty px true (tradeFeeNat qty T.mkt.markPrice T.mkt.tradeFeeBps) T.hdrL
      (openModel T qty px cur).hdrL T.legL (openModel T qty px cur).legL ∧
    SideTail T.mkt qty px true (tradeFeeNat qty T.mkt.markPrice T.mkt.tradeFeeBps) T.hdrS
      (openModel T qty px cur).hdrS T.legS (openModel T qty px cur).legS := by
  obtain ⟨pL, pS⟩ := open_paid_legs T qty px
  obtain ⟨tL, tS⟩ := spread_locked T qty px
  obtain ⟨fL, fS, gL, gS⟩ := feeBoth_hdr (spreadModel T qty px) (feeVal T.mkt qty) qty px
    (openOiRef T.mkt qty) fun h => ⟨(ok.fee h).1, (ok.fee h).2.1⟩
  rw [feeVal_toNat ok.feeNat] at fL fS
  exact ⟨SideTail.credit cur pL (fun X => (spread_delta ok.spread (fun _ => band) X).1) tL fL gL
      ok.creditL.lock,
    SideTail.credit cur pS (fun X => (spread_delta ok.spread (fun _ => band) X).2) tS fS gS
      ok.creditS.lock⟩

/-- Both legs of an open are `Credited` against the pre-tail market. -/
theorem open_credited (cur : UInt64) (hq : 0 < qty.toNat) (ok : OpenOk T qty px) :
    Credited T.mkt T.legL (openModel T qty px cur).legL SIDE_LONG ∧
    Credited T.mkt T.legS (openModel T qty px cur).legS SIDE_SHORT := by
  obtain ⟨pL, pS⟩ := open_paid_legs T qty px
  obtain ⟨geL, geS⟩ := open_add_ge ok.guards
  have neL : (openPaid T qty px).legL.rawBasis + openAddL T.mkt qty ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ok.creditL.raw] at z
    simp only [UInt64.toNat_zero] at z
    omega
  have neS : (openPaid T qty px).legS.rawBasis + openAddS T.mkt qty ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ok.creditS.raw] at z
    simp only [UInt64.toNat_zero] at z
    omega
  have k := feeBoth_px (spreadModel T qty px) (feeVal T.mkt qty) qty px (openOiRef T.mkt qty)
  rw [(spreadModel_frame T qty px).2.1] at k
  have c := creditedMkt_px (openMkt T.mkt (openPaid T qty px).mkt qty) (openPaid T qty px).legL
  exact ⟨credited_of cur pL k.2.2.2.2.1 k.2.2.2.2.2.1 (by decide) neL,
    credited_of cur pS (c.2.2.2.2.1.trans k.2.2.2.2.1) (c.2.2.2.2.2.1.trans k.2.2.2.2.2.1) (by decide) neS⟩

/-- The bilateral reduction keeps the price, bps, `K` and id fields of the market. -/
theorem bilat_px (T : TradeState) (qty redL redS cur : UInt64) :
    MktPriceBpsKEq (bilatModel T qty redL redS cur).mkt T.mkt :=
  (debitedMkt_px _ _ _).trans ((debitedMkt_px _ _ _).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem close_px (T : TradeState) (qty px cur redL redS : UInt64) :
    MktPriceBpsKEq (closeModel T qty px cur redL redS).mkt T.mkt := by
  rw [(close_frame T qty px cur redL redS).1]
  exact bilat_px T qty redL redS cur

/-- Equity summary of a bilateral close, after both `freeLegIfEmpty`, on both portfolios. -/
theorem close_sideTail {cl : Bool} (cur : UInt64) (ok : CloseOk T qty px cur redL redS)
    (band : cl = true → Band (bilatModel T qty redL redS cur).mkt px) :
    SideTail (bilatModel T qty redL redS cur).mkt qty px cl 0 T.hdrL
      (closeModel T qty px cur redL redS).hdrL T.legL (freedLeg (closeModel T qty px cur redL redS).legL) ∧
    SideTail (bilatModel T qty redL redS cur).mkt qty px cl 0 T.hdrS
      (closeModel T qty px cur redL redS).hdrS T.legS (freedLeg (closeModel T qty px cur redL redS).legS) := by
  obtain ⟨-, eL, eS, -⟩ := close_frame T qty px cur redL redS
  obtain ⟨tS, tL⟩ := spread_locked (bilatModel T qty redL redS cur).swap qty px
  have spd := fun X => spread_delta (cl := cl) ok.spread band X
  exact ⟨SideTail.debit cur ok.bilat.debitL.lock (fun X => (spd X).2) tL (congrArg freedLeg eL),
    SideTail.debit cur ok.bilat.debitS.lock (fun X => (spd X).1) tS (congrArg freedLeg eS)⟩

/-- Both legs of a bilateral close are `Debited`. -/
theorem close_debited (T : TradeState) (qty px cur redL redS : UInt64) :
    Debited T.legL (freedLeg (closeModel T qty px cur redL redS).legL) ∧
    Debited T.legS (freedLeg (closeModel T qty px cur redL redS).legS) := by
  obtain ⟨-, eL, eS, -⟩ := close_frame T qty px cur redL redS
  rw [eL, eS]
  exact ⟨debited_of _ _ _ _ _, debited_of _ _ _ _ _⟩

/-- A hand-off keeps the price, bps, `K` and id fields of the market. -/
theorem handoff_px (T : TradeState) (mode : UInt8) (qty px cur oiSide x : UInt64) :
    MktPriceBpsKEq (handoffModel T mode qty px cur oiSide x).mkt T.mkt := by
  have a := creditedMkt_px (handoffFeed T mode qty px cur oiSide x).mkt (handoffFeed T mode qty px cur oiSide x).legS
  have b := feeBuyer_px (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x) qty px oiSide
  have c : MktPriceBpsKEq (debitL T x cur).mkt T.mkt := debitedMkt_px _ _ _
  rw [← (handoffPaid_frame (debitL T x cur) mode qty px).1] at c
  exact a.trans (b.trans c)

/-- Equity summary of a hand-off (seller `L` after `freeLegIfEmpty`, buyer `S`). -/
theorem handoff_sideTail (cur : UInt64) (ok : HandoffOk T mode qty px cur oiSide x)
    (band : Band (debitL T x cur).mkt px) :
    SideTail (debitL T x cur).mkt qty px true 0 T.hdrL (handoffModel T mode qty px cur oiSide x).hdrL T.legL
      (freedLeg (handoffModel T mode qty px cur oiSide x).legL) ∧
    SideTail (debitL T x cur).mkt qty px true
      (tradeFeeNat qty (debitL T x cur).mkt.markPrice (debitL T x cur).mkt.tradeFeeBps) T.hdrS
      (handoffModel T mode qty px cur oiSide x).hdrS T.legS (handoffModel T mode qty px cur oiSide x).legS := by
  have eLeg := handoff_legL_eq T mode qty px cur oiSide x
  have eS := handoff_feed_legS T mode qty px cur oiSide x
  have pm := (handoffPaid_frame (debitL T x cur) mode qty px).1
  have hL : (handoffModel T mode qty px cur oiSide x).hdrL = (handoffPaid (debitL T x cur) mode qty px).hdrL :=
    (feeBuyer_legs (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x) qty px oiSide).2.2
  have spd : (∀ X, SpreadDelta (debitL T x cur).mkt qty px true ((debitL T x cur).hdrL.capital.toNat + X)
        ((handoffPaid (debitL T x cur) mode qty px).hdrL.capital.toNat + X)) ∧
      (∀ X, SpreadDelta (debitL T x cur).mkt qty px true ((debitL T x cur).hdrS.capital.toNat + X)
        ((handoffPaid (debitL T x cur) mode qty px).hdrS.capital.toNat + X)) ∧
      (handoffPaid (debitL T x cur) mode qty px).hdrL.totalLockedMm = (debitL T x cur).hdrL.totalLockedMm ∧
      (handoffPaid (debitL T x cur) mode qty px).hdrS.totalLockedMm = (debitL T x cur).hdrS.totalLockedMm := by
    have so := ok.spread
    unfold HandoffSpreadOk at so
    unfold handoffPaid
    by_cases h2 : (mode == 2) = true
    · rw [ite_eq_left h2] at so ⊢
      obtain ⟨a, b⟩ := spread_locked (debitL T x cur).swap qty px
      exact ⟨fun X => (spread_delta so (fun _ => band) X).2, fun X => (spread_delta so (fun _ => band) X).1, b, a⟩
    · rw [ite_eq_right h2] at so ⊢
      obtain ⟨a, b⟩ := spread_locked (debitL T x cur) qty px
      exact ⟨fun X => (spread_delta so (fun _ => band) X).1, fun X => (spread_delta so (fun _ => band) X).2, a, b⟩
  obtain ⟨pay, t2⟩ := feeBuyer_hdr (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x)
    qty px oiSide fun h => (ok.fee h).1
  have fv : (handoffFee T mode qty px cur x).toNat =
      tradeFeeNat qty (debitL T x cur).mkt.markPrice (debitL T x cur).mkt.tradeFeeBps :=
    (feeVal_toNat ok.feeNat).trans (by rw [pm])
  rw [fv] at pay
  refine ⟨?_, SideTail.credit cur eS spd.2.1 spd.2.2.2 pay t2 ok.credit.lock⟩
  rw [hL, eLeg]
  exact SideTail.debit cur ok.debit.lock spd.1 spd.2.2.1 rfl

/-- Leg field summaries of a hand-off: the seller leg is `Debited`, the buyer leg `Credited`. -/
theorem handoff_legs {oi rM : UInt64} (cur : UInt64) (bnd : SideCapOk oi rM T.legL.rawBasis qty x)
    (ok : HandoffOk T mode qty px cur oiSide x) :
    Debited T.legL (freedLeg (handoffModel T mode qty px cur oiSide x).legL) ∧
    Credited (debitL T x cur).mkt T.legS (handoffModel T mode qty px cur oiSide x).legS
      (if mode == 2 then SIDE_LONG else SIDE_SHORT) := by
  rw [handoff_legL_eq]
  refine ⟨debited_of _ _ _ _ _, ?_⟩
  have ne : (handoffFeed T mode qty px cur oiSide x).legS.rawBasis + x ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ok.credit.raw] at z
    simp only [UInt64.toNat_zero] at z
    have pos := bnd.2.2.1
    omega
  have k := feeBuyer_px (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x) qty px oiSide
  rw [(handoffPaid_frame (debitL T x cur) mode qty px).1] at k
  have hside : (if mode == 2 then SIDE_LONG else SIDE_SHORT) ≠ SIDE_FLAT := by
    split
    · decide
    · decide
  exact credited_of cur (handoff_feed_legS T mode qty px cur oiSide x) k.2.2.2.2.1 k.2.2.2.2.2.1 hside ne

end Percolator.Verify.AbstractOpenStepModels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepModels."
