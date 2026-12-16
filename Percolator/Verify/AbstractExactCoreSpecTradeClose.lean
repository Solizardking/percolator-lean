import Percolator.Verify.AbstractExactCoreSpecTradeHandoff

/-!
# Exact record-level spec for the `tradeCore` bilateral close tail (mode 1)

`closeTail` is the compiled code of `tradeCore` mode 1 after the two `settleAndRefreshLeg` calls and up
to (not including) the two final `freeLegIfEmpty` calls. `closeModel` is its pure `TradeState`
post-state (`bilatModel` then the buyer-pays exec spread), parametric in the two raw reductions.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeClose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade (sideCap_rule)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradePrims
open Percolator.Verify.AbstractExactCoreSpecTradeBilat

/-- `tradeCore` mode 1 after both settles, up to the two final `freeLegIfEmpty` (verbatim kernel code). -/
def closeTail (mData fLData fSData : Ptr) (allowWideClose : UInt8)
    (slotL slotS qty execPrice freshCtx curSlot : UInt64) (k : SolanaM Unit) : SolanaM Unit := do
  let lpL := legPtrAt fLData slotL
  let lpS := legPtrAt fSData slotS
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rLegL ← Leg.get_rawBasis lpL
  let rLegS ← Leg.get_rawBasis lpS
  let rMktL ← Market.get_rawBasisLong mData
  let rMktS ← Market.get_rawBasisShort mData
  let redL ← sideCapAndRedU64 oiL rMktL rLegL qty
  let redS ← sideCapAndRedU64 oiS rMktS rLegS qty
  bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
  applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
  let markP ← Market.get_markPrice mData
  if execPrice != 0 && execPrice != markP then
    if execPrice > markP then
      requirePortfolioIm fSData freshCtx curSlot
    else
      requirePortfolioIm fLData freshCtx curSlot
  k

/-- Pure post-state of `closeTail`: bilateral reduction, then the exec spread (buyer pays above mark). -/
def closeModel (T : TradeState) (qty px cur redL redS : UInt64) : TradeState :=
  (spreadModel (bilatModel T qty redL redS cur).swap qty px).swap

/-- Everything a successful `closeTail` run establishes on the post-settle records. -/
structure CloseOk (T : TradeState) (qty px cur redL redS : UInt64) : Prop where
  bilat : BilatOk T qty redL redS
  spread : SpreadOk (bilatModel T qty redL redS cur).swap qty px

/-- The optional paying-side `requirePortfolioIm` of a bilateral close only touches the stack. -/
theorem closeIm_skip {α : Type} {c b : Prop} [Decidable c] [Decidable b] {pL pS fc cur : UInt64}
    {k : SolanaM α} {a : α} {s t : SvmState} (room : StackRoom s 320)
    (h : (if c then (if b then (do
          requirePortfolioIm pS fc cur
          k) else (do
          requirePortfolioIm pL fc cur
          k)) else k) s = .ok a t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ StackStep s u 320 ∧ k u = .ok a t := by
  split at h
  · split at h
    all_goals
      bdn _ u hk
      obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ room hk
      exact ⟨u, mem, st, h⟩
  · exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, h⟩

/-- Exact refinement of the `tradeCore` bilateral close tail (mode 1): the six records read as
    `closeModel` at the raw reductions the two `sideCapAndRedU64` runs returned, `CloseOk` and the
    `sideCapAndRedU64` bounds hold, and the continuation
    (the two `freeLegIfEmpty` calls) runs from that state. -/
theorem closeTail_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {wide : UInt8} {qty px fc cur : UInt64} {k : SolanaM Unit}
    {s t : SvmState} {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 480)
    (h : closeTail m pL pS wide iL iS qty px fc cur k s = .ok () t) :
    ∃ redL redS s1 s2 u,
      sideCapAndRedU64 T.mkt.oiLong T.mkt.rawBasisLong T.legL.rawBasis qty s = .ok redL s1 ∧
      sideCapAndRedU64 T.mkt.oiShort T.mkt.rawBasisShort T.legS.rawBasis qty s1 = .ok redS s2 ∧
      SideCapOk T.mkt.oiLong T.mkt.rawBasisLong T.legL.rawBasis qty redL ∧
      SideCapOk T.mkt.oiShort T.mkt.rawBasisShort T.legS.rawBasis qty redS ∧
      Reads u d m pL pS iL iS (closeModel T qty px cur redL redS) ∧ StackStep s u 480 ∧
      OtherLegs s u pL iL ∧ OtherLegs s u pS iS ∧ CloseOk T qty px cur redL redS ∧
      k u = .ok () t := by
  unfold closeTail at h
  dsimp only at h
  replace h := HandlerStepAuto.step_get (Market.get_oiLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_oiShort_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisLong_ok_iff _) h
  replace h := HandlerStepAuto.step_get (Market.get_rawBasisShort_ok_iff _) h
  rw [r.mkt, r.legL, r.legS] at h
  bdn redL s1 hx1
  obtain ⟨f1, st1⟩ := sideCap_rule (Nat.le_trans (by decide) room.1) room.2 hx1
  have m1 := f1.to_memStackOr room.2
  have room1 : StackRoom s1 464 := StackStep.room_after (need := 464) room st1
  bdn redS s2 hx2
  obtain ⟨f2, st2⟩ := sideCap_rule (Nat.le_trans (by decide) room1.1) room1.2 hx2
  have m2 := f2.to_memStackOr room1.2
  have room2 : StackRoom s2 448 := StackStep.room_after (need := 448) room1 st2
  have r2 := (r.stackOnly qf hiL hiS m1).stackOnly qf hiL hiS m2
  bdn _ s3 hb
  obtain ⟨r3, st3, oL3, oS3, g⟩ := bilateralReduceCore_exact qf hiL hiS r2 (room2.mono (by decide)) hb
  have room3 : StackRoom s3 336 := StackStep.room_after (need := 336) room2 st3
  bdn _ s4 hsp
  obtain ⟨r4, st4, oS4, oL4, okSp⟩ := applyExecSpread_exact qf.swap hiS hiL r3.swap (room3.mono (by decide)) hsp
  have room4 : StackRoom s4 320 := StackStep.room_after (need := 320) room3 st4
  replace h := HandlerStepAuto.step_get (Market.get_markPrice_ok_iff _) h
  obtain ⟨u, m5, st5, h⟩ := closeIm_skip room4 h
  have r5 := r4.swap.stackOnly qf hiL hiS m5
  have fL := qf.pfL
  have fS := qf.pfS
  have b1 := AbstractCensorshipBounds.sideCapAndRedU64_spec (room.mono (by decide)) hx1
  have b2 := AbstractCensorshipBounds.sideCapAndRedU64_spec (room1.mono (by decide)) hx2
  exact ⟨redL, redS, s1, s2, u, hx1, hx2, b1, b2, r5,
    ((st1.trans st2).trans (st3.trans (st4.trans st5))).mono (by omega),
    (OtherLegs.of_stack fL iL m1).trans ((OtherLegs.of_stack fL iL m2).trans (oL3.trans (oL4.trans
      (OtherLegs.of_stack fL iL m5)))),
    (OtherLegs.of_stack fS iS m1).trans ((OtherLegs.of_stack fS iS m2).trans (oS3.trans (oS4.trans
      (OtherLegs.of_stack fS iS m5)))), ⟨g, okSp⟩, h⟩

end Percolator.Verify.AbstractExactCoreSpecTradeClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeClose."
