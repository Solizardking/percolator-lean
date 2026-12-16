import Percolator.Verify.AbstractOpenStepDefs
import Percolator.Verify.TypedCoreMarketIdKernels
import Percolator.Verify.TypedLiqPrefix
import Percolator.Verify.AbstractExactCoreSpecTradeAlgebra

/-!
# Market-id and leg-field facts of the leg kernels

`settleAndRefreshLeg`, `debitLegRaw` and `findOrAllocLegSlot` keep the market id of the market and of the
traded leg slot, and `debitLegRaw` only flattens a leg whose raw basis reaches zero.
-/

namespace Percolator.Verify.AbstractOpenStepFields
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractOpenStepDefs

theorem settleAndRefreshLeg_mktId_legId {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId :=
  ⟨((TypedCoreMarketIdKernels.settleAndRefreshLeg_idk pf hi cur ab).run (fun _ => room) h).2,
    (TypedLiqPrefix.settleAndRefreshLeg_leg_id pf hi room h).2.1⟩

open AbstractExactCoreSpecTradeAlgebra AbstractExactCoreSpecTradeLeg in
theorem debitLegRaw_fields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {rawSub curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK ∧
    ((Leg.read t (legPtrAt p i)).rawBasis = 0 → (Leg.read t (legPtrAt p i)).side = SIDE_FLAT) ∧
    ((Leg.read t (legPtrAt p i)).rawBasis ≠ 0 →
      (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side) := by
  obtain ⟨c, -⟩ := debitLegRaw_exact pf hi Ctx.init room h
  have fd := debitedLeg_frame (Leg.read s (legPtrAt p i)) rawSub
  rw [c.rm, c.rl, debitedMkt_eq]
  exact ⟨rfl, fd.2.2.2.2.1, fd.1,
    fun h0 => (debitedLeg_side _ _).trans (ite_eq_left (sub_zero_iff.mp ((debitedLeg_rawBasis _ _).symm.trans h0))),
    fun hne => (debitedLeg_side _ _).trans
      (ite_eq_right fun e => hne ((debitedLeg_rawBasis _ _).trans (sub_zero_iff.mpr e)))⟩

theorem findOrAllocLegSlot_marketId {d m p key mid i : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (h : findOrAllocLegSlot p key mid s = .ok i t) :
    (Leg.read t (legPtrAt p i)).marketId = mid ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 →
      t = s ∧ (Leg.read s (legPtrAt p i)).marketId = mid) := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hRes⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  by_cases hlt : found < MAX_LEGS
  all_goals simp only [hlt, ↓reduceIte] at rest
  · svm_peel_body rest
    subst i t
    have hMid : (Leg.read s (legPtrAt p found)).marketId = mid :=
      hRes.elim (fun ⟨_, _, hM, _⟩ => hM.2) fun ⟨hEq, _⟩ => absurd (hEq ▸ hlt) (by decide)
    exact ⟨hMid, fun _ => ⟨rfl, hMid⟩⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨rfl, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    exact ⟨by svm_pres_close, absurd (unused hi)⟩

end Percolator.Verify.AbstractOpenStepFields

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepFields."
