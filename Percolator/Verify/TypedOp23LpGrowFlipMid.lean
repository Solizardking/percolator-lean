import Percolator.Verify.TypedOp23LpGrowFlipHyps

/-!
Shared post-Step-1 mid-state lemmas for Case C (`tradeNettedCore` `mode = 4` Atomic LP Flip):
- `flip_taker_mid_leg`: proves Taker's partially closed leg remains active on its original side
  with `rawBasis = L.rawBasis - red > 0`
- `flip_lp_mid_zero_cap`: proves LP's fully-closed leg has `legCloseCapU64 = 0` on its old side
- `flip_mid_oi_facts`: proves post-Step-1 `0 < oiSide ≤ rawSide` and `LTakerMid.rawBasis ≤ rawSide`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledStep
open Percolator.Verify.TypedOp23LpGrowFlipAux

theorem flip_taker_mid_leg {H : PortfolioHeader} {L : Leg} {M_set M_mid : Market}
    {red curSlot mid : UInt64} {side : UInt8}
    (hAct : L.active ≠ 0) (hMid : L.marketId = mid) (hSide : L.side = side) (hLt : red < L.rawBasis) :
    let Lp := postCloseLeg (settleFullH M_set H L) (settleFullL M_set H L curSlot) M_mid red curSlot
    Lp.active ≠ 0 ∧ Lp.marketId = mid ∧ Lp.side = side ∧ Lp.rawBasis = L.rawBasis - red ∧
    0 < Lp.rawBasis.toNat := by
  dsimp only
  unfold postCloseLeg
  have hNe : red ≠ L.rawBasis := UInt64.ne_of_lt hLt
  have hRb : (settleFullL M_set H L curSlot).rawBasis = L.rawBasis := rfl
  have hN1 : ¬ ((settleFullL M_set H L curSlot).active ≠ 0 ∧
      red = (settleFullL M_set H L curSlot).rawBasis ∧
      (settleFullL M_set H L curSlot).posPnl = 0) := fun h => hNe h.2.1
  rw [ite_eq_right hN1]
  unfold reducedLegAdl debitedLeg
  rw [ite_eq_right (fun h => hNe (hRb ▸ h).symm)]
  refine ⟨hAct, hMid, hSide, rfl, ?_⟩
  change 0 < (L.rawBasis - red).toNat
  rw [u64_sub_toNat_noWrap (UInt64.le_of_lt hLt)]
  have := UInt64.lt_iff_toNat_lt.mp hLt
  omega

theorem flip_lp_mid_zero_cap {m pLp : Ptr} {mid slotLp curSlot : UInt64} {oppSide : UInt8}
    {s sMid : SvmState} {M_set M_mid : Market} {HLp : PortfolioHeader} {LLp : Leg}
    (hiLp : slotLp.toNat < 8) (hOppNe : SIDE_FLAT ≠ oppSide)
    (hAct : LLp.active ≠ 0) (hMid : LLp.marketId = mid)
    (hEq : Leg.read sMid (legPtrAt pLp slotLp) =
      postCloseLeg (settleFullH M_set HLp LLp) (settleFullL M_set HLp LLp curSlot) M_mid LLp.rawBasis curSlot)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j))
    (hPrev : ∀ j : UInt64, j.toNat < slotLp.toNat →
      (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ mid)
    (hNoOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ mid) :
    legCloseCapU64 m pLp mid oppSide sMid = .ok 0 sMid := by
  refine flip_lp_closed_zero_cap hiLp hOppNe (fun j hj hne => by
    rw [hOth j hj hne]
    exact hNoOther j hj hne) ?_
  rw [hEq]
  unfold postCloseLeg
  split
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩
    · refine findLegLoop_preserve_hit hiLp hOth hPrev ?_ ?_
      · rw [hEq]
        unfold postCloseLeg
        rw [ite_eq_right ‹_›]
        unfold reducedLegAdl debitedLeg
        have hRb : (settleFullL M_set HLp LLp curSlot).rawBasis = LLp.rawBasis := rfl
        rw [ite_eq_left hRb]
        exact hAct
      · rw [hEq]
        unfold postCloseLeg
        rw [ite_eq_right ‹_›]
        unfold reducedLegAdl debitedLeg
        have hRb : (settleFullL M_set HLp LLp curSlot).rawBasis = LLp.rawBasis := rfl
        rw [ite_eq_left hRb]
        exact hMid
    · unfold reducedLegAdl debitedLeg
      have hRb : (settleFullL M_set HLp LLp curSlot).rawBasis = LLp.rawBasis := rfl
      rw [ite_eq_left hRb]

theorem sideCapVal_le_oi (oi raw rLeg : UInt64) : sideCapVal oi raw rLeg ≤ oi := by
  unfold sideCapVal
  split
  · split
    · exact UInt64.le_of_lt ‹_›
    · exact UInt64.le_refl _
  · dsimp only
    split
    · exact UInt64.le_of_lt ‹_›
    · exact UInt64.le_refl _

theorem flip_mid_oi_facts {oi raw rLeg cBoth qty : UInt64} (hoi : 0 < oi.toNat) (hadl : oi ≤ raw)
    (hmkt : rLeg ≤ raw) (hcbPos : 0 < cBoth.toNat) (hcbLt : cBoth < qty)
    (hqtyLe : qty ≤ sideCapVal oi raw rLeg) :
    let red := sideRedVal oi raw rLeg cBoth
    0 < (oi - cBoth).toNat ∧ oi - cBoth ≤ raw - red ∧ rLeg - red ≤ raw - red := by
  have hCapLeOi := sideCapVal_le_oi oi raw rLeg
  have hCbLtOi : cBoth < oi := UInt64.lt_of_lt_of_le hcbLt (UInt64.le_trans hqtyLe hCapLeOi)
  have hProps := sideRedVal_props hoi hadl hmkt hcbPos (UInt64.le_of_lt (UInt64.lt_of_lt_of_le hcbLt hqtyLe))
  refine ⟨?_, hProps.2.2.2, ?_⟩
  · rw [u64_sub_toNat_noWrap (UInt64.le_of_lt hCbLtOi)]
    have := UInt64.lt_iff_toNat_lt.mp hCbLtOi
    omega
  · have h1 := UInt64.le_iff_toNat_le.mp hmkt
    have h2 := UInt64.le_iff_toNat_le.mp hProps.2.1
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [u64_sub_toNat_noWrap hProps.2.1, u64_sub_toNat_noWrap (UInt64.le_trans hProps.2.1 hmkt)]
      omega)

theorem flip_rem1_pos {cBoth qty : UInt64} (hLt : cBoth < qty) : qty - cBoth > 0 :=
  UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_sub_toNat_noWrap (UInt64.le_of_lt hLt)]
    have := UInt64.lt_iff_toNat_lt.mp hLt
    change 0 < qty.toNat - cBoth.toNat
    omega)

end Percolator.Verify.TypedOp23LpGrowFlipMid

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipMid."
