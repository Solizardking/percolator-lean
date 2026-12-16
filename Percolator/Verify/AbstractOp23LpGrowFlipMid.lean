import Percolator.Verify.AbstractOp23LpGrowFlipHyps

/-!
Shared post-Step-1 mid-state lemmas for Case C (`tradeNettedCore` `mode = 4` Atomic LP Flip):
- `flip_taker_mid`: proves Taker's partially closed leg remains active on its original side
  with `rawBasis = L.rawBasis - red > 0`, plus post-Step-1 `0 < oiSide ≤ rawSide` and `rawBasis ≤ rawSide`
- `flip_lp_zero_cap`: proves LP's fully-closed leg has `legCloseCapU64 = 0` on its old side
- `flip_mid_oi_facts`: proves post-Step-1 `0 < oiSide ≤ rawSide` and `LTakerMid.rawBasis ≤ rawSide`
- `postTradeMkt_mid_fields`: per-side `oi` / `rawBasis` and `marketId` of the post-Step-1 market.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowFlipMid

open LeanSVM LeanSVM.Verify Percolator.Core.Kernels Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractOp23LpGrowFlipAux Percolator.Verify.AbstractOp23LpGrowNetAux
open Percolator.Verify.AbstractLiqMode1HelpersB (findLegLoop_miss)

theorem flip_rem1_pos {cBoth qty : UInt64} (hLt : cBoth < qty) : qty - cBoth > 0 :=
  UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_sub_toNat_noWrap (UInt64.le_of_lt hLt)]
    have := UInt64.lt_iff_toNat_lt.mp hLt
    change 0 < qty.toNat - cBoth.toNat
    omega)

/-- After Step 1 closes LP's opposite leg at `cBoth = sideCapVal`, `legCloseCapU64` on LP's old side
    returns `0` (either freed slot → miss, or flat slot → `SIDE_FLAT ≠ oppSide`). -/
theorem flip_lp_zero_cap {m pLp : Ptr} {mid slotLp red curSlot : UInt64} {oppSide : UInt8}
    {s sMid : SvmState} {M_mid : Market} {H1 : PortfolioHeader} {L1 : Leg}
    (hiLp : slotLp.toNat < 8) (hOppNe : SIDE_FLAT ≠ oppSide)
    (hEq : Leg.read sMid (legPtrAt pLp slotLp) = postCloseLeg H1 L1 M_mid red curSlot)
    (hRed : red = L1.rawBasis) (hAct : L1.active ≠ 0) (hMid : L1.marketId = mid)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j))
    (hPrev : ∀ j : UInt64, j.toNat < slotLp.toNat →
      (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ mid)
    (hNoOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      (Leg.read s (legPtrAt pLp j)).active = 0 ∨ (Leg.read s (legPtrAt pLp j)).marketId ≠ mid) :
    legCloseCapU64 m pLp mid oppSide sMid = .ok 0 sMid := by
  subst hRed
  unfold postCloseLeg at hEq
  split at hEq
  · exact legCloseCapU64_zero_of_miss (findLegLoop_miss pLp mid 0 sMid fun j _ hj => by
      by_cases hE : j = slotLp
      · exact Or.inl (hE ▸ hEq ▸ rfl)
      · exact hOth j hj hE ▸ hNoOther j hj hE)
  · unfold reducedLegAdl debitedLeg at hEq
    rw [ite_eq_left rfl] at hEq
    exact legCloseCapU64_zero_of_ne_side (findLegLoop_preserve_hit hiLp hOth hPrev (hEq ▸ hAct) (hEq ▸ hMid))
      hiLp (hEq ▸ hOppNe)

/-- Post-Step-1 market: per-side `oi` / `rawBasis` reductions and preserved `marketId`. -/
theorem postTradeMkt_mid_fields {Mm M : Market} {HL HS : PortfolioHeader} {LL LS : Leg} {qty : UInt64}
    (hM : Mm = postTradeMkt M HL HS LL LS qty) :
    Mm.oiLong = M.oiLong - qty ∧
    Mm.rawBasisLong = M.rawBasisLong - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty ∧
    Mm.oiShort = M.oiShort - qty ∧
    Mm.rawBasisShort = M.rawBasisShort - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty ∧
    Mm.marketId = M.marketId := by
  subst hM
  have hS := (settleFullM_inv (settleFullM M HL LL) HS LS).trans (settleFullM_inv M HL LL)
  unfold postTradeMkt reducedMktAdl debitedMkt baseRedMktAdl
  rw [← hS.oiL, ← hS.oiS, ← hS.rawL, ← hS.rawS, ← hS.mid]
  split
  all_goals split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sideCapVal_le_oi (oi raw rLeg : UInt64) : sideCapVal oi raw rLeg ≤ oi := by
  dsimp only [sideCapVal]
  split
  all_goals split
  all_goals first | exact UInt64.le_of_lt ‹_› | exact UInt64.le_refl _

theorem flip_taker_mid_leg {H : PortfolioHeader} {L : Leg} {M_set M_mid : Market}
    {red curSlot mid : UInt64} {side : UInt8}
    (hAct : L.active ≠ 0) (hMid : L.marketId = mid) (hSide : L.side = side) (hLt : red < L.rawBasis) :
    let Lp := postCloseLeg (settleFullH M_set H L) (settleFullL M_set H L curSlot) M_mid red curSlot
    Lp.active ≠ 0 ∧ Lp.marketId = mid ∧ Lp.side = side ∧ Lp.rawBasis = L.rawBasis - red ∧
    0 < Lp.rawBasis.toNat := by
  dsimp only
  unfold postCloseLeg
  have hRb : (settleFullL M_set H L curSlot).rawBasis = L.rawBasis := rfl
  split
  · exact absurd (‹_ ∧ _ ∧ _›).2.1 (UInt64.ne_of_lt hLt)
  · unfold reducedLegAdl debitedLeg
    rw [ite_eq_right (fun h => UInt64.ne_of_lt hLt (hRb ▸ h).symm)]
    exact ⟨hAct, hMid, hSide, rfl, UInt64.lt_iff_toNat_lt.mp (flip_rem1_pos hLt)⟩

theorem flip_mid_oi_facts {oi raw rLeg cBoth qty : UInt64} (hoi : 0 < oi.toNat) (hadl : oi ≤ raw)
    (hmkt : rLeg ≤ raw) (hcbPos : 0 < cBoth.toNat) (hcbLt : cBoth < qty)
    (hqtyLe : qty ≤ sideCapVal oi raw rLeg) :
    let red := sideRedVal oi raw rLeg cBoth
    0 < (oi - cBoth).toNat ∧ oi - cBoth ≤ raw - red ∧ rLeg - red ≤ raw - red := by
  have hCapLt := UInt64.lt_of_lt_of_le hcbLt hqtyLe
  have hProps := sideRedVal_props hoi hadl hmkt hcbPos (UInt64.le_of_lt hCapLt)
  refine ⟨UInt64.lt_iff_toNat_lt.mp (flip_rem1_pos (UInt64.lt_of_lt_of_le hCapLt (sideCapVal_le_oi oi raw _))),
    hProps.2.2.2, UInt64.le_iff_toNat_le.mpr ?_⟩
  have h1 := UInt64.le_iff_toNat_le.mp hmkt
  have h2 := UInt64.le_iff_toNat_le.mp hProps.2.1
  rw [u64_sub_toNat_noWrap hProps.2.1, u64_sub_toNat_noWrap (UInt64.le_trans hProps.2.1 hmkt)]
  omega

theorem flip_taker_mid {H : PortfolioHeader} {L Lm : Leg} {M_set M_mid : Market}
    {oi raw cBoth qty curSlot mid : UInt64} {side : UInt8}
    (hEq : Lm = postCloseLeg (settleFullH M_set H L) (settleFullL M_set H L curSlot) M_mid
      (sideRedVal oi raw L.rawBasis cBoth) curSlot)
    (hAct : L.active ≠ 0) (hMid : L.marketId = mid) (hSide : L.side = side)
    (hoi : 0 < oi.toNat) (hadl : oi ≤ raw) (hmkt : L.rawBasis ≤ raw) (hcbPos : 0 < cBoth.toNat)
    (hcbLt : cBoth < qty) (hqtyLe : qty ≤ sideCapVal oi raw L.rawBasis) :
    Lm.active ≠ 0 ∧ Lm.marketId = mid ∧ Lm.side = side ∧
    Lm.rawBasis = L.rawBasis - sideRedVal oi raw L.rawBasis cBoth ∧ 0 < Lm.rawBasis.toNat ∧
    0 < (oi - cBoth).toNat ∧ oi - cBoth ≤ raw - sideRedVal oi raw L.rawBasis cBoth ∧
    Lm.rawBasis ≤ raw - sideRedVal oi raw L.rawBasis cBoth := by
  subst hEq
  obtain ⟨hA, hM, hS, hR, hP⟩ := flip_taker_mid_leg (H := H) (M_set := M_set) (M_mid := M_mid) (curSlot := curSlot)
    hAct hMid hSide (red_lt_raw_of_lt_cap hoi hadl hcbPos (UInt64.lt_of_lt_of_le hcbLt hqtyLe))
  obtain ⟨hO, hOR, hLR⟩ := flip_mid_oi_facts hoi hadl hmkt hcbPos hcbLt hqtyLe
  exact ⟨hA, hM, hS, hR, hP, hO, hOR, hR ▸ hLR⟩

end Percolator.Verify.AbstractOp23LpGrowFlipMid

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowFlipMid."
