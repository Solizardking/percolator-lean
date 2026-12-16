import Percolator.Verify.AbstractExactCoreSpecLiquidateAdl
import Percolator.Verify.AbstractResolveDebtLiqClose
import Percolator.Verify.AbstractResolveDebtRawDelta
import Percolator.Verify.AbstractResolveDebtDmp
import Percolator.Verify.AbstractMarketSumsLaw
import LeanSVM.Verify.Hygiene
/-!
# Debt facts of the liquidation ADL block, from the keystone (Op 12, mode 0) (Issue #171)

`adlActive_debt` has the same statement as the legacy `AbstractResolveDebtLiqAdl.adlActive_debt`, but it
does not step `adlActive`: it reads the exact outcome `AdlOutcome` of
`AbstractExactCoreSpecLiquidateAdl.adlActive_exact` (wind-down switch then `closeSingleLegSide`, or
the exact post-ADL market record `adlM`). The wind-down branch calls
`AbstractResolveDebtLiqClose.closeSingleLegSide_debt`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqAdl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId
open AbstractKernelInvPfl AbstractMarketSumsT2 AbstractOiLeRawBase
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta AbstractExactCoreSpecLiquidateAdl

/-- The proportional-ADL block keeps `OiLeRawMkt`, the frozen pool fields, the active-balance and
    resolved facts, lowers the closed side's raw basis by exactly `raw`, and leaves every leg alone. -/
theorem adlActive_debt {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : StackRoom s 48)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (h : adlActive m side raw s = .ok () t)
    (preOi : OiLeRawMkt (Market.read s m))
    (preAct : (Market.read s m).status = STATUS_ACTIVE → (Market.read s m).oiLong = (Market.read s m).oiShort)
    (preRes : ResolvedOk (Market.read s m)) :
    OiLeRawMkt (Market.read t m) ∧
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).insFronted = (Market.read s m).insFronted ∧
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s m).resolvedDen ∧
    ((Market.read t m).status = STATUS_ACTIVE → (Market.read t m).oiLong = (Market.read t m).oiShort) ∧
    ResolvedOk (Market.read t m) ∧
    (Market.read t m).rawBasisLong.toNat =
      (if side = SIDE_LONG then (Market.read s m).rawBasisLong.toNat - raw.toNat
       else (Market.read s m).rawBasisLong.toNat) ∧
    (Market.read t m).rawBasisShort.toNat =
      (if side = SIDE_SHORT then (Market.read s m).rawBasisShort.toNat - raw.toNat
       else (Market.read s m).rawBasisShort.toNat) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨effProp, -, hsL, hsS, out⟩ := adlActive_exact pf hi side raw room h
  rcases out with ⟨sW, c, stW, close⟩ | ⟨aL, aS, c, gL, gS, -, -, -⟩
  · have hCl := AbstractResolveDebtLiqClose.closeSingleLegSide_debt pf (side == SIDE_LONG) raw true
      (stW.room_after (need := 16) (room.mono (by omega))) close (c.rm.symm ▸ preOi)
    have hStWd : (Market.read t m).status = STATUS_WINDDOWN := by
      rw [hCl.2.2.2.2.2.2.1, c.rm]
    refine ⟨hCl.1, by rw [hCl.2.1, c.rm], by rw [hCl.2.2.1, c.rm], by rw [hCl.2.2.2.1, c.rm],
      by rw [hCl.2.2.2.2.1, c.rm], by rw [hCl.2.2.2.2.2.1, c.rm], by rw [hCl.2.2.2.2.2.2.2.1, c.rm],
      by rw [hCl.2.2.2.2.2.2.2.2.1, c.rm],
      fun hAct => absurd (hStWd.symm.trans hAct) (by decide),
      fun hRes => absurd (hStWd.symm.trans hRes) (by decide), ?_, ?_, ?_⟩
    · rw [hCl.2.2.2.2.2.2.2.2.2.1, c.rm]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide,
          show SIDE_SHORT ≠ SIDE_LONG by decide, Bool.false_eq_true, ↓reduceIte]
    · rw [hCl.2.2.2.2.2.2.2.2.2.2.1, c.rm]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, show SIDE_LONG ≠ SIDE_SHORT by decide, ↓reduceIte]
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte]
    · intro j hj
      rw [hCl.2.2.2.2.2.2.2.2.2.2.2.2 j hj]
      by_cases hji : j = i
      · subst j
        exact c.rl
      · exact Ctx.other_leg pf hi hj (Ne.symm hji) c
  · have hM : Market.read t m =
        { Market.read s m with
          oiLong := (Market.read s m).oiLong - effOf (Market.read s m) effProp,
          oiShort := (Market.read s m).oiShort - effOf (Market.read s m) effProp,
          rawBasisLong := (Market.read s m).rawBasisLong - (if side == SIDE_LONG then raw else 0),
          rawBasisShort := (Market.read s m).rawBasisShort - (if side == SIDE_SHORT then raw else 0),
          adlLong := aL, adlShort := aS } := c.rm
    have hRL : (Market.read t m).rawBasisLong.toNat =
        if side = SIDE_LONG then (Market.read s m).rawBasisLong.toNat - raw.toNat
        else (Market.read s m).rawBasisLong.toNat := by
      rw [hM]
      dsimp only
      rw [u64_sub_toNat hsL]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide,
          show SIDE_SHORT ≠ SIDE_LONG by decide, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero]
    have hRS : (Market.read t m).rawBasisShort.toNat =
        if side = SIDE_SHORT then (Market.read s m).rawBasisShort.toNat - raw.toNat
        else (Market.read s m).rawBasisShort.toNat := by
      rw [hM]
      dsimp only
      rw [u64_sub_toNat hsS]
      rcases hSide with rfl | rfl
      · simp only [show (SIDE_LONG == SIDE_SHORT) = false by decide,
          show SIDE_LONG ≠ SIDE_SHORT by decide, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero]
      · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨by rw [hM]
               exact ⟨UInt64.le_iff_toNat_le.mp gL, UInt64.le_iff_toNat_le.mp gS⟩,
      by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM],
      fun hAct => by
        rw [hM] at hAct ⊢
        dsimp only at hAct ⊢
        have hOiEq : (Market.read s m).oiLong = (Market.read s m).oiShort := preAct hAct
        rw [hOiEq],
      fun hRes => by
        have hResS : (Market.read s m).status = STATUS_RESOLVED := by
          rw [hM] at hRes
          exact hRes
        obtain ⟨h1, h2, h3, h4⟩ := preRes hResS
        have hL0 : (Market.read t m).rawBasisLong = 0 := UInt64.toNat_inj.mp (by
          rw [hRL, h3, UInt64.toNat_zero]
          split
          all_goals omega)
        have hS0 : (Market.read t m).rawBasisShort = 0 := UInt64.toNat_inj.mp (by
          rw [hRS, h4, UInt64.toNat_zero]
          split
          all_goals omega)
        exact ⟨hM.symm ▸ h1, hM.symm ▸ h2, hL0, hS0⟩,
      hRL, hRS, fun j hj => by
        by_cases hji : j = i
        · subst j
          exact c.rl
        · exact Ctx.other_leg pf hi hj (Ne.symm hji) c⟩

end Percolator.Verify.AbstractResolveDebtLiqAdl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqAdl."
