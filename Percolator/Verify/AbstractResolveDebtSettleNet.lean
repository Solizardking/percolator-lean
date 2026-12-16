import Percolator.Verify.AbstractResolveDebtBase
import LeanSVM.Verify.Hygiene
/-!
# `FrontedDebtInv` through `settleAndRefreshLeg`, as pure algebra over the exact model (Issues #158, #171)

No compiled kernel is run here: the only kernel-level input is the net-pool equation
`poolNet (settleQ q cs).mkt - poolNet q.mkt = settleNet q` exported by the exact spec.
-/
namespace Percolator.Verify.AbstractResolveDebtSettleNet
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecSettleFrame

/-- The firewall shortfall is the loss left after `posPnl`, free capital, and the leg's `lockedMm`. -/
theorem fwShortfall_toNat (q : Quad) (pp loss : UInt64) :
    (fwShortfall q pp loss).toNat = loss.toNat - pp.toNat - q.hdr.capital.toNat - q.leg.lockedMm.toNat := by
  have pb := minU_toNat loss pp
  have fd := minU_toNat (loss - minU loss pp) q.hdr.capital
  have ld := minU_toNat (loss - minU loss pp - minU (loss - minU loss pp) q.hdr.capital) q.leg.lockedMm
  simp only [fwShortfall, fwLock, fwFree, fwBurn]
  u64_arith

/-- On a losing open leg the compiled loss is the closed-form `legLossNat`. -/
theorem lossOf_toNat (q : Quad) (hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true)
    (hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side) :
    (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat = legLossNat q.mkt q.leg := by
  have hk := kSideOf_toNat q.mkt q.leg.side
  have lt := hk ▸ UInt64.lt_iff_toNat_lt.mp hl
  have active : q.leg.side ≠ SIDE_FLAT ∧ q.leg.rawBasis ≠ 0 := by
    simpa [UInt64.pos_iff_ne_zero] using hc
  simp only [legLossNat, active, Nat.not_le.mpr lt, or_self, ↓reduceIte]
  rw [lossOf, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u64_sub_toNat (Nat.le_of_lt (hk ▸ lt)), hk]
  rfl

/-- The waterfall splits the charged loss into burn, collected capital, and shortfall. -/
theorem fw_split (q : Quad) (pp loss : UInt64) :
    loss.toNat = (fwBurn pp loss).toNat + (fwFree q pp loss + fwLock q pp loss).toNat +
      (fwShortfall q pp loss).toNat := by
  have pb := minU_toNat loss pp
  have fd := minU_toNat (loss - minU loss pp) q.hdr.capital
  have ld := minU_toNat (loss - minU loss pp - minU (loss - minU loss pp) q.hdr.capital) q.leg.lockedMm
  simp only [fwShortfall, fwLock, fwFree, fwBurn]
  u64_arith

/-- A losing open leg's unrealized exposure is covered by the charged loss plus saturation excess. -/
theorem lossOf_cover (q : Quad) (hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true)
    (hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side)
    (side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT) :
    unrealLong q.mkt [q.leg] + unrealShort q.mkt [q.leg] ≤
      (((lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat : Int) + refreshSatExcess q.mkt q.leg) * D := by
  have hk := kSideOf_toNat q.mkt q.leg.side
  have lt := hk ▸ UInt64.lt_iff_toNat_lt.mp hl
  have active : q.leg.side ≠ SIDE_FLAT ∧ q.leg.rawBasis ≠ 0 := by
    simpa [UInt64.pos_iff_ne_zero] using hc
  rw [singleton_unreal side, lossOf_toNat q hc hl, ← Int.ofNat_sub (Nat.le_of_lt lt)]
  simp only [legLossNat, refreshSatExcess, satExcess, active, Nat.not_le.mpr lt, or_self, ↓reduceIte]
  rw [← Int.natCast_add, Nat.add_sub_of_le (Nat.min_le_right _ _)]
  exact_mod_cast TypedAdlSafety.le_ceilDivN_mul (by decide)

/-- A winning open leg's credited gain never exceeds its exact unrealized gain. -/
theorem gain_cover (q : Quad) (hg : Specs.kSideOf q.mkt q.leg.side > q.leg.entryK)
    (side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT) :
    unrealLong q.mkt [q.leg] + unrealShort q.mkt [q.leg] ≤
      -((gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat : Int) * D := by
  have hk := kSideOf_toNat q.mkt q.leg.side
  have order := hk ▸ Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hg)
  have le := Nat.le_trans (satAddGain_toNat (gainOf q.leg (Specs.kSideOf q.mkt q.leg.side))
    q.leg.posPnl q.mkt.totalPosPnl).2 (by
      rw [gainOf, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact Nat.min_le_right _ _)
  have cover := Int.ofNat_le.mpr (Nat.le_trans (Nat.mul_le_mul_right D le) (Nat.div_mul_le_self _ _))
  rw [u64_sub_toNat (hk ▸ order), hk] at cover
  rw [singleton_unreal side]
  simp only [gainAt, Int.natCast_mul, Int.ofNat_sub order, Int.mul_sub, Int.neg_mul] at cover ⊢
  omega

/-- `FrontedDebtInv` across settlement: the historical debt grows by exactly the uncovered
    shortfall plus the saturation excess. Pure algebra over `settleQ`. -/
theorem settleQ_frontedDebt (q : Quad) (cs : UInt64) {xs ys : List Leg} {U : Nat}
    (validSide : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT ∨ q.leg.side = SIDE_FLAT)
    (hnet : poolNet (settleQ q cs).mkt - poolNet q.mkt = settleNet q)
    (inv : FrontedDebtInv q.mkt (xs ++ [q.leg] ++ ys) U) :
    FrontedDebtInv (settleQ q cs).mkt (xs ++ [(settleQ q cs).leg] ++ ys)
      (U + uncovered (settleRet q).toNat q.mkt.buffer.toNat + refreshSatExcess q.mkt q.leg) :=
  settleQ_preserves_debt q cs validSide hnet inv

end Percolator.Verify.AbstractResolveDebtSettleNet

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSettleNet."
