import Percolator.Verify.AbstractExactCoreSpecSettleAlgebra
import LeanSVM.Verify.Hygiene
/-!
# Positive-PnL balance of the `settleAndRefreshLeg` model (Issue #171, keystone)

Pure algebra: the market's `totalPosPnl` and the leg's `posPnl` move together through every phase of the
model (saturating gain, firewall burn, winner realization), so `totalPosPnl - posPnl` is conserved at
the Nat level given the no-wrap facts the kernel checks.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettlePnl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel

/-- The saturated gain also fits on top of the leg's `posPnl`. -/
theorem satAddGain_pos (a pp tp : UInt64) : (satAddGain a pp tp).toNat + pp.toNat ≤ 2 ^ 64 - 1 := by
  unfold satAddGain
  dsimp only
  split
  all_goals
    split
    all_goals u64_arith

/-- The firewall and the flip only burn `minU loss pp` out of `totalPosPnl`. -/
theorem lossR_pnl (r : Rec) (pp loss k : UInt64) :
    (lossR r pp loss k).mkt.totalPosPnl = r.mkt.totalPosPnl - minU loss pp := by
  show (flipM (fwR r pp loss).mkt (fwSf r.hdr r.leg pp loss)).totalPosPnl = _
  unfold flipM
  split
  all_goals rfl

/-- Positive-PnL balance of the gain branch. -/
theorem gain_pnl (M : Market) (pp g : UInt64) (h1 : g.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1)
    (h2 : g.toNat + pp.toNat ≤ 2 ^ 64 - 1) :
    (M.totalPosPnl + g).toNat + pp.toNat = M.totalPosPnl.toNat + (pp + g).toNat := by
  rw [toNat_add_eq (by omega), toNat_add_eq (by omega)]
  omega

/-- Positive-PnL balance of the loss branch. -/
theorem loss_pnl (M : Market) (pp loss : UInt64) (h : (minU loss pp).toNat ≤ M.totalPosPnl.toNat) :
    (M.totalPosPnl - minU loss pp).toNat + pp.toNat = M.totalPosPnl.toNat + (pp - minU loss pp).toNat := by
  have := minU_toNat loss pp
  u64_arith

/-- Positive-PnL balance of the tail: a realization removes `pp` from both sides, else `pp` stays. -/
theorem tail_pnl (cur : UInt64) (x : Rec) (pp' : UInt64) (tp pp : Nat)
    (hw : winGo x.mkt pp' = true → pp'.toNat ≤ x.mkt.totalPosPnl.toNat)
    (hx : x.mkt.totalPosPnl.toNat + pp = tp + pp'.toNat) :
    (tailR cur x pp').mkt.totalPosPnl.toNat + pp = tp + (tailR cur x pp').leg.posPnl.toNat := by
  simp only [tailR, syncL, winM, winRet, frontM]
  split
  · rename_i g
    have := hw g
    simp only [UInt64.toNat_zero]
    rw [toNat_sub_eq this]
    omega
  · exact hx

end Percolator.Verify.AbstractExactCoreSpecSettlePnl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettlePnl."
