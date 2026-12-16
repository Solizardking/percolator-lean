import Percolator.Verify.AbstractOp23LpGrowNetLong

/-!
**Deliverable 1b-Short (`tradeNettedCore` `mode = 4`, Taker closes Short, LP flat or Short)**:
Post-ADL (`0 < oiShort ≤ rawBasisShort`), multi-leg, arbitrary unsettled PnL (`entryK ≠ kShort`,
`posPnl ≥ 0`), covering Case A (LP unallocated/flat) and Case B (LP already Short).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowNetShort

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23LpGrowModel
open Percolator.Verify.AbstractOp23LpGrowHyps

/-- **Deliverable 1b-Short (`tradeNettedCore` `mode = 4`, Taker closes Short, LP flat or Short)**:
    `fBuyer = pTaker`, `fSeller = pLp`, dispatches cleanly to `tradeCore(mode = 3)`! -/
theorem tradeNettedCore_lpGrow_closeShort_exists {kind : LpStartKind} {d m pTaker pLp args : Ptr}
    (qf : QuadFrame d m pTaker pLp) {s : SvmState}
    (H : LpGrowCoreHyps 1040 kind 3 d m pTaker pLp args s) :
    ∃ sPost, tradeNettedCore d m pTaker pLp args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pTaker pLp) ∧
      Below s sPost (QuadWall d m pTaker pLp) ∧
      StackStep s sPost 1040 ∧ SpMeta s sPost ∧
      LpGrowTradeOutcome kind d m pTaker pLp (readPubkey s H.mktKey) 3 H.qty H.execPrice s.slot
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
        Leg.read sPost (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) := by
  exact AbstractOp23LpGrowNetLong.tradeNettedCore_lpGrow_ho_exists qf H

end Percolator.Verify.AbstractOp23LpGrowNetShort

#print axioms Percolator.Verify.AbstractOp23LpGrowNetShort.tradeNettedCore_lpGrow_closeShort_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowNetShort."
