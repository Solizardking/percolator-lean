import Percolator.Verify.TypedOp23LpGrowWitnessA
import Percolator.Verify.TypedOp23LpGrowWitnessB
import Percolator.Verify.TypedOp23LpGrowWitnessC

/-!
**Issue #157 Concrete Kernel-Verified Non-Vacuity Witnesses (Cases A, B, and C)**:
Top-level umbrella exporting all three kernel-verified witnesses over REAL serialized compiled
`Core.dispatch` & `Core.entrypoint` Op 23 (`mode = 4`) + REAL compiled `OracleAmmMatcher.entrypoint`
CPI on post-ADL (`oi < rawBasis`, `adl < ADL_ONE`), multi-leg taker portfolios (sibling leg on
Market 2 preserved untouched), with unsettled PnL (`entryK ≠ kSide`, `posPnl > 0`):
1. `witness_caseA_lpOpen_fromFlat_oracleAmm` (Case A — LP Open from Unallocated/Flat, Taker Closes Long)
2. `witness_caseB_lpGrow_sameSide_oracleAmm` (Case B — LP Grow Same Side, Taker Closes Short)
3. `witness_caseC_lpFlip_atomic_mode4` (Case C — Atomic Single-Tx LP Flip Short → Long, Taker Closes Long)
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitness

open LeanSVM LeanSVM.Input Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon Percolator.Verify.TypedOp23LpGrowWitnessStep
open Percolator.Verify.TypedOp23LpGrowWitnessA Percolator.Verify.TypedOp23LpGrowWitnessB
open Percolator.Verify.TypedOp23LpGrowWitnessC

/-- Combined non-vacuity summary witnessing all three Issue #157 LP regimes (A: Open from Flat,
    B: Grow Same Side, C: Atomic LP Flip) on real serialized `Core.entrypoint` Op 23 `mode = 4`. -/
theorem issue157_all_three_lp_regimes_witnessed :
    (∃ sA, Core.dispatch ACC_MEM_LO gStateCaseA = .ok () sA ∧
      Core.entrypoint ACC_MEM_LO gStateCaseA = (0, sA) ∧
      (Leg.read sA (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sA (legPtrAt gTakerDataV 1) = Leg.read gStateCaseA (legPtrAt gTakerDataV 1) ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).rawBasis = 500000) ∧
    (∃ sB, Core.dispatch ACC_MEM_LO gStateCaseB = .ok () sB ∧
      Core.entrypoint ACC_MEM_LO gStateCaseB = (0, sB) ∧
      (Leg.read sB (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sB (legPtrAt gTakerDataV 1) = Leg.read gStateCaseB (legPtrAt gTakerDataV 1) ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).side = SIDE_SHORT ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).rawBasis = 700000) ∧
    (∃ sC, Core.dispatch ACC_MEM_LO gStateCaseC = .ok () sC ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC = (0, sC) ∧
      (Leg.read sC (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sC (legPtrAt gTakerDataV 1) = Leg.read gStateCaseC (legPtrAt gTakerDataV 1) ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).rawBasis = 250000) := by
  obtain ⟨sA, _, hDA, hEA, _, _, _, _, hTA, hSibA, _, _, hLA1, hLA2, hLA3⟩ :=
    witness_caseA_lpOpen_fromFlat_oracleAmm
  obtain ⟨sB, _, hDB, hEB, _, _, _, _, hTB, hSibB, _, _, hLB1, hLB2, hLB3⟩ :=
    witness_caseB_lpGrow_sameSide_oracleAmm
  obtain ⟨_, sC, _, hDC, hEC, _, _, _, _, _, hTC, hSibC, _, _, hLC1, hLC2, hLC3⟩ :=
    witness_caseC_lpFlip_atomic_mode4
  exact ⟨⟨sA, hDA, hEA, hTA, hSibA, hLA1, hLA2, hLA3⟩,
    ⟨sB, hDB, hEB, hTB, hSibB, hLB1, hLB2, hLB3⟩,
    ⟨sC, hDC, hEC, hTC, hSibC, hLC1, hLC2, hLC3⟩⟩

end Percolator.Verify.TypedOp23LpGrowWitness

#print axioms Percolator.Verify.TypedOp23LpGrowWitness.issue157_all_three_lp_regimes_witnessed
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitness."
