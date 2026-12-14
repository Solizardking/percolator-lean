import Percolator.Verify.TypedOp23LpGrowWitnessA
import Percolator.Verify.TypedOp23LpGrowWitnessB
import Percolator.Verify.TypedOp23LpGrowWitnessC

/-!
**Issue #157 Concrete Kernel-Verified Non-Vacuity Witnesses (Cases A, B, and C)**:
Top-level umbrella exporting all three kernel-verified witnesses over REAL serialized compiled
`Core.dispatch` & `Core.entrypoint` Op 23 + REAL compiled `OracleAmmMatcher.entrypoint` CPI on
post-ADL (`oi < rawBasis`, `adl < ADL_ONE`), multi-leg taker portfolios (sibling leg on Market 2
preserved untouched), with unsettled PnL (`entryK ≠ kSide`, `posPnl > 0`):
1. `witness_caseA_lpOpen_fromFlat_oracleAmm` (Case A — LP Open from Unallocated/Flat, Taker Closes Long)
2. `witness_caseB_lpGrow_sameSide_oracleAmm` (Case B — LP Grow Same Side, Taker Closes Short)
3. `witness_caseC_lpFlip_twoTx_oracleAmm` (Case C — Linked 2-Tx LP Flip Short → Long, REAL AMM on both txs)
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitness

open LeanSVM LeanSVM.Input Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps
open Percolator.Verify.TypedOp23LpGrowWitnessA Percolator.Verify.TypedOp23LpGrowWitnessB
open Percolator.Verify.TypedOp23LpGrowWitnessC

/-- Combined non-vacuity summary witnessing all three Issue #157 LP regimes (A: Open from Flat,
    B: Grow Same Side, C: Linked 2-Tx LP Flip) on real serialized `Core.entrypoint` + real
    compiled `OracleAmmMatcher.entrypoint` CPI. -/
theorem issue157_all_three_lp_regimes_witnessed :
    (∃ sA,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseA) = (0, gAmmState1Of gStateCaseA) ∧
      Core.dispatch ACC_MEM_LO gStateCaseA = .ok () sA ∧
      Core.entrypoint ACC_MEM_LO gStateCaseA = (0, sA) ∧
      (Leg.read sA (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sA (legPtrAt gTakerDataV 1) = Leg.read gStateCaseA (legPtrAt gTakerDataV 1) ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sA (legPtrAt gLpDataV 0)).rawBasis = 500000) ∧
    (∃ sB,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseB) = (0, gAmmState1Of gStateCaseB) ∧
      Core.dispatch ACC_MEM_LO gStateCaseB = .ok () sB ∧
      Core.entrypoint ACC_MEM_LO gStateCaseB = (0, sB) ∧
      (Leg.read sB (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sB (legPtrAt gTakerDataV 1) = Leg.read gStateCaseB (legPtrAt gTakerDataV 1) ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).side = SIDE_SHORT ∧
      (Leg.read sB (legPtrAt gLpDataV 0)).rawBasis = 700000) ∧
    (∃ sMid sC,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC1) = (0, gAmmState1Of gStateCaseC1) ∧
      Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC1 = (0, sMid) ∧
      (Leg.read sMid (legPtrAt gLpDataV 0)).active = 0 ∧
      SameAccounts sMid gStateCaseC2Canon gDDataV gMkt1DataV gTakerDataV gLpDataV gMcDataV ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC2Canon) = (0, gAmmState1Of gStateCaseC2Canon) ∧
      Core.dispatch ACC_MEM_LO gStateCaseC2Canon = .ok () sC ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC2Canon = (0, sC) ∧
      (Leg.read sC (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sC (legPtrAt gTakerDataV 1) = Leg.read gStateCaseC1 (legPtrAt gTakerDataV 1) ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sC (legPtrAt gLpDataV 0)).rawBasis = 250000) := by
  obtain ⟨sA, hAmmA, _, hDA, hEA, _, _, _, _, hTA, hSibA, _, _, hLA1, hLA2, hLA3⟩ :=
    witness_caseA_lpOpen_fromFlat_oracleAmm
  obtain ⟨sB, hAmmB, _, hDB, hEB, _, _, _, _, hTB, hSibB, _, _, hLB1, hLB2, hLB3⟩ :=
    witness_caseB_lpGrow_sameSide_oracleAmm
  obtain ⟨sMid, sC, hAmmC1, hDC1, hEC1, _, _, _, _, hMidAct, hSame, hAmmC2, hDC2, hEC2, _, _, _,
    hTC, hSibC, _, _, hLC1, hLC2, hLC3⟩ := witness_caseC_lpFlip_twoTx_oracleAmm
  exact ⟨⟨sA, hAmmA, hDA, hEA, hTA, hSibA, hLA1, hLA2, hLA3⟩,
    ⟨sB, hAmmB, hDB, hEB, hTB, hSibB, hLB1, hLB2, hLB3⟩,
    ⟨sMid, sC, hAmmC1, hDC1, hEC1, hMidAct, hSame, hAmmC2, hDC2, hEC2, hTC, hSibC, hLC1, hLC2, hLC3⟩⟩

end Percolator.Verify.TypedOp23LpGrowWitness

#print axioms Percolator.Verify.TypedOp23LpGrowWitness.issue157_all_three_lp_regimes_witnessed
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitness."
