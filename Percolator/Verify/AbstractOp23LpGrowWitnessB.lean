import Percolator.Verify.AbstractOp23LpGrowWitnessAB

/-!
**Issue #157 Concrete Kernel-Verified Witness B (Case B — LP Grow Same Side,
Taker Closes Short, `mode = 4`, REAL compiled `OracleAmmMatcher.entrypoint` CPI)**:
Post-ADL (`oiShort = 800_000 < rawBasisShort = 1_000_000`, `adlShort = 800_000 < ADL_ONE`),
multi-leg taker (sibling leg at slot 1 on Market 2 preserved untouched), unsettled winning PnL
(`kShort = K_ZERO + 10_000_000 > entryK`, `posPnl = 400`), LP already holding Short
(`rawBasis: 200_000 → 700_000`), real compiled `OracleAmmMatcher.entrypoint` CPI quoting
`(execPrice = 1_003_400, fillQty = 400_000)`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowWitnessB

open LeanSVM LeanSVM.Verify
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23LpGrowHyps
open Percolator.Verify.AbstractOp23LpGrowWitnessFixture
open Percolator.Verify.AbstractOp23LpGrowWitnessCommon
open Percolator.Verify.AbstractOp23LpGrowWitnessStep
open Percolator.Verify.AbstractOp23LpGrowWitnessAmm
open Percolator.Verify.AbstractOp23LpGrowWitnessAB

private def gBM0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   800000, 800000, 1000000, 1000000, 800000, 800000, K_ZERO, K_ZERO + 10000000, 0, 0, 2, 500,
   0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

private def gBHT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 30000, gDexKey, gTakerOwnerKey, 500000, 30000, 60000, ⟨0, 0, 0, 0⟩⟩

private def gBHL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 10000, gDexKey, gLpOwnerKey, 10000000, 10000, 20000, gMatcherCtxKey⟩

private def gBLT : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, gMktKey, 500000, K_ZERO, 400, 25000, 50000, 100, 25000⟩

private def gBLL : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, gMktKey, 200000, K_ZERO, 0, 10000, 20000, 100, 10000⟩

private theorem gB_prefix :
    gPrefixProp gStateCaseB (gMode4Off 1 400000 0) 1003400 400000 gBM0 gBHT gBHL gBLT gBLL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

private theorem gB_amm : gAmmEntryProp gStateCaseB 1003400 400000 := by
  unfold gAmmEntryProp
  decide +kernel

/-- **Issue #157 Concrete Kernel-Verified Witness B (Case B — LP Grow Same Side, Taker Closes Short,
    REAL `OracleAmmMatcher.entrypoint` + `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`)**. -/
theorem witness_caseB_lpGrow_sameSide_oracleAmm :
    ∃ sPost : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseB) = (0, gAmmState1Of gStateCaseB) ∧
      handleTradeWithMatcher ACC_MEM_LO gStateCaseB = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO gStateCaseB = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO gStateCaseB = (0, sPost) ∧
      (gStateCOf gStateCaseB).readU64 (gMcDataV + AmmOff.quotesBase) = 1003400 ∧
      (gStateCOf gStateCaseB).readU64 (gMcDataV + AmmOff.quotesBase + 8) = 400000 ∧
      (PortfolioHeader.read sPost gTakerDataV).capital = 524540 ∧
      (PortfolioHeader.read sPost gTakerDataV).totalLockedMm = 5000 ∧
      (Leg.read sPost (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sPost (legPtrAt gTakerDataV 1) = Leg.read gStateCaseB (legPtrAt gTakerDataV 1) ∧
      (PortfolioHeader.read sPost gLpDataV).capital = 9983559 ∧
      (PortfolioHeader.read sPost gLpDataV).totalLockedMm = 28001 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).side = SIDE_SHORT ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).rawBasis = 700000 := by
  have hLim : offerLimitOk 1003400 0 4 1 := by
    unfold offerLimitOk
    decide
  have B := gExtractPrefix gB_prefix rfl (by decide) (by decide) hLim
  have hMk := B.env.2.2.2.2.2.2.2.1
  let hCoreHyps : LpGrowCoreHyps 1040 .sameSide 3 gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf gStateCaseB (gMode4Off 1 400000 0) 1003400 400000) := by
    refine' {
      D := gD0Val, M := gBM0, HSell := gBHT, HBuy := gBHL, LSell := gBLT, LBuy := gBLL
      slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 400000, execPrice := 1003400
      freshCtx := gFreshCtxV
      room := ⟨B.spK.symm ▸ by decide, B.spK.symm ▸ by decide⟩
      align := B.spK.symm ▸ by decide
      argsRead := ⟨B.args.1, B.args.2.2.1, B.args.2.2.2.1, B.args.2.2.2.2⟩
      cSell := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.1, B.reads.2.2.2.2.1, MemStackOr.refl _ _⟩
      cBuy := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.2.1, B.reads.2.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      findSell := gFindLeg0 B.reads.2.2.2.2.1 rfl rfl
      mktKeySell := hMk.symm ▸ rfl
      mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      mktKeyDisjBuy := Or.inr (by decide)
      lpHit := fun _ => ⟨gFindLeg0 B.reads.2.2.2.2.2.2.2 rfl rfl, hMk.symm ▸ rfl, rfl⟩
      lpSide := ⟨rfl, by decide⟩
      multiGateBuy := fun t hBel hH hL hM hOth =>
        gGateLp B hBel hH hL hM hOth (B.slotK.symm ▸ hMk.symm ▸ by decide)
      multiGateSell := fun _ _ _ t hBel hH hL _ hOth =>
        gGateTk B hBel hH hL hOth (B.slotK.symm ▸ hMk.symm ▸ by decide), .. }
    all_goals
      try rw [B.slotK]
      decide
  obtain ⟨sPost, hAmmE, hHnd, hDisp, hEnt, hQ1, hQ2, ⟨_, _, hHT, hHL, hLT, hLL, _⟩, hSib⟩ :=
    gRunWitnessAB B gB_amm ⟨by decide, by decide, by decide, by decide, hLim⟩ hCoreHyps ⟨rfl, rfl⟩
  dsimp only [hCoreHyps] at hHT hHL hLT hLL
  refine ⟨sPost, hAmmE, hHnd, hDisp, hEnt, hQ1, hQ2, ?_, ?_, ?_, hSib, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [hHT] | rw [hHL] | rw [hLT] | rw [hLL]
    decide

end Percolator.Verify.AbstractOp23LpGrowWitnessB

#print axioms Percolator.Verify.AbstractOp23LpGrowWitnessB.witness_caseB_lpGrow_sameSide_oracleAmm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowWitnessB."
