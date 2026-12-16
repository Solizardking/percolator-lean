import Percolator.Verify.AbstractOp23LpGrowWitnessAB

/-!
**Issue #157 Concrete Kernel-Verified Witness A (Case A — LP Open from Unallocated/Flat,
Taker Closes Long, `mode = 4`, REAL compiled `OracleAmmMatcher.entrypoint` CPI)**:
Post-ADL (`oiLong = 800_000 < rawBasisLong = 1_000_000`, `adlLong = 800_000 < ADL_ONE`),
multi-leg taker (sibling leg at slot 1 on Market 2 preserved untouched), unsettled winning PnL
(`kLong = K_ZERO + 10_000_000 > entryK`, `posPnl = 500`), flat LP (`active: 0 → 1`,
`side: FLAT → LONG`, `rawBasis: 0 → 500_000`), real compiled `OracleAmmMatcher.entrypoint` CPI
quoting `(execPrice = 996_800, fillQty = 400_000)`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowWitnessA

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

private def gAM0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   800000, 800000, 1000000, 1000000, 800000, 800000, K_ZERO + 10000000, K_ZERO, 0, 0, 1, 500,
   0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

private def gAHT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 30000, gDexKey, gTakerOwnerKey, 500000, 30000, 60000, ⟨0, 0, 0, 0⟩⟩

private def gAHL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 0, gDexKey, gLpOwnerKey, 10000000, 0, 0, gMatcherCtxKey⟩

private def gALT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 500000, K_ZERO, 500, 25000, 50000, 100, 25000⟩

private def gALL : Leg := ⟨0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0⟩

private theorem gA_prefix :
    gPrefixProp gStateCaseA (gMode4Off 0 400000 0) 996800 400000 gAM0 gAHT gAHL gALT gALL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

private theorem gA_amm : gAmmEntryProp gStateCaseA 996800 400000 := by
  unfold gAmmEntryProp
  decide +kernel

/-- **Issue #157 Concrete Kernel-Verified Witness A (Case A — LP Open from Flat, Taker Closes Long,
    REAL `OracleAmmMatcher.entrypoint` + `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`)**. -/
theorem witness_caseA_lpOpen_fromFlat_oracleAmm :
    ∃ sPost : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseA) = (0, gAmmState1Of gStateCaseA) ∧
      handleTradeWithMatcher ACC_MEM_LO gStateCaseA = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO gStateCaseA = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO gStateCaseA = (0, sPost) ∧
      (gStateCOf gStateCaseA).readU64 (gMcDataV + AmmOff.quotesBase) = 996800 ∧
      (gStateCOf gStateCaseA).readU64 (gMcDataV + AmmOff.quotesBase + 8) = 400000 ∧
      (PortfolioHeader.read sPost gTakerDataV).capital = 524720 ∧
      (PortfolioHeader.read sPost gTakerDataV).totalLockedMm = 5000 ∧
      (Leg.read sPost (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sPost (legPtrAt gTakerDataV 1) = Leg.read gStateCaseA (legPtrAt gTakerDataV 1) ∧
      (PortfolioHeader.read sPost gLpDataV).capital = 9981279 ∧
      (PortfolioHeader.read sPost gLpDataV).totalLockedMm = 20001 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).rawBasis = 500000 := by
  have hLim : offerLimitOk 996800 0 4 0 := by
    unfold offerLimitOk
    decide
  have B := gExtractPrefix gA_prefix rfl (by decide) (by decide) hLim
  have hMk := B.env.2.2.2.2.2.2.2.1
  let hCoreHyps : LpGrowCoreHyps 1040 .unalloc 2 gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf gStateCaseA (gMode4Off 0 400000 0) 996800 400000) := by
    refine' {
      D := gD0Val, M := gAM0, HSell := gAHT, HBuy := gAHL, LSell := gALT, LBuy := gALL
      slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 400000, execPrice := 996800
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
      lpAlloc := fun _ => ⟨fun j hj => Or.inl (Decidable.byCases (fun h0 : j = 0 =>
        (congrArg (fun k => (Leg.read _ (legPtrAt gLpDataV k)).active) h0).trans
          (congrArg Leg.active B.reads.2.2.2.2.2.2.2)) (B.inLp j hj)),
        fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
      lpHit := fun h => absurd rfl h
      lpSide := trivial
      multiGateBuy := fun t hBel hH hL hM hOth =>
        gGateLp B hBel hH hL hM hOth (B.slotK.symm ▸ hMk.symm ▸ by decide)
      multiGateSell := fun _ _ _ t hBel hH hL _ hOth =>
        gGateTk B hBel hH hL hOth (B.slotK.symm ▸ hMk.symm ▸ by decide), .. }
    all_goals
      try rw [B.slotK]
      decide
  obtain ⟨sPost, hAmmE, hHnd, hDisp, hEnt, hQ1, hQ2, ⟨_, _, hHT, hHL, hLT, hLL, _⟩, hSib⟩ :=
    gRunWitnessAB B gA_amm ⟨by decide, by decide, by decide, by decide, hLim⟩ hCoreHyps ⟨rfl, rfl⟩
  dsimp only [hCoreHyps] at hHT hHL hLT hLL
  refine ⟨sPost, hAmmE, hHnd, hDisp, hEnt, hQ1, hQ2, ?_, ?_, ?_, hSib, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [hHT] | rw [hHL] | rw [hLT] | rw [hLL]
    decide

end Percolator.Verify.AbstractOp23LpGrowWitnessA

#print axioms Percolator.Verify.AbstractOp23LpGrowWitnessA.witness_caseA_lpOpen_fromFlat_oracleAmm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowWitnessA."
