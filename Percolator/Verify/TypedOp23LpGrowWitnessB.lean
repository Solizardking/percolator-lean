import Percolator.Verify.TypedOp23LpGrowWitnessStep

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

namespace Percolator.Verify.TypedOp23LpGrowWitnessB

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowDispatch
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessLock
open Percolator.Verify.TypedOp23LpGrowWitnessStep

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

private def gBOffer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, 1, 400000, 0⟩

private theorem gB_prefix :
    gPrefixProp gStateCaseB gBOffer 1003400 400000 gBM0 gBHT gBHL gBLT gBLL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

/-- **Issue #157 Concrete Kernel-Verified Witness B (Case B — LP Grow Same Side, Taker Closes Short,
    REAL `OracleAmmMatcher.entrypoint` + `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`)**. -/
theorem witness_caseB_lpGrow_sameSide_oracleAmm :
    ∃ sPost : SvmState,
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
  have B := gExtractPrefix gB_prefix rfl (by decide) (by decide)
    (by
      unfold offerLimitOk
      decide)
  have hMk : readPubkey (gStateCoreOf gStateCaseB gBOffer 1003400 400000) gMkt1KeyV = gMktKey :=
    B.env.2.2.2.2.2.2.2.1
  have hSpLe : (gStateCoreOf gStateCaseB gBOffer 1003400 400000).stackSp.toNat ≤ gArgsBufV.toNat :=
    B.spK.symm ▸ Nat.le_refl _
  let hCoreHyps : LpGrowCoreHyps 1040 .sameSide 3 gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf gStateCaseB gBOffer 1003400 400000) :=
    { D := gD0Val, M := gBM0, HSell := gBHT, HBuy := gBHL, LSell := gBLT, LBuy := gBLL
      slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 400000, execPrice := 1003400
      freshCtx := gFreshCtxV, modeValid := Or.inr rfl, hiSell := by decide, hiBuy := by decide
      room := ⟨B.spK.symm ▸ by decide, B.spK.symm ▸ by decide⟩
      align := B.spK.symm ▸ by decide
      modeRead := fun h => by cases h
      argsRead := ⟨B.args.1, B.args.2.2.1, B.args.2.2.2.1, B.args.2.2.2.2⟩
      cSell := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.1, B.reads.2.2.2.2.1, MemStackOr.refl _ _⟩
      cBuy := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.2.1, B.reads.2.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      statusOk := Or.inl rfl
      oracleFresh := fun _ => B.slotK.symm ▸ by decide
      findSell := gFindLeg0 B.reads.2.2.2.2.1 rfl rfl
      mktKeySell := hMk.symm ▸ rfl
      mktKeyValid := sv_of_lt (by decide)
      mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      mktKeyDisjBuy := Or.inr (by decide)
      actSell := by decide
      sideSell := rfl
      lpAlloc := fun h => by cases h
      lpHit := fun _ => ⟨gFindLeg0 B.reads.2.2.2.2.2.2.2 rfl rfl, hMk.symm ▸ rfl, rfl⟩
      lpSide := ⟨rfl, by decide⟩
      oiPos := by decide
      adlOk := by decide
      mktSell := by decide
      qtyPos := by decide
      qtyLeCap := by decide
      remPos := by decide
      cntSell := fun _ => hMk.symm ▸ by decide
      settleSell := by decide
      settleBuy := hMk.symm ▸ by decide
      fullMmSell := fun _ => B.slotK.symm ▸ by decide
      fullImSell := fun _ => B.slotK.symm ▸ by decide
      fitsDebSell := B.slotK.symm ▸ hMk.symm ▸ by decide
      clampOk := fun _ _ => by decide
      sprBound := by decide
      sprPayBuy := fun _ h => by
        rcases h with a | b
        · exact absurd a.1 (by decide)
        · exact absurd b.2 (by decide)
      sprRecvSell := fun _ h => by
        rcases h with a | b
        · exact absurd a.1 (by decide)
        · exact absurd b.2 (by decide)
      sprPaySell := fun _ _ => B.slotK.symm ▸ hMk.symm ▸ by decide
      sprRecvBuy := fun _ _ => hMk.symm ▸ by decide
      feeNotBound := by decide
      feeValBound := by decide
      feeOk := fun _ => hMk.symm ▸ by decide
      cntBuy := fun h => absurd rfl h
      rawBuyOvf := hMk.symm ▸ by decide
      fitsCredBuy := B.slotK.symm ▸ hMk.symm ▸ by decide
      freshNz := by decide
      multiGateBuy := fun t hBel hH hL hM hOth => by
        rw [B.slotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_lp_slot0 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH hL hM
          (fun j hj hne => (congrArg Leg.active (hOth j hj hne)).trans (B.inLp j hj hne))
          (by
            unfold gMkt1LiveProp
            decide)⟩
      multiGateSell := fun _ _ _ t hBel hH hL hM hOth => by
        rw [B.slotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_taker_sib1 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH
          (Or.inr (by
            rw [hL]
            decide))
          ((hOth 1 (by decide) (by decide)).trans B.reads.2.2.2.2.2.1)
          (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (B.inTk j hj h0 h1))
          (by decide)⟩ }
  obtain ⟨sPost, hCore, _, hBel, hOut, hTkOth, _⟩ :=
    dispatchOfferCore_lpGrow_mode4_exists (takerIsLong := 1) gQuadFrame_tkLp hCoreHyps
  let hTail := gBuildTail (needRoom := 1040) B rfl rfl rfl rfl rfl (by decide)
  have hCore' : dispatchOfferCore (gFrontOf gStateCaseB).dData (AccountView.dataPtr gBOffer.mkt)
      (gFrontOf gStateCaseB).takerData (gFrontOf gStateCaseB).lpData gBOffer.argsBuf
      gBOffer.mode gBOffer.takerIsLong (gStateCoreOf gStateCaseB gBOffer 1003400 400000) = .ok () sPost := by
    rw [B.fEq.1, B.fEq.2.1, B.fEq.2.2.1]
    exact hCore
  have hBel' : Below (gStateCoreOf gStateCaseB gBOffer 1003400 400000) sPost
      (QuadWall (gFrontOf gStateCaseB).dData (AccountView.dataPtr gBOffer.mkt)
        (gFrontOf gStateCaseB).takerData (gFrontOf gStateCaseB).lpData) := by
    rw [B.fEq.1, B.fEq.2.1, B.fEq.2.2.1]
    exact hBel
  obtain ⟨n, acc, ix, pid, hParse, hLen, hOp⟩ := B.parse
  obtain ⟨hHnd, hDisp, hEnt⟩ :=
    gFinishSingleMode4 B.front B.cpi B.hdr hTail B.leg hCore' hBel' hParse hLen hOp
  have hHT1 := hOut.2.2.1
  have hHL1 := hOut.2.2.2.1
  have hLT1 := hOut.2.2.2.2.1
  have hLL1 := hOut.2.2.2.2.2.1
  dsimp only [hCoreHyps] at hHT1 hHL1 hLT1 hLL1 hTkOth
  rw [B.slotK, hMk] at hHT1 hHL1 hLT1 hLL1
  refine ⟨sPost, hHnd, hDisp, hEnt, B.quotes.1, B.quotes.2, ?_, ?_, ?_,
    (hTkOth 1 (by decide) (by decide)).trans (B.reads.2.2.2.2.2.1.trans B.reads.2.2.2.2.2.2.1.symm),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHT1]
    decide
  · rw [hHT1]
    decide
  · rw [hLT1]
    decide
  · rw [hHL1]
    decide
  · rw [hHL1]
    decide
  · rw [hLL1]
    decide
  · rw [hLL1]
    decide
  · rw [hLL1]
    decide

end Percolator.Verify.TypedOp23LpGrowWitnessB

#print axioms Percolator.Verify.TypedOp23LpGrowWitnessB.witness_caseB_lpGrow_sameSide_oracleAmm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessB."
