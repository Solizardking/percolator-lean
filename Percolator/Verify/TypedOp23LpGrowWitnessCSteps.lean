import Percolator.Verify.TypedOp23LpGrowWitnessStep

/-!
Step 1 (`mode = 1` closing LP Short to unallocated) and Step 2 (`mode = 2` opening LP Long)
builders for Issue #157 Concrete Witness C (Case C: Atomic Single-Tx LP Flip Short → Long).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessCSteps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessLock
open Percolator.Verify.TypedOp23LpGrowWitnessStep

def gCM0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   800000, 800000, 1000000, 1000000, 800000, 800000, K_ZERO + 10000000, K_ZERO, 0, 0, 2, 500,
   0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gCHT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 30000, gDexKey, gTakerOwnerKey, 500000, 30000, 60000, ⟨0, 0, 0, 0⟩⟩

def gCHL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 12500, gDexKey, gLpOwnerKey, 10000000, 12500, 25000, gMatcherCtxKey⟩

def gCLT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 500000, K_ZERO, 500, 25000, 50000, 100, 25000⟩

def gCLL : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, gMktKey, 250000, K_ZERO, 0, 12500, 25000, 100, 12500⟩

def gCOffer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, 0, 400000, 0⟩

theorem gC_step1 (B : gPrefixBundle gStateCaseC gCOffer 999000 400000 gCM0 gCHT gCHL gCLT gCLL)
    (s7 : SvmState) (subArgs : Ptr)
    (m7 : MemStackOr (gStateCoreOf gStateCaseC gCOffer 999000 400000) s7 (fun _ => False))
    (b7 : Below (gStateCoreOf gStateCaseC gCOffer 999000 400000) s7 (fun _ => False))
    (sl7 : s7.slot = (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot)
    (al7 : s7.stackSp.toNat % 8 = 0) (rm7 : StackRoom s7 688)
    (md7 : s7.readU8 (subArgs + TradeArgs.modeOff) = 1)
    (aw7 : s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = 0)
    (mk7 : s7.readU64 (subArgs + TradeArgs.mktKeyOff) = gMkt1KeyV)
    (qy7 : s7.readU64 (subArgs + TradeArgs.qtyOff) =
      sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis)
    (px7 : s7.readU64 (subArgs + TradeArgs.execPriceOff) = 999000)
    (fc7 : s7.readU64 (subArgs + TradeArgs.freshCtxOff) = gFreshCtxV) :
    ∃ H1 : SettledMultiMode1Hyps gDDataV gMkt1DataV gTakerDataV gLpDataV subArgs s7,
      H1.D = gD0Val ∧ H1.M = gCM0 ∧ H1.HL = gCHT ∧ H1.HS = gCHL ∧ H1.LL = gCLT ∧ H1.LS = gCLL ∧
      H1.slotL = 0 ∧ H1.slotS = 0 ∧
      H1.qty = sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis ∧ H1.execPrice = 999000 := by
  have hSpLe : (gStateCoreOf gStateCaseC gCOffer 999000 400000).stackSp.toNat ≤ gArgsBufV.toNat :=
    B.spK.symm ▸ Nat.le_refl _
  have hD7 : Dex.read s7 gDDataV = gD0Val :=
    (Dex.read_eq_of_memStackOr gQuadFrame_tkLp.pfL.vd m7 fun _ _ h => h).trans B.reads.1
  have hM7 : Market.read s7 gMkt1DataV = gCM0 :=
    (Market.read_eq_of_memStackOr gQuadFrame_tkLp.pfL.vm m7 fun _ _ h => h).trans B.reads.2.1
  have hHT7 : PortfolioHeader.read s7 gTakerDataV = gCHT :=
    (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) m7 fun _ _ h => h).trans B.reads.2.2.1
  have hHL7 : PortfolioHeader.read s7 gLpDataV = gCHL :=
    (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) m7 fun _ _ h => h).trans B.reads.2.2.2.1
  have hLT7 : Leg.read s7 (legPtrAt gTakerDataV 0) = gCLT :=
    (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg (by decide)).vl m7 fun _ _ h => h).trans
      B.reads.2.2.2.2.1
  have hSib7 : Leg.read s7 (legPtrAt gTakerDataV 1) = gSibVal :=
    (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg (by decide)).vl m7 fun _ _ h => h).trans
      B.reads.2.2.2.2.2.1
  have hLL7 : Leg.read s7 (legPtrAt gLpDataV 0) = gCLL :=
    (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfS.leg (by decide)).vl m7 fun _ _ h => h).trans
      B.reads.2.2.2.2.2.2.2
  have hEnv7 : gStaticEnv s7 := gStaticEnv_pres B.env hSpLe (fun _ h => h.elim) b7
  have hSl7 : s7.slot = 100 := sl7.trans B.slotK
  have hB7 : s7.stackSp.toNat ≤ gArgsBufV.toNat := Nat.le_trans b7.2 hSpLe
  refine ⟨{
    D := gD0Val, M := gCM0, HL := gCHT, HS := gCHL, LL := gCLT, LS := gCLL,
    slotL := 0, slotS := 0, mktKey := gMkt1KeyV, qty := 200000, execPrice := 999000,
    freshCtx := gFreshCtxV, allowWide := 0, hiL := by decide, hiS := by decide,
    room := rm7, align := al7, modeRead := fun _ => md7, argsRead := ⟨mk7, aw7, qy7, px7, fc7⟩,
    cL := ⟨hD7, hM7, hHT7, hLT7, MemStackOr.refl _ _⟩,
    cS := ⟨hD7, hM7, hHL7, hLL7, MemStackOr.refl _ _⟩,
    statusOk := Or.inl rfl, findL := gFindLeg0 hLT7 rfl rfl, findS := gFindLeg0 hLL7 rfl rfl,
    mktKeyL := hEnv7.2.2.2.2.2.2.2.1.symm ▸ rfl, mktKeyS := hEnv7.2.2.2.2.2.2.2.1.symm ▸ rfl,
    mktKeyValid := sv_of_lt (by decide),
    mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1,
    actL := by decide, actS := by decide, sideL := rfl, sideS := rfl,
    oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
    mktL := by decide, mktS := by decide, qtyPos := by decide,
    leL := by decide, leS := by decide, remPosL := by decide, remPosS := by decide,
    cntL := by decide, cntS := by decide, settleL := by decide, settleS := by decide,
    fullMmL := fun _ => hSl7.symm ▸ by decide, fullImL := fun _ => hSl7.symm ▸ by decide,
    fullMmS := fun _ => hSl7.symm ▸ by decide, fullImS := fun _ => hSl7.symm ▸ by decide,
    fitsRedL := hSl7.symm ▸ by decide, fitsRedS := hSl7.symm ▸ by decide,
    clampOk := fun _ _ _ => by decide, sprBound := by decide,
    payS := fun _ h => absurd h (by decide), recvL := fun _ h => absurd h (by decide),
    payL := fun _ _ => hSl7.symm ▸ by decide, recvS := fun _ _ => hSl7.symm ▸ by decide,
    freshNz := fun _ _ => by decide,
    multiGateL := fun _ _ t hBel hH hL hM hOth => by
      rw [hSl7] at hH hL ⊢
      refine ⟨by decide, by decide, gLocked_taker_01 (gStaticEnv_pres hEnv7 hB7 (fun _ h => h) hBel)
        (Nat.le_trans hBel.2 hB7) hH hL ((hOth 1 (by decide) (by decide)).trans hSib7) hM
        (fun j hj h0 h1 => (congrArg Leg.active ((hOth j hj h0).trans
          (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg hj).vl m7 fun _ _ h => h))).trans
          (B.inTk j hj h0 h1))
        (by
          unfold gMkt1LiveProp
          decide) (by decide)⟩,
    multiGateS := fun _ h => absurd h (by decide) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def gCMidD : Dex :=
  postTradeDex gD0Val gCM0 gCHT gCHL gCLT gCLL
private def gCMidM : Market :=
  postTradeMkt gCM0 gCHT gCHL gCLT gCLL 200000
private def gCMidHT : PortfolioHeader :=
  postTradeHdrL gCM0 gCHT gCHL gCLT gCLL 200000 999000 100
private def gCMidHL : PortfolioHeader :=
  postTradeHdrS gCM0 gCHT gCHL gCLT gCLL 200000 999000 100
private def gCMidLT : Leg :=
  postTradeLegL gCM0 gCHT gCHL gCLT gCLL 200000 100
private def gCMidLL : Leg :=
  postTradeLegS gCM0 gCHT gCHL gCLT gCLL 200000 100

theorem gC_step2 (B : gPrefixBundle gStateCaseC gCOffer 999000 400000 gCM0 gCHT gCHL gCLT gCLL)
    (sMid s6 : SvmState) (subArgs : Ptr)
    (hOut1 : SettledTradeOutcome gDDataV gMkt1DataV gTakerDataV gLpDataV
      (sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis) 999000
      (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot gD0Val gCM0 gCHT gCHL gCLT gCLL 0 0 sMid)
    (hOthTkM : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read sMid (legPtrAt gTakerDataV j) =
        Leg.read (gStateCoreOf gStateCaseC gCOffer 999000 400000) (legPtrAt gTakerDataV j))
    (hOthLpM : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read sMid (legPtrAt gLpDataV j) =
        Leg.read (gStateCoreOf gStateCaseC gCOffer 999000 400000) (legPtrAt gLpDataV j))
    (m6 : MemStackOr sMid s6 (fun _ => False))
    (b6 : Below (gStateCoreOf gStateCaseC gCOffer 999000 400000) s6
      (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (sl6 : s6.slot = (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot)
    (al6 : s6.stackSp.toNat % 8 = 0) (rm6 : StackRoom s6 960)
    (md6 : s6.readU8 (subArgs + TradeArgs.modeOff) = 2)
    (mk6 : s6.readU64 (subArgs + TradeArgs.mktKeyOff) = gMkt1KeyV)
    (qy6 : s6.readU64 (subArgs + TradeArgs.qtyOff) =
      400000 - sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis)
    (px6 : s6.readU64 (subArgs + TradeArgs.execPriceOff) = 999000)
    (fc6 : s6.readU64 (subArgs + TradeArgs.freshCtxOff) = gFreshCtxV) :
    let cBoth := sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis
    let kind2 : LpStartKind :=
      if gCLL.active ≠ 0 ∧ sideRedVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis cBoth = gCLL.rawBasis ∧
        (settleFullL (settleFullM gCM0 gCHT gCLT) gCHL gCLL
          (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot).posPnl = 0
      then .unalloc else .flat
    ∃ H2 : LpGrowMode23Hyps kind2 2 gDDataV gMkt1DataV gTakerDataV gLpDataV subArgs s6,
      H2.D = Dex.read sMid gDDataV ∧ H2.M = Market.read sMid gMkt1DataV ∧
      H2.HSell = PortfolioHeader.read sMid gTakerDataV ∧ H2.HBuy = PortfolioHeader.read sMid gLpDataV ∧
      H2.LSell = Leg.read sMid (legPtrAt gTakerDataV 0) ∧
      H2.LBuy = Leg.read sMid (legPtrAt gLpDataV 0) ∧
      H2.slotSell = 0 ∧ H2.slotBuy = 0 ∧
      H2.mktKey = gMkt1KeyV ∧ H2.qty = 400000 - cBoth ∧ H2.execPrice = 999000 := by
  have hSlK : (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot = 100 := B.slotK
  have hSl6 : s6.slot = 100 := sl6.trans hSlK
  have hSpLe : (gStateCoreOf gStateCaseC gCOffer 999000 400000).stackSp.toNat ≤ gArgsBufV.toNat :=
    B.spK.symm ▸ Nat.le_refl _
  have hEnv6 : gStaticEnv s6 := gStaticEnv_pres B.env hSpLe (fun _ h => h) b6
  have hB6 : s6.stackSp.toNat ≤ gArgsBufV.toNat := Nat.le_trans b6.2 hSpLe
  have hMk6 : readPubkey s6 gMkt1KeyV = gMktKey := hEnv6.2.2.2.2.2.2.2.1
  have hOutD : Dex.read sMid gDDataV = gCMidD := hOut1.1
  have hOutM : Market.read sMid gMkt1DataV = gCMidM := hOut1.2.1
  have hOutHT : PortfolioHeader.read sMid gTakerDataV = gCMidHT := by
    have h := hOut1.2.2.1
    rw [hSlK] at h
    exact h
  have hOutHL : PortfolioHeader.read sMid gLpDataV = gCMidHL := by
    have h := hOut1.2.2.2.1
    rw [hSlK] at h
    exact h
  have hOutLT : Leg.read sMid (legPtrAt gTakerDataV 0) = gCMidLT := by
    have h := hOut1.2.2.2.2.1
    rw [hSlK] at h
    exact h
  have hOutLL : Leg.read sMid (legPtrAt gLpDataV 0) = gCMidLL := by
    have h := hOut1.2.2.2.2.2.1
    rw [hSlK] at h
    exact h
  have hD6 : Dex.read s6 gDDataV = gCMidD :=
    (Dex.read_eq_of_memStackOr gQuadFrame_tkLp.pfL.vd m6 fun _ _ h => h).trans hOutD
  have hM6 : Market.read s6 gMkt1DataV = gCMidM :=
    (Market.read_eq_of_memStackOr gQuadFrame_tkLp.pfL.vm m6 fun _ _ h => h).trans hOutM
  have hHT6 : PortfolioHeader.read s6 gTakerDataV = gCMidHT :=
    (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) m6 fun _ _ h => h).trans hOutHT
  have hHL6 : PortfolioHeader.read s6 gLpDataV = gCMidHL :=
    (PortfolioHeader.read_eq_of_memStackOr (sv_of_lt (by decide)) m6 fun _ _ h => h).trans hOutHL
  have hLT6 : Leg.read s6 (legPtrAt gTakerDataV 0) = gCMidLT :=
    (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg (by decide)).vl m6 fun _ _ h => h).trans hOutLT
  have hLL6 : Leg.read s6 (legPtrAt gLpDataV 0) = gCMidLL :=
    (Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfS.leg (by decide)).vl m6 fun _ _ h => h).trans hOutLL
  have hSib6 : Leg.read s6 (legPtrAt gTakerDataV 1) = gSibVal :=
    ((Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg (by decide)).vl m6 fun _ _ h => h).trans
      (hOthTkM 1 (by decide) (by decide))).trans B.reads.2.2.2.2.2.1
  have hInTk6 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read s6 (legPtrAt gTakerDataV j)).active = 0 := fun j hj h0 h1 =>
    (congrArg Leg.active ((Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfL.leg hj).vl m6
      fun _ _ h => h).trans (hOthTkM j hj h0))).trans (B.inTk j hj h0 h1)
  have hInLp6 : ∀ j : UInt64, j.toNat < 8 → (Leg.read s6 (legPtrAt gLpDataV j)).active = 0 :=
    fun j hj => by
      by_cases h0 : j = 0
      · subst h0
        rw [hLL6]
        decide
      · exact (congrArg Leg.active ((Leg.read_eq_of_memStackOr (gQuadFrame_tkLp.pfS.leg hj).vl m6
          fun _ _ h => h).trans (hOthLpM j hj h0))).trans (B.inLp j hj h0)
  have hKind : (if gCLL.active ≠ 0 ∧ sideRedVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis
        (sideCapVal gCM0.oiShort gCM0.rawBasisShort gCLL.rawBasis) = gCLL.rawBasis ∧
        (settleFullL (settleFullM gCM0 gCHT gCLT) gCHL gCLL
          (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot).posPnl = 0
      then LpStartKind.unalloc else LpStartKind.flat) = .unalloc := by
    rw [hSlK]
    decide
  dsimp only
  rw [hKind]
  refine ⟨{
    D := gCMidD, M := gCMidM, HSell := gCMidHT, HBuy := gCMidHL, LSell := gCMidLT,
    LBuy := gCMidLL, slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 200000,
    execPrice := 999000, freshCtx := gFreshCtxV, modeValid := Or.inl rfl, hiSell := by decide,
    hiBuy := by decide, room := rm6, align := al6, modeRead := fun _ => md6,
    argsRead := ⟨mk6, qy6, px6, fc6⟩,
    cSell := ⟨hD6, hM6, hHT6, hLT6, MemStackOr.refl _ _⟩,
    cBuy := ⟨hD6, hM6, hHL6, hLL6, MemStackOr.refl _ _⟩,
    statusOk := Or.inl (by decide), oracleFresh := fun _ => hSl6.symm ▸ by decide,
    findSell := gFindLeg0 hLT6 (by decide) (by decide),
    mktKeySell := hMk6.symm ▸ by decide, mktKeyValid := sv_of_lt (by decide),
    mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1,
    mktKeyDisjBuy := Or.inr (by decide), actSell := by decide, sideSell := by decide,
    lpAlloc := fun _ => ⟨fun j hj => Or.inl (hInLp6 j hj),
      fun j hj => absurd hj (Nat.not_lt_zero _), by decide⟩,
    lpHit := fun h => absurd rfl h, lpSide := trivial,
    oiPos := by decide, adlOk := by decide, mktSell := by decide, qtyPos := by decide,
    qtyLeCap := by decide, remPos := by decide, cntSell := fun _ => hMk6.symm ▸ by decide,
    settleSell := by decide, settleBuy := hMk6.symm ▸ by decide,
    fullMmSell := fun _ => hSl6.symm ▸ by decide, fullImSell := fun _ => hSl6.symm ▸ by decide,
    fitsDebSell := hSl6.symm ▸ hMk6.symm ▸ by decide, clampOk := fun _ _ => by decide,
    sprBound := by decide,
    sprPayBuy := fun _ h => by
      rcases h with a | b
      · exact absurd a.2 (by decide)
      · exact absurd b.1 (by decide),
    sprRecvSell := fun _ h => by
      rcases h with a | b
      · exact absurd a.2 (by decide)
      · exact absurd b.1 (by decide),
    sprPaySell := fun _ _ => hSl6.symm ▸ hMk6.symm ▸ by decide,
    sprRecvBuy := fun _ _ => hMk6.symm ▸ by decide,
    feeNotBound := by decide, feeValBound := by decide, feeOk := fun _ => hMk6.symm ▸ by decide,
    cntBuy := fun _ => hMk6.symm ▸ by decide, rawBuyOvf := hMk6.symm ▸ by decide,
    fitsCredBuy := hSl6.symm ▸ hMk6.symm ▸ by decide, freshNz := by decide,
    multiGateBuy := fun t hBel hH hL hM hOth => by
      rw [hSl6] at hH hL ⊢
      rw [hMk6] at hH hL hM ⊢
      refine ⟨by decide, by decide, gLocked_lp_slot0 (gStaticEnv_pres hEnv6 hB6 (fun _ h => h) hBel)
        (Nat.le_trans hBel.2 hB6) hH hL hM
        (fun j hj hne => (congrArg Leg.active (hOth j hj hne)).trans (hInLp6 j hj))
        (by
          unfold gMkt1LiveProp
          decide)⟩,
    multiGateSell := fun _ _ _ t hBel hH hL hM hOth => by
      rw [hSl6] at hH hL ⊢
      rw [hMk6] at hH hL hM ⊢
      refine ⟨by decide, by decide, gLocked_taker_sib1 (gStaticEnv_pres hEnv6 hB6 (fun _ h => h) hBel)
        (Nat.le_trans hBel.2 hB6) hH
        (Or.inr (by
          rw [hL]
          decide))
        ((hOth 1 (by decide) (by decide)).trans hSib6)
        (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (hInTk6 j hj h0 h1))
        (by decide)⟩ },
    hOutD.symm, hOutM.symm, hOutHT.symm, hOutHL.symm, hOutLT.symm, hOutLL.symm,
    rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedOp23LpGrowWitnessCSteps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessCSteps."
