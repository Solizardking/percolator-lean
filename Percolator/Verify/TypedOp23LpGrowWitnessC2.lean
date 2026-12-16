import Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

/-!
Tx 2 (`mode = 4`, `takerIsLong = 0`, `maxQty = 200_000`) `LpGrowTailReady` and `LpGrowCoreHyps`
packaging for Issue #157 Witness C (linked 2-transaction compiled LP Flip Short → Long, with live
post-Tx-1 matcher context `seq: 1 → 2` through REAL compiled `OracleAmmMatcher.entrypoint`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon Percolator.Verify.TypedOp23LpGrowWitnessLock
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps Percolator.Verify.TypedOp23LpGrowWitnessC2Pre

/-- Extracted Tx 2 operational package ready to feed into `dispatch_oracleAmm_twoStep_lpFlip_exists`. -/
theorem gC2_tx2_package :
    ∃ (tail2 : LpGrowTailReady 1040 (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) 996900 200000)
      (H2 : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0)
        (gFrontOf gStateCaseC2Canon).dData gMkt1DataV
        (gFrontOf gStateCaseC2Canon).takerData (gFrontOf gStateCaseC2Canon).lpData
        tail2.offer.argsBuf tail2.sCore),
      (gFrontOf gStateCaseC2Canon).dData = gDDataV ∧ (gFrontOf gStateCaseC2Canon).takerData = gTakerDataV ∧
      (gFrontOf gStateCaseC2Canon).lpData = gLpDataV ∧ (gFrontOf gStateCaseC2Canon).mcData = gMcDataV ∧
      H2.M.marketId = gC1M0.marketId ∧ H2.qty = 200000 ∧ H2.slotSell = 0 ∧ H2.slotBuy = 0 ∧
      (H2.M = gC2M0 ∧ H2.HSell = gC2HT ∧ H2.HBuy = gC2HL ∧ H2.LSell = gC2LT ∧
        H2.LBuy = gC2LL ∧ H2.mktKey = gMkt1KeyV ∧ H2.execPrice = 996900 ∧
        tail2.sCore.slot = 100 ∧ readPubkey tail2.sCore gMkt1KeyV = gMktKey) ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read tail2.sCore (legPtrAt gTakerDataV j) = Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j)) ∧
      tail2.sCore = gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000 ∧
      matcherFront ACC_MEM_LO gStateCaseC2Canon = .ok (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon) ∧
      TypedOp23LpGrowTwoTxLink.MatcherCpiInputMarshaled (gStateMOf gStateCaseC2Canon)
        (gAmmState0Of gStateCaseC2Canon) (gFrontOf gStateCaseC2Canon) gAmmCtxV gAmmLpV gAmmReqV ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC2Canon) = (0, gAmmState1Of gStateCaseC2Canon) ∧
      sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
        (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) =
        .ok 0 (gStateCOf gStateCaseC2Canon) ∧
      ((gStateCOf gStateCaseC2Canon).readU32 ((gFrontOf gStateCaseC2Canon).mcData + AmmOff.magic) =
          (gAmmState1Of gStateCaseC2Canon).readU32 (gAmmCtxV + AmmOff.magic) ∧
        (gStateCOf gStateCaseC2Canon).readU32 ((gFrontOf gStateCaseC2Canon).mcData + AmmOff.status) =
          (gAmmState1Of gStateCaseC2Canon).readU32 (gAmmCtxV + AmmOff.status) ∧
        (gStateCOf gStateCaseC2Canon).readU64 ((gFrontOf gStateCaseC2Canon).mcData + AmmOff.seq) =
          (gAmmState1Of gStateCaseC2Canon).readU64 (gAmmCtxV + AmmOff.seq) ∧
        (gStateCOf gStateCaseC2Canon).readU64 ((gFrontOf gStateCaseC2Canon).mcData + AmmOff.quotesBase) = 996900 ∧
        (gStateCOf gStateCaseC2Canon).readU64
          ((gFrontOf gStateCaseC2Canon).mcData + (AmmOff.quotesBase + 8)) = 200000) ∧
      ((gAmmState1Of gStateCaseC2Canon).readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
        (gAmmState1Of gStateCaseC2Canon).readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
        (gAmmState1Of gStateCaseC2Canon).readU64 (gAmmCtxV + AmmOff.seq) = (gFrontOf gStateCaseC2Canon).reqSeq ∧
        (gAmmState1Of gStateCaseC2Canon).readU64 (gAmmCtxV + AmmOff.quotesBase) = 996900 ∧
        (gAmmState1Of gStateCaseC2Canon).readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = 200000) ∧
      SpanValid (gFrontOf gStateCaseC2Canon).mcData AmmOff.size ∧
      tail2.offer.takerIsLong = 0 ∧ AccountView.dataPtr tail2.offer.mkt = gMkt1DataV ∧
      (0 < (996900 : UInt64).toNat ∧ (996900 : UInt64).toNat ≤ MAX_PRICE.toNat ∧
        0 < (200000 : UInt64).toNat ∧ (200000 : UInt64).toNat ≤ tail2.offer.maxQty.toNat ∧
        offerLimitOk 996900 tail2.offer.limitPrice 4 0) ∧
      (∃ (n2 : UInt64) (acc2 : AccountView) (ix2 : LeanSVM.ByteSlice) (pid2 : Ptr),
        parseIxOnly ACC_MEM_LO gStateCaseC2Canon = .ok (n2, acc2, ix2, pid2) gStateCaseC2Canon ∧
        1 ≤ ix2.len.toNat ∧ gStateCaseC2Canon.readU8 ix2.ptr = 23) := by
  have B := gC2_extract
  let sK2 := gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000
  have hMk : readPubkey sK2 gMkt1KeyV = gMktKey := B.env.2.2.2.2.2.2.2.1
  have hSpLe : sK2.stackSp.toNat ≤ gArgsBufV.toNat := B.spK.symm ▸ Nat.le_refl _
  have hInTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 → (Leg.read sK2 (legPtrAt gTakerDataV j)).active = 0 :=
    fun j hj h0 h1 => congrArg Leg.active (B.zeroTk j hj h0 h1)
  let tail2 : LpGrowTailReady 1040 (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) 996900 200000 :=
    { sLoop := gStateLOf gStateCaseC2Canon, sCore := sK2, offer := gC2Offer, setup := B.setup
      frame := fun x hx => (AbstractVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem
        (B.spC.symm ▸ by decide) (B.spC.symm ▸ by decide) (B.fEq.2.2.2.2.1.symm ▸ by decide) B.setup).1 x
        (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
      read := B.read, count := rfl, modeEq := rfl, context := B.fEq.2.2.2.1.symm, write := B.write
      quad := by
        rw [B.fEq.1, B.fEq.2.1, B.fEq.2.2.1]
        exact gQuadFrame_tkLp
      stackLe := B.spL.symm ▸ B.spC.symm ▸ by decide
      room := ⟨B.spL.symm ▸ by decide, B.spL.symm ▸ by decide⟩
      align := B.spL.symm ▸ by decide, slot := B.slotL
      argsBound := B.spC.symm ▸ by decide, argsBase := B.spC.symm ▸ by decide
      ctxAbove := B.spC.symm ▸ B.fEq.2.2.2.2.1.symm ▸ by decide, ctxHi := B.fEq.2.2.2.2.1.symm ▸ by decide }
  let H2 : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0) gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV sK2 :=
    { D := gC2D0, M := gC2M0, HSell := gC2HT, HBuy := gC2HL, LSell := gC2LT, LBuy := gC2LL
      slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 200000, execPrice := 996900
      freshCtx := gFreshCtxV, modeValid := Or.inl rfl, hiSell := by decide, hiBuy := by decide
      room := ⟨B.spK.symm ▸ by decide, B.spK.symm ▸ by decide⟩, align := B.spK.symm ▸ by decide
      modeRead := fun h => by cases h
      argsRead := B.args
      cSell := ⟨B.rds.1, B.rds.2.1, B.rds.2.2.1, B.rds.2.2.2.2.1, MemStackOr.refl _ _⟩
      cBuy := ⟨B.rds.1, B.rds.2.1, B.rds.2.2.2.1, B.rds.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      statusOk := Or.inl (by decide), oracleFresh := fun _ => B.slotK.symm ▸ by decide
      findSell := gFindLeg0 B.rds.2.2.2.2.1 (by decide) (by decide), mktKeySell := hMk.symm ▸ by decide
      mktKeyValid := sv_of_lt (by decide), mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      mktKeyDisjBuy := Or.inr (by decide), actSell := by decide, sideSell := by decide
      lpAlloc := fun _ => ⟨fun j hj => Or.inl (B.inLpAll j hj), fun j hj => absurd hj (Nat.not_lt_zero _), by decide⟩
      lpHit := fun h => absurd rfl h, lpSide := trivial, oiPos := by decide, adlOk := by decide
      mktSell := by decide, qtyPos := by decide, qtyLeCap := by decide, remPos := by decide
      cntSell := fun _ => hMk.symm ▸ by decide, settleSell := by decide, settleBuy := hMk.symm ▸ by decide
      fullMmSell := fun _ => B.slotK.symm ▸ by decide, fullImSell := fun _ => B.slotK.symm ▸ by decide
      fitsDebSell := B.slotK.symm ▸ hMk.symm ▸ by decide, clampOk := fun _ _ => by decide, sprBound := by decide
      sprPayBuy := fun _ h => h.elim (fun a => absurd a.2 (by decide)) (fun b => absurd b.1 (by decide))
      sprRecvSell := fun _ h => h.elim (fun a => absurd a.2 (by decide)) (fun b => absurd b.1 (by decide))
      sprPaySell := fun _ _ => B.slotK.symm ▸ hMk.symm ▸ by decide, sprRecvBuy := fun _ _ => hMk.symm ▸ by decide
      feeNotBound := by decide, feeValBound := by decide, feeOk := fun _ => hMk.symm ▸ by decide
      cntBuy := fun _ => hMk.symm ▸ by decide, rawBuyOvf := hMk.symm ▸ by decide
      fitsCredBuy := B.slotK.symm ▸ hMk.symm ▸ by decide, freshNz := by decide
      multiGateBuy := fun t hBel hH hL hM hOth => by
        rw [B.slotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_lp_slot0 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH hL hM
          (fun j hj hne => (congrArg Leg.active (hOth j hj hne)).trans (B.inLpAll j hj))
          (by
            unfold gMkt1LiveProp
            decide)⟩
      multiGateSell := fun _ _ _ t hBel hH hL hM hOth => by
        rw [B.slotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_taker_sib1 (gStaticEnv_pres B.env hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH (Or.inr (hL.symm ▸ by decide))
          ((hOth 1 (by decide) (by decide)).trans B.rds.2.2.2.2.2.1)
          (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (hInTk j hj h0 h1)) (by decide)⟩ }
  have hCast : ∀ {d t l : Ptr} (hd : d = gDDataV) (ht : t = gTakerDataV) (hl : l = gLpDataV),
      ∃ Hc : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0) d gMkt1DataV t l gArgsBufV sK2,
        Hc.M.marketId = gC1M0.marketId ∧ Hc.qty = 200000 ∧ Hc.slotSell = 0 ∧ Hc.slotBuy = 0 ∧
        (Hc.M = gC2M0 ∧ Hc.HSell = gC2HT ∧ Hc.HBuy = gC2HL ∧ Hc.LSell = gC2LT ∧
          Hc.LBuy = gC2LL ∧ Hc.mktKey = gMkt1KeyV ∧ Hc.execPrice = 996900 ∧
          sK2.slot = 100 ∧ readPubkey sK2 gMkt1KeyV = gMktKey) := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨H2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, B.slotK, hMk⟩
  obtain ⟨hH2Cast, hMId, hQ, hSlS, hSlB, hEqs⟩ := hCast B.fEq.1 B.fEq.2.1 B.fEq.2.2.1
  have hCtxSpan : SpanValid (gFrontOf gStateCaseC2Canon).mcData AmmOff.size := by
    rw [B.fEq.2.2.2.1]
    exact sv_of_lt (by decide)
  have hA := gC2_amm
  refine ⟨tail2, hH2Cast, B.fEq.1, B.fEq.2.1, B.fEq.2.2.1, B.fEq.2.2.2.1, hMId, hQ, hSlS, hSlB, hEqs,
    B.core2Tk, rfl, B.front, gAmmState0Of_marshaled (by decide +kernel), gAmmEntry_ok hA, B.cpi,
    ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1⟩,
    ⟨hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2⟩,
    hCtxSpan, rfl, rfl,
    ⟨by decide, by decide, by decide, show (200000 : UInt64).toNat ≤ gC2Offer.maxQty.toNat by decide,
      show offerLimitOk 996900 gC2Offer.limitPrice 4 0 by
        unfold offerLimitOk
        decide⟩, B.parse⟩

end Percolator.Verify.TypedOp23LpGrowWitnessC2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC2."
