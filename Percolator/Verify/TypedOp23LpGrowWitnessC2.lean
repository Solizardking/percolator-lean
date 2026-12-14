import Percolator.Verify.TypedOp23LpGrowWitnessCSteps

/-!
Tx 2 (`mode = 4`, `takerIsLong = 0`, `maxQty = 200_000`) prefix extraction, REAL compiled
`OracleAmmMatcher.entrypoint` verification, and `LpGrowCoreHyps` for Issue #157 Witness C
(linked 2-transaction compiled LP Flip Short → Long).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon Percolator.Verify.TypedOp23LpGrowWitnessLock
open Percolator.Verify.TypedOp23LpGrowWitnessStep Percolator.Verify.TypedOp23LpGrowWitnessAmm
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps

theorem gC2_prefix : gC2PrefixProp := by
  unfold gC2PrefixProp gC2PrefixPropAux
  decide +kernel

theorem gC2_amm : gAmmEntryProp gStateCaseC2Canon 996900 200000 := by
  unfold gAmmEntryProp
  decide +kernel

private theorem tail_eq_c2 {α : Type} {v : α} {f : UInt64 → α}
    (h : f 2 = v ∧ f 3 = v ∧ f 4 = v ∧ f 5 = v ∧ f 6 = v ∧ f 7 = v)
    (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : f j = v := by
  have hJ : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hJ with a | a | a | a | a | a | a | a
  · exact absurd (UInt64.toNat_inj.mp a) h0
  · exact absurd (UInt64.toNat_inj.mp a) h1
  · exact (show j = 2 from UInt64.toNat_inj.mp a) ▸ h.1
  · exact (show j = 3 from UInt64.toNat_inj.mp a) ▸ h.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp a) ▸ h.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.2

/-- Extracted Tx 2 operational package ready to feed into `dispatch_oracleAmm_twoStep_lpFlip_exists`. -/
theorem gC2_tx2_package :
    ∃ (tail2 : LpGrowTailReady 1040 (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) 996900 200000)
      (H2 : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0)
        (gFrontOf gStateCaseC2Canon).dData gMkt1DataV
        (gFrontOf gStateCaseC2Canon).takerData (gFrontOf gStateCaseC2Canon).lpData
        tail2.offer.argsBuf tail2.sCore),
      (gFrontOf gStateCaseC2Canon).dData = gDDataV ∧
      (gFrontOf gStateCaseC2Canon).takerData = gTakerDataV ∧
      (gFrontOf gStateCaseC2Canon).lpData = gLpDataV ∧
      H2.M.marketId = gC1M0.marketId ∧ H2.qty = 200000 ∧ H2.slotSell = 0 ∧
      H2.slotBuy = 0 ∧
      (H2.M = gC2M0 ∧ H2.HSell = gC2HT ∧ H2.HBuy = gC2HL ∧ H2.LSell = gC2LT ∧
        H2.LBuy = gC2LL ∧ H2.mktKey = gMkt1KeyV ∧ H2.execPrice = 996900) ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read tail2.sCore (legPtrAt gTakerDataV j) = Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j)) ∧
      tail2.sCore = gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000 ∧
      matcherFront ACC_MEM_LO gStateCaseC2Canon = .ok (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon) ∧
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
  obtain ⟨hP, hF, hC, hHdrV, hS, hW, hFEq, hLV, hKV, hRds, hIT, hIL, hEnv, _⟩ := gC2_prefix
  have hFront : matcherFront ACC_MEM_LO gStateCaseC2Canon =
      .ok (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon) := by
    unfold gFrontOf gStateMOf
    cases hm : matcherFront ACC_MEM_LO gStateCaseC2Canon with
    | ok _ _ => rfl
    | err _ _ => exact Bool.noConfusion (hm ▸ hF)
  have hCpi : sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
      (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) =
      .ok 0 (gStateCOf gStateCaseC2Canon) := by
    unfold gStateCOf
    dsimp only
    cases hc : sysInvokeSignedC (gFrontOf gStateCaseC2Canon).wire.1 (gFrontOf gStateCaseC2Canon).wire.2.1
        (gFrontOf gStateCaseC2Canon).wire.2.2 0 0 (gStateMOf gStateCaseC2Canon) with
    | ok rc _ =>
      rw [hc] at hC
      have h0 : rc = 0 := beq_iff_eq.mp hC
      subst h0
      rfl
    | err _ _ =>
      rw [hc] at hC
      exact Bool.noConfusion hC
  have hSetup : matcherBackSetup (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) =
      .ok () (gStateLOf gStateCaseC2Canon) := by
    unfold gStateLOf
    cases hs : matcherBackSetup (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) with
    | ok u _ =>
      cases u
      rfl
    | err _ _ => exact Bool.noConfusion (hs ▸ hS)
  have hRead : matcherOfferRead (gFrontOf gStateCaseC2Canon).ctxBuf 0 (gStateLOf gStateCaseC2Canon) =
      .ok gC2Offer (gStateLOf gStateCaseC2Canon) := by
    obtain ⟨_, _, c0, c8, c16, c24, c32, ma0, ix0, ix1, ix2, ix10, _, _⟩ := hLV
    unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 gC2Offer
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      hFEq.2.2.2.2.1, c0, c8, c16, c24, c32, ma0, ix0, ix1, ix2, ix10]
    rfl
  have hWrite : matcherOfferWrite gC2Offer 996900 200000 (gStateLOf gStateCaseC2Canon) =
      .ok () (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000) := by
    unfold gStateCoreOf
    cases hw : matcherOfferWrite gC2Offer 996900 200000 (gStateLOf gStateCaseC2Canon) with
    | ok u _ =>
      cases u
      rfl
    | err _ _ => exact Bool.noConfusion (hw ▸ hW)
  have hParse : ∃ n acc ix pid, parseIxOnly ACC_MEM_LO gStateCaseC2Canon = .ok (n, acc, ix, pid) gStateCaseC2Canon ∧
      1 ≤ ix.len.toNat ∧ gStateCaseC2Canon.readU8 ix.ptr = 23 := by
    cases hp : parseIxOnly ACC_MEM_LO gStateCaseC2Canon with
    | err _ _ => exact Bool.noConfusion (hp ▸ hP)
    | ok v s' =>
      rw [hp] at hP
      have hs' := PureM.parseIxOnly ACC_MEM_LO gStateCaseC2Canon v s' hp
      subst hs'
      rcases v with ⟨n, acc, ix, pid⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
      exact ⟨n, acc, ix, pid, rfl, hP.1, hP.2⟩
  let sK2 := gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000
  have hSpK : sK2.stackSp = gArgsBufV := hKV.1
  have hSlotK : sK2.slot = 100 := hKV.2.1
  have hMk : readPubkey sK2 gMkt1KeyV = gMktKey := hEnv.2.2.2.2.2.2.2.1
  have hSpLe : sK2.stackSp.toNat ≤ gArgsBufV.toNat := hSpK.symm ▸ Nat.le_refl _
  have hZeroTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      Leg.read sK2 (legPtrAt gTakerDataV j) = zeroLeg :=
    tail_eq_c2 (f := fun j => Leg.read sK2 (legPtrAt gTakerDataV j)) hIT
  have hInTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read sK2 (legPtrAt gTakerDataV j)).active = 0 :=
    fun j hj h0 h1 => congrArg Leg.active (hZeroTk j hj h0 h1)
  have hCore2Tk : ∀ j : UInt64, j.toNat < 8 →
      Leg.read sK2 (legPtrAt gTakerDataV j) = Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j) := by
    intro j hj
    have hAc := gC2Canon_accounts
    by_cases h0 : j = 0
    · subst h0
      exact hRds.2.2.2.2.1.trans hAc.2.2.2.2.1.symm
    · by_cases h1 : j = 1
      · subst h1
        exact hRds.2.2.2.2.2.1.trans hAc.2.2.2.2.2.1.symm
      · exact (hZeroTk j hj h0 h1).trans (hAc.2.2.2.2.2.2.2.1 j hj h0 h1).symm
  have hInLp : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      (Leg.read sK2 (legPtrAt gLpDataV j)).active = 0 :=
    fun j hj h0 => if h1 : j = 1 then h1 ▸ hIL.1 else
      tail_eq_c2 (f := fun j => (Leg.read sK2 (legPtrAt gLpDataV j)).active) hIL.2 j hj h0 h1
  have hInLpAll : ∀ j : UInt64, j.toNat < 8 → (Leg.read sK2 (legPtrAt gLpDataV j)).active = 0 :=
    fun j hj => if h0 : j = 0 then
      h0 ▸ (congrArg Leg.active hRds.2.2.2.2.2.2.2).trans (by decide)
    else hInLp j hj h0
  let tail2 : LpGrowTailReady 1040 (gFrontOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon) 996900 200000 :=
    { sLoop := gStateLOf gStateCaseC2Canon, sCore := sK2, offer := gC2Offer, setup := hSetup
      frame := fun x hx =>
        (TypedVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem
          (hHdrV.2.2.2.1.symm ▸ by decide) (hHdrV.2.2.2.1.symm ▸ by decide)
          (hFEq.2.2.2.2.1.symm ▸ by decide) hSetup).1 x
          (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
      read := hRead, count := rfl, modeEq := rfl, context := hFEq.2.2.2.1.symm
      write := hWrite
      quad := by
        rw [hFEq.1, hFEq.2.1, hFEq.2.2.1]
        exact gQuadFrame_tkLp
      stackLe := hLV.1.symm ▸ hHdrV.2.2.2.1.symm ▸ by decide
      room := ⟨hLV.1.symm ▸ by decide, hLV.1.symm ▸ by decide⟩
      align := hLV.1.symm ▸ by decide
      slot := hLV.2.1.trans hHdrV.2.2.2.2.symm
      argsBound := hHdrV.2.2.2.1.symm ▸ by decide
      argsBase := hHdrV.2.2.2.1.symm ▸ by decide
      ctxAbove := hHdrV.2.2.2.1.symm ▸ hFEq.2.2.2.2.1.symm ▸ by decide
      ctxHi := hFEq.2.2.2.2.1.symm ▸ by decide }
  let H2 : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0) gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV sK2 :=
    { D := gC2D0, M := gC2M0, HSell := gC2HT, HBuy := gC2HL, LSell := gC2LT, LBuy := gC2LL
      slotSell := 0, slotBuy := 0, mktKey := gMkt1KeyV, qty := 200000, execPrice := 996900
      freshCtx := gFreshCtxV, modeValid := Or.inl rfl, hiSell := by decide, hiBuy := by decide
      room := ⟨hSpK.symm ▸ by decide, hSpK.symm ▸ by decide⟩
      align := hSpK.symm ▸ by decide
      modeRead := fun h => by cases h
      argsRead := ⟨hKV.2.2.1, hKV.2.2.2.2.1, hKV.2.2.2.2.2.1, hKV.2.2.2.2.2.2⟩
      cSell := ⟨hRds.1, hRds.2.1, hRds.2.2.1, hRds.2.2.2.2.1, MemStackOr.refl _ _⟩
      cBuy := ⟨hRds.1, hRds.2.1, hRds.2.2.2.1, hRds.2.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      statusOk := Or.inl (by decide)
      oracleFresh := fun _ => hSlotK.symm ▸ by decide
      findSell := gFindLeg0 hRds.2.2.2.2.1 (by decide) (by decide)
      mktKeySell := hMk.symm ▸ by decide
      mktKeyValid := sv_of_lt (by decide)
      mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      mktKeyDisjBuy := Or.inr (by decide)
      actSell := by decide
      sideSell := by decide
      lpAlloc := fun _ => ⟨fun j hj => Or.inl (hInLpAll j hj),
        fun j hj => absurd hj (Nat.not_lt_zero _), by decide⟩
      lpHit := fun h => absurd rfl h
      lpSide := trivial
      oiPos := by decide
      adlOk := by decide
      mktSell := by decide
      qtyPos := by decide
      qtyLeCap := by decide
      remPos := by decide
      cntSell := fun _ => hMk.symm ▸ by decide
      settleSell := by decide
      settleBuy := hMk.symm ▸ by decide
      fullMmSell := fun _ => hSlotK.symm ▸ by decide
      fullImSell := fun _ => hSlotK.symm ▸ by decide
      fitsDebSell := hSlotK.symm ▸ hMk.symm ▸ by decide
      clampOk := fun _ _ => by decide
      sprBound := by decide
      sprPayBuy := fun _ h => by
        rcases h with a | b
        · exact absurd a.2 (by decide)
        · exact absurd b.1 (by decide)
      sprRecvSell := fun _ h => by
        rcases h with a | b
        · exact absurd a.2 (by decide)
        · exact absurd b.1 (by decide)
      sprPaySell := fun _ _ => hSlotK.symm ▸ hMk.symm ▸ by decide
      sprRecvBuy := fun _ _ => hMk.symm ▸ by decide
      feeNotBound := by decide
      feeValBound := by decide
      feeOk := fun _ => hMk.symm ▸ by decide
      cntBuy := fun _ => hMk.symm ▸ by decide
      rawBuyOvf := hMk.symm ▸ by decide
      fitsCredBuy := hSlotK.symm ▸ hMk.symm ▸ by decide
      freshNz := by decide
      multiGateBuy := fun t hBel hH hL hM hOth => by
        rw [hSlotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_lp_slot0 (gStaticEnv_pres hEnv hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH hL hM
          (fun j hj hne => (congrArg Leg.active (hOth j hj hne)).trans (hInLpAll j hj))
          (by
            unfold gMkt1LiveProp
            decide)⟩
      multiGateSell := fun _ _ _ t hBel hH hL hM hOth => by
        rw [hSlotK] at hH hL ⊢
        rw [hMk] at hH hL hM ⊢
        refine ⟨by decide, by decide, gLocked_taker_sib1 (gStaticEnv_pres hEnv hSpLe (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe) hH
          (Or.inr (by
            rw [hL]
            decide))
          ((hOth 1 (by decide) (by decide)).trans hRds.2.2.2.2.2.1)
          (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (hInTk j hj h0 h1))
          (by decide)⟩ }
  have hCast : ∀ {d t l : Ptr} (hd : d = gDDataV) (ht : t = gTakerDataV) (hl : l = gLpDataV),
      ∃ Hc : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0) d gMkt1DataV t l gArgsBufV sK2,
        Hc.M.marketId = gC1M0.marketId ∧ Hc.qty = 200000 ∧ Hc.slotSell = 0 ∧ Hc.slotBuy = 0 ∧
        (Hc.M = gC2M0 ∧ Hc.HSell = gC2HT ∧ Hc.HBuy = gC2HL ∧ Hc.LSell = gC2LT ∧
          Hc.LBuy = gC2LL ∧ Hc.mktKey = gMkt1KeyV ∧ Hc.execPrice = 996900) := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨H2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hH2Cast, hMId, hQ, hSlS, hSlB, hEqs⟩ := hCast hFEq.1 hFEq.2.1 hFEq.2.2.1
  have hCtxSpan : SpanValid (gFrontOf gStateCaseC2Canon).mcData AmmOff.size := by
    rw [hFEq.2.2.2.1]
    exact sv_of_lt (by decide)
  have hA := gC2_amm
  refine ⟨tail2, hH2Cast, hFEq.1, hFEq.2.1, hFEq.2.2.1, hMId, hQ, hSlS, hSlB, hEqs, hCore2Tk, rfl, hFront,
    gAmmEntry_ok hA, hCpi,
    ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1⟩,
    ⟨hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2⟩,
    hCtxSpan, rfl, rfl,
    ⟨by decide, by decide, by decide, show (200000 : UInt64).toNat ≤ gC2Offer.maxQty.toNat by decide,
      show offerLimitOk 996900 gC2Offer.limitPrice 4 0 by
        unfold offerLimitOk
        decide⟩, hParse⟩

end Percolator.Verify.TypedOp23LpGrowWitnessC2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC2."
