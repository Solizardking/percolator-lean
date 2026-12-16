import Percolator.Verify.TypedOp23LpGrowWitnessC1

/-!
**Issue #157 Concrete Kernel-Verified Witness C (Case C — Genuinely Linked 2-Transaction
Compiled LP Flip Short → Long, REAL `OracleAmmMatcher.entrypoint` on BOTH Tx 1 and Tx 2)**:
Instantiates `dispatch_oracleAmm_twoStep_lpFlip_exists` on `gStateCaseC1 → sMid → gStateCaseC2Canon → s2`:
- **Tx 1 (`mode = 1`, `takerIsLong = 1`, `maxQty = 200_000`)**: REAL `OracleAmmMatcher.entrypoint`
  quotes `(px1 = 999_000, fq1 = 200_000)`, and `Core.dispatch` closes LP Short `250_000` to flat
  (`active = 0`) on `sMid` and reduces Taker Long `500_000 → 250_000`.
- **Inter-tx link (`SameAccounts sMid gStateCaseC2Canon`)**: all protocol accounts (`Dex`,
  `Market 1`, `Taker`, `LP`, and all 16 leg slots) of `gStateCaseC2Canon` are proved equal to `sMid`.
- **Tx 2 (`mode = 4`, `takerIsLong = 0`, `maxQty = 200_000`)**: REAL `OracleAmmMatcher.entrypoint`
  quotes `(px2 = 996_900, fq2 = 200_000)` (`fq1 + fq2 = 400_000`), and `Core.dispatch` closes Taker's
  remaining Long (`active = 0`) and opens LP's flipped Long (`active = 1`, `side = SIDE_LONG ≠ SIDE_SHORT`,
  `rawBasis = 250_000`), preserving Taker's Market 2 sibling leg untouched across `s0 → sMid → s2`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowPreHyps Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowDispatch Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedOp23LpGrowTwoTxFlip
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessLock Percolator.Verify.TypedOp23LpGrowWitnessStep
open Percolator.Verify.TypedOp23LpGrowWitnessAmm Percolator.Verify.TypedOp23LpGrowWitnessCSteps
open Percolator.Verify.TypedOp23LpGrowWitnessC2 Percolator.Verify.TypedOp23LpGrowWitnessC1

/-- **Issue #157 Concrete Kernel-Verified Witness C (Case C — Genuinely Linked 2-Tx Compiled LP Flip
    Short → Long, REAL `OracleAmmMatcher.entrypoint` on BOTH Tx 1 & Tx 2, `s0 → sMid → s2`)**. -/
theorem witness_caseC_lpFlip_twoTx_oracleAmm :
    ∃ sMid s2 : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC1) = (0, gAmmState1Of gStateCaseC1) ∧
      Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC1 = (0, sMid) ∧
      (PortfolioHeader.read sMid gTakerDataV).capital = 515799 ∧
      (Leg.read sMid (legPtrAt gTakerDataV 0)).rawBasis = 250000 ∧
      (PortfolioHeader.read sMid gLpDataV).capital = 10012700 ∧
      (PortfolioHeader.read sMid gLpDataV).totalLockedMm = 0 ∧
      (Leg.read sMid (legPtrAt gLpDataV 0)).active = 0 ∧
      SameAccounts sMid gStateCaseC2Canon gDDataV gMkt1DataV gTakerDataV gLpDataV gMcDataV ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of gStateCaseC2Canon) = (0, gAmmState1Of gStateCaseC2Canon) ∧
      Core.dispatch ACC_MEM_LO gStateCaseC2Canon = .ok () s2 ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC2Canon = (0, s2) ∧
      (200000 : UInt64).toNat + (200000 : UInt64).toNat = (400000 : UInt64).toNat ∧
      (PortfolioHeader.read s2 gTakerDataV).capital = 525180 ∧
      (PortfolioHeader.read s2 gTakerDataV).totalLockedMm = 5000 ∧
      (Leg.read s2 (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read s2 (legPtrAt gTakerDataV 1) = Leg.read gStateCaseC1 (legPtrAt gTakerDataV 1) ∧
      (PortfolioHeader.read s2 gLpDataV).capital = 10003319 ∧
      (PortfolioHeader.read s2 gLpDataV).totalLockedMm = 10001 ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).rawBasis = 250000 := by
  have B1 := gExtractPrefix gC1_prefix rfl (by decide) (by decide)
    (by
      unfold offerLimitOk
      decide)
  let sK1 := gStateCoreOf gStateCaseC1 gC1Offer 999000 200000
  have hMk1 : readPubkey sK1 gMkt1KeyV = gMktKey := B1.env.2.2.2.2.2.2.2.1
  have hSpLe1 : sK1.stackSp.toNat ≤ gArgsBufV.toNat := B1.spK.symm ▸ Nat.le_refl _
  let H1 : SettledMultiHyps 752 1 gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV sK1 :=
    { D := gD0Val, M := gC1M0, HL := gC1HT, HS := gC1HL, LL := gC1LT, LS := gC1LL
      slotL := 0, slotS := 0, mktKey := gMkt1KeyV, qty := 200000, execPrice := 999000
      freshCtx := gFreshCtxV, allowWide := 0, hiL := by decide, hiS := by decide
      room := ⟨B1.spK.symm ▸ by decide, B1.spK.symm ▸ by decide⟩
      align := B1.spK.symm ▸ by decide
      modeRead := fun _ => gC1_modeRead
      argsRead := B1.args
      cL := ⟨B1.reads.1, B1.reads.2.1, B1.reads.2.2.1, B1.reads.2.2.2.2.1, MemStackOr.refl _ _⟩
      cS := ⟨B1.reads.1, B1.reads.2.1, B1.reads.2.2.2.1, B1.reads.2.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      statusOk := Or.inl rfl
      findL := gFindLeg0 B1.reads.2.2.2.2.1 rfl rfl
      findS := gFindLeg0 B1.reads.2.2.2.2.2.2.2 rfl rfl
      mktKeyL := hMk1.symm ▸ rfl, mktKeyS := hMk1.symm ▸ rfl
      mktKeyValid := sv_of_lt (by decide)
      mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      actL := by decide, actS := by decide, sideL := rfl, sideS := rfl
      oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide
      mktL := by decide, mktS := by decide, qtyPos := by decide
      leL := by decide, leS := by decide, remPosL := fun _ => by decide
      remPosS := fun h => absurd h (by decide)
      cntL := fun h => absurd h (by decide), cntS := fun _ => by decide
      settleL := by decide, settleS := by decide
      fullMmL := fun h => absurd h (by decide), fullImL := fun h => absurd h (by decide)
      fullMmS := fun _ => B1.slotK.symm ▸ by decide, fullImS := fun _ => B1.slotK.symm ▸ by decide
      fitsRedL := B1.slotK.symm ▸ by decide, fitsRedS := B1.slotK.symm ▸ by decide
      clampOk := fun _ _ _ => by decide, sprBound := by decide
      payS := fun _ h => absurd h (by decide), recvL := fun _ h => absurd h (by decide)
      payL := fun _ _ => B1.slotK.symm ▸ by decide, recvS := fun _ _ => B1.slotK.symm ▸ by decide
      freshNz := fun _ _ => by decide
      multiGateL := fun _ _ t hBel hH hL hM hOth => by
        rw [B1.slotK] at hH hL ⊢
        refine ⟨by decide, by decide, gLocked_taker_01 (gStaticEnv_pres B1.env hSpLe1 (fun _ h => h) hBel)
          (Nat.le_trans hBel.2 hSpLe1) hH hL
          ((hOth 1 (by decide) (by decide)).trans B1.reads.2.2.2.2.2.1) hM
          (fun j hj h0 h1 => (congrArg Leg.active (hOth j hj h0)).trans (B1.inTk j hj h0 h1))
          (by
            unfold gMkt1LiveProp
            decide) (by decide)⟩
      multiGateS := fun _ h => absurd h (by decide) }
  let hTail1 := gBuildSettledTail B1 rfl rfl rfl rfl rfl rfl
  have hSpan1 : SpanValid (gFrontOf gStateCaseC1).mcData AmmOff.size := by
    rw [B1.fEq.2.2.2.1]
    exact sv_of_lt (by decide)
  obtain ⟨n1, acc1, ix1, pid1, hParse1, hLen1, hOp1⟩ := B1.parse
  have hA1 := gC1_amm
  -- Prove `SameAccounts` from Tx 1's deterministic `Core.dispatch` post-state (including live `mcData`).
  have hSameLink : ∀ sMid, Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid →
      SameAccounts sMid gStateCaseC2Canon gDDataV gMkt1DataV gTakerDataV gLpDataV gMcDataV := by
    intro sMid hD1
    have hRun1 : ∀ (f : MatcherFront) (sM sC : SvmState) (tail : SettledMatcherTailReady f sC 999000 200000),
        f.dData = gDDataV → f.takerData = gTakerDataV → f.lpData = gLpDataV → f.mcData = gMcDataV →
        tail.offer = gC1Offer → tail.sCore = sK1 →
        matcherFront ACC_MEM_LO gStateCaseC1 = .ok f sM →
        sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
        (sC.readU32 (f.mcData + AmmOff.magic) = (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.magic) ∧
          sC.readU32 (f.mcData + AmmOff.status) = (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.status) ∧
          sC.readU64 (f.mcData + AmmOff.seq) = (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.seq) ∧
          sC.readU64 (f.mcData + AmmOff.quotesBase) = 999000 ∧
          sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = 200000) →
        ((gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
          (gAmmState1Of gStateCaseC1).readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
          (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.seq) = f.reqSeq ∧
          (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + AmmOff.quotesBase) = 999000 ∧
          (gAmmState1Of gStateCaseC1).readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = 200000) →
        SpanValid f.mcData AmmOff.size →
        ∃ sMid', Core.dispatch ACC_MEM_LO gStateCaseC1 = .ok () sMid' ∧
          SettledTradeOutcome gDDataV gMkt1DataV gTakerDataV gLpDataV 200000 999000 sK1.slot
            gD0Val gC1M0 gC1HT gC1HL gC1LT gC1LL 0 0 sMid' ∧
          (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
            Leg.read sMid' (legPtrAt gTakerDataV j) = Leg.read sK1 (legPtrAt gTakerDataV j)) ∧
          (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
            Leg.read sMid' (legPtrAt gLpDataV j) = Leg.read sK1 (legPtrAt gLpDataV j)) ∧
          (∀ o : Nat, o < AmmOff.size.toNat →
            sMid'.mem (gMcDataV + UInt64.ofNat o) = sC.mem (gMcDataV + UInt64.ofNat o)) := by
      intro f sM sC tail hFd hFt hFl hFm hOff hCo hFr hCp hRt hHd hSp
      cases f
      dsimp only at hFd hFt hFl hFm
      subst hFd
      subst hFt
      subst hFl
      subst hFm
      rcases tail with ⟨sL, sCo, of, se, fr, rd, cn, mo, cx, wr, qd, sl, rm, al, slo, ab, aba, ca, ch⟩
      dsimp only at hOff hCo
      cases hOff
      cases hCo
      obtain ⟨sMid', _, _, _, hDm, _, _, hOu, hTk, hLp, hMc⟩ :=
        dispatch_oracleAmm_reducing_mode1_entry_exists hFr (gAmmEntry_ok hA1) hCp hRt hHd
          ⟨sL, sK1, gC1Offer, se, fr, rd, cn, mo, cx, wr, qd, sl, rm, al, slo, ab, aba, ca, ch⟩
          hSp gC1_mcDisj rfl rfl rfl ⟨by decide, by decide, by decide,
            show (200000 : UInt64).toNat ≤ gC1Offer.maxQty.toNat by decide,
            show offerLimitOk 999000 gC1Offer.limitPrice 1 1 by
              unfold offerLimitOk
              decide⟩ H1 hParse1 hLen1 hOp1
      exact ⟨sMid', hDm, hOu, hTk, hLp, hMc⟩
    obtain ⟨sMid', hDm, hOu, hTk, hLp, hMc⟩ := hRun1 (gFrontOf gStateCaseC1) (gStateMOf gStateCaseC1)
      (gStateCOf gStateCaseC1) hTail1 B1.fEq.1 B1.fEq.2.1 B1.fEq.2.2.1 B1.fEq.2.2.2.1 rfl rfl B1.front B1.cpi
      ⟨hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, hA1.2.2.2.2.1, hA1.2.2.2.2.2.1⟩
      ⟨hA1.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.1,
        hA1.2.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.2⟩ hSpan1
    have hEq := hD1.symm.trans hDm
    injection hEq with _ hSm
    subst hSm
    rw [B1.slotK] at hOu
    have hAc := gC2Canon_accounts
    have hPt := gC2_eq_postTrade
    refine ⟨(hAc.1.trans hPt.1).trans hOu.1.symm, (hAc.2.1.trans hPt.2.1).trans hOu.2.1.symm,
      (hAc.2.2.1.trans hPt.2.2.1).trans hOu.2.2.1.symm,
      (hAc.2.2.2.1.trans hPt.2.2.2.1).trans hOu.2.2.2.1.symm, fun j hj => ⟨?_, ?_⟩,
      fun o ho => (gC2Canon_mcMem o ho).trans (hMc o ho).symm⟩
    · by_cases h0 : j = 0
      · subst h0
        exact (hAc.2.2.2.2.1.trans hPt.2.2.2.2.1).trans hOu.2.2.2.2.1.symm
      · by_cases h1 : j = 1
        · subst h1
          exact (hAc.2.2.2.2.2.1.trans B1.reads.2.2.2.2.2.1.symm).trans (hTk 1 hj h0).symm
        · exact ((hAc.2.2.2.2.2.2.2.1 j hj h0 h1).trans
            (tail_zero_c1 (f := fun j => Leg.read sK1 (legPtrAt gTakerDataV j)) gC1_zeroTk j hj h0 h1).symm).trans
            (hTk j hj h0).symm
    · by_cases h0 : j = 0
      · subst h0
        exact (hAc.2.2.2.2.2.2.1.trans hPt.2.2.2.2.2).trans hOu.2.2.2.2.2.1.symm
      · have hZeroLp : Leg.read sK1 (legPtrAt gLpDataV j) = zeroLeg :=
          if h1 : j = 1 then h1 ▸ gC1_zeroLp.1
          else tail_zero_c1 (f := fun j => Leg.read sK1 (legPtrAt gLpDataV j)) gC1_zeroLp.2 j hj h0 h1
        exact ((hAc.2.2.2.2.2.2.2.2 j hj h0).trans hZeroLp.symm).trans (hLp j hj h0).symm
  obtain ⟨sMid, s2, hE1, hD1, hEnt1, hOut1, hMidAct, hSame, hD2, hEnt2, _, hRes, hSib⟩ :=
    gC1_run_twoTx B1.fEq.1 B1.fEq.2.1 B1.fEq.2.2.1 B1.fEq.2.2.2.1 B1.front
      (gAmmState0Of_marshaled (by decide +kernel)) (gAmmEntry_ok hA1) B1.cpi
      ⟨hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, hA1.2.2.2.2.1, hA1.2.2.2.2.2.1⟩
      ⟨hA1.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.1,
        hA1.2.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.2⟩
      hTail1 rfl rfl hSpan1 H1
      (show gC1LL.rawBasis = sideRedVal gC1M0.oiShort gC1M0.rawBasisShort gC1LL.rawBasis 200000 by decide)
      (B1.slotK.symm ▸ show (settleFullL (settleFullM gC1M0 gC1HT gC1LT) gC1HL gC1LL 100).posPnl = 0 by decide)
      rfl rfl hSameLink hParse1 hLen1 hOp1
  -- Extract exact `s2` fields from Tx 2's deterministic `Core.dispatch` outcome.
  obtain ⟨tail2, H2, _, hfT2, hfL2, _, _, hQ2Eq, hSlSell2, hSlBuy2, hH2D, _, hCore2Eq, hFr2, _, hAmm2, hCpi2,
    hRet2, hHdr2, hSpan2, hSide2, hMkt2, hQ2, n2, acc2, ix2, pid2, hParse2, hLen2, hOp2⟩ := gC2_tx2_package
  obtain ⟨s2', _, _, _, hD2', _, _, hOut2, _, _⟩ :=
    dispatch_oracleAmm_lpGrow_mode4_entry_exists hFr2 hAmm2 hCpi2 hRet2 hHdr2 tail2
      hSpan2 hSide2 hMkt2 hQ2 H2 hParse2 hLen2 hOp2
  have hS2Eq := hD2.symm.trans hD2'
  injection hS2Eq with _ hS2
  subst hS2
  dsimp only [H1] at hOut1 hMidAct hSib
  rw [B1.slotK] at hOut1
  have hHT2 : PortfolioHeader.read s2 gTakerDataV =
      hoPostHdrSell .unalloc H2.M H2.HSell H2.HBuy H2.LSell H2.LBuy
        (readPubkey tail2.sCore H2.mktKey) (lpGrowHoMode 0) H2.qty H2.execPrice tail2.sCore.slot :=
    hfT2 ▸ hOut2.2.2.1
  have hHL2 : PortfolioHeader.read s2 gLpDataV =
      hoPostHdrBuy .unalloc H2.M H2.HSell H2.HBuy H2.LSell H2.LBuy
        (readPubkey tail2.sCore H2.mktKey) (lpGrowHoMode 0) H2.qty H2.execPrice tail2.sCore.slot :=
    hfL2 ▸ hOut2.2.2.2.1
  have hLT2 : Leg.read s2 (legPtrAt gTakerDataV H2.slotSell) =
      hoPostLegSell .unalloc H2.M H2.HSell H2.HBuy H2.LSell H2.LBuy
        (readPubkey tail2.sCore H2.mktKey) (lpGrowHoMode 0) H2.qty tail2.sCore.slot :=
    hfT2 ▸ hOut2.2.2.2.2.1
  have hLL2 : Leg.read s2 (legPtrAt gLpDataV H2.slotBuy) =
      hoPostLegBuy .unalloc H2.M H2.HSell H2.HBuy H2.LSell H2.LBuy
        (readPubkey tail2.sCore H2.mktKey) (lpGrowHoMode 0) H2.qty H2.execPrice tail2.sCore.slot :=
    hfL2 ▸ hOut2.2.2.2.2.2.1
  have hSlot2 : tail2.sCore.slot = 100 := hH2D.2.2.2.2.2.2.2.1
  have hMk2 : readPubkey tail2.sCore gMkt1KeyV = gMktKey := hH2D.2.2.2.2.2.2.2.2
  have hOut2Eval :
      (PortfolioHeader.read s2 gTakerDataV).capital = 525180 ∧
      (PortfolioHeader.read s2 gTakerDataV).totalLockedMm = 5000 ∧
      (Leg.read s2 (legPtrAt gTakerDataV 0)).active = 0 ∧
      (PortfolioHeader.read s2 gLpDataV).capital = 10003319 ∧
      (PortfolioHeader.read s2 gLpDataV).totalLockedMm = 10001 ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read s2 (legPtrAt gLpDataV 0)).rawBasis = 250000 := by
    rw [hH2D.1, hH2D.2.1, hH2D.2.2.1, hH2D.2.2.2.1, hH2D.2.2.2.2.1, hH2D.2.2.2.2.2.1,
      hQ2Eq, hH2D.2.2.2.2.2.2.1, hSlot2, hMk2] at hHT2 hHL2
    rw [hH2D.1, hH2D.2.1, hH2D.2.2.1, hH2D.2.2.2.1, hH2D.2.2.2.2.1, hH2D.2.2.2.2.2.1,
      hQ2Eq, hSlSell2, hSlot2, hMk2] at hLT2
    rw [hH2D.1, hH2D.2.1, hH2D.2.2.1, hH2D.2.2.2.1, hH2D.2.2.2.2.1, hH2D.2.2.2.2.2.1,
      hQ2Eq, hH2D.2.2.2.2.2.2.1, hSlBuy2, hSlot2, hMk2] at hLL2
    rw [hHT2, hHL2, hLT2, hLL2]
    decide
  refine ⟨sMid, s2, hE1, hD1, hEnt1, ?_, ?_, ?_, ?_, hMidAct, hSame, hAmm2, hD2, hEnt2, hRes,
    hOut2Eval.1, hOut2Eval.2.1, hOut2Eval.2.2.1,
    (hSib 1 (by decide) (by decide)).trans (B1.reads.2.2.2.2.2.1.trans B1.reads.2.2.2.2.2.2.1.symm),
    hOut2Eval.2.2.2.1, hOut2Eval.2.2.2.2.1, hOut2Eval.2.2.2.2.2.1, hOut2Eval.2.2.2.2.2.2.1,
    hOut2Eval.2.2.2.2.2.2.2⟩
  · rw [hOut1.2.2.1]
    decide
  · rw [hOut1.2.2.2.2.1]
    decide
  · rw [hOut1.2.2.2.1]
    decide
  · rw [hOut1.2.2.2.1]
    decide

end Percolator.Verify.TypedOp23LpGrowWitnessC

#print axioms Percolator.Verify.TypedOp23LpGrowWitnessC.witness_caseC_lpFlip_twoTx_oracleAmm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC."
