import Percolator.Verify.TypedMarketBookTradeCore23Aux

/-! `tradeCore` modes 2 and 3 (Long/Short position hand-off) preserve `TwoPflBookRel`. -/

namespace Percolator.Verify.TypedMarketBookTradeCore23

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open TypedMarketBookBase TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3
open TypedMarketBookTwoPfl TypedMarketBookT2Aux TypedMarketBookTradeRules TypedMarketBookTradeCore1
open TypedMarketBookTradeCoreOpen TypedMarketBookTradeCore1M TypedMarketBookTradeCore23H
open TypedMarketBookTradeCore23Aux

theorem m23_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hKey : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s' := by
  obtain ⟨hm0, hm1, hm23⟩ := m23_mode_flags hm
  unfold tradeCore at h
  obtain ⟨mktKeyPtr, hmktKey, h⟩ := SvmPeel.bind_pureM_ok h
  have hmktKey' : mktKeyPtr = s.readU64 (args + TradeArgs.mktKeyOff) := ((loadU64_ok_iff ..).mp hmktKey).1
  subst hmktKey'
  obtain ⟨mode, hmode, h⟩ := SvmPeel.bind_pureM_ok h
  have hmode' : mode = s.readU8 (args + TradeArgs.modeOff) := ((loadU8_ok_iff ..).mp hmode).1
  subst hmode'
  obtain ⟨allowWide, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨qty, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨execPrice, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨freshCtx, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨st, hst, h⟩ := SvmPeel.bind_pureM_ok h
  have hStEq : (Market.read s m).status = st := ((loadU8_ok_iff ..).mp hst).1.symm
  obtain ⟨curSlot, s1, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, stClk, memClk, _⟩ := getClockSlot_stepB (room.mono (by decide)) hClk
  have bClk := BookReadPres.of_stack qf (memClk.to_memStackOr room.2)
  have r1 := stClk.room_after (need := 1016) room
  have hKey1 := hKey.of_stack (memClk.to_memStackOr room.2)
  obtain ⟨mid, hMidR, h⟩ := SvmPeel.bind_pureM_ok h
  have hMid1 : (Market.read s1 m).marketId = mid := ((loadU64_ok_iff ..).mp hMidR).1.symm
  rw [hm0, hm1, hm23] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hStOk, h⟩ := SvmPeel.bind_require_ok h
  have hNotRes0 : (Market.read s m).status ≠ STATUS_RESOLVED := hStEq.symm ▸ m23_status_ne_res hStOk
  have h := optOracle_pure h
  obtain ⟨oiSide, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rMktSide, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨iL, hFindL, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.findLegLoop_pureM _ _ _⟩) h
  obtain ⟨hLtL, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨⟨⟩, hReqML, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.legRequireMarket_pure _ _ _⟩) h
  obtain ⟨sSell, hSideL1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hSideEq, h⟩ := SvmPeel.bind_require_ok h
  have hiL : iL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtL)
  have hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0 :=
    (findLegLoop_spec (h := hFindL)).2.elim (·.2.2.1.1) fun h0 => absurd (h0.1 ▸ hiL) (by decide)
  have hMidL1 : (Leg.read s1 (legPtrAt pL iL)).marketId = mid :=
    (findLegLoop_spec (h := hFindL)).2.elim (·.2.2.1.2) fun h0 => absurd (h0.1 ▸ hiL) (by decide)
  have hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk :=
    ((Leg.require_market_ok_iff ..).mp hReqML).1.trans hKey1.val
  let targetSide := if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT
  have hSideL : (Leg.read s1 (legPtrAt pL iL)).side = targetSide :=
    ((loadU8_ok_iff ..).mp hSideL1).1.symm.trans (beq_iff_eq.mp hSideEq)
  have hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT := by
    dsimp only [targetSide]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨iS, s1a, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, stA, _, hdA, hmA, hOthA, hAoth, hAact, hAmid, hAmkt, hAsum, hAwf⟩ :=
    findOrAlloc_book_quad qf.swap r1.2 hKey1.swap hAlloc
  have r1a := stA.room_after (need := 1016) r1
  obtain ⟨sBuy, hSBuy, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hSBuyOk, h⟩ := SvmPeel.bind_require_ok h
  have hSideS : (Leg.read s1a (legPtrAt pS iS)).side = SIDE_FLAT ∨
      (Leg.read s1a (legPtrAt pS iS)).side = targetSide := by
    have hsb : (Leg.read s1a (legPtrAt pS iS)).side = sBuy := ((loadU8_ok_iff ..).mp hSBuy).1.symm
    exact hsb.symm ▸ m23_side_buy_or hSBuyOk
  obtain ⟨_, s2, hSL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSL, sbL, hSLo⟩ := settle_book_quad qf hiL (r1a.mono (by decide)) hSL
  have r2 := stSL.room_after (need := 960) r1a
  obtain ⟨_, s3, hSS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSS, sbS, hSSo⟩ := settle_book_quad qf.swap hiS (r2.mono (by decide)) hSS
  have r3 := stSS.room_after (need := 904) r2
  obtain ⟨rSell, hrSell, h⟩ := SvmPeel.bind_pureM_ok h
  have hrSellR : rSell = (Leg.read s3 (legPtrAt pL iL)).rawBasis := ((loadU64_ok_iff ..).mp hrSell).1
  obtain ⟨rawXfer, s4, hSC, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hXferPos, hXferLe, _, stSC, memSC⟩ := sideCapAndRedU64_bounds (r3.mono (by decide)) hSC
  have bSC := BookReadPres.of_stack qf memSC
  have r4 := stSC.room_after (need := 888) r3
  obtain ⟨s4a, stCC, bCC, _, h⟩ := optCloseCap_cont qf (r4.mono (by decide)) h
  have r4a := stCC.room_after (need := 880) r4
  have b4 := bSC.trans bCC
  obtain ⟨_, s5, hDeb, h⟩ := (bind_ok_iff ..).mp h
  have hL4 : Leg.read s4a (legPtrAt pL iL) = Leg.read s2 (legPtrAt pL iL) :=
    (b4.legs1 iL hiL).trans (hSSo iL hiL)
  have hL4Raw : (Leg.read s4a (legPtrAt pL iL)).rawBasis = (Leg.read s1 (legPtrAt pL iL)).rawBasis := by
    rw [hL4, sbL.legRaw, hOthA iL hiL]
  have hL4Side : (Leg.read s4a (legPtrAt pL iL)).side = targetSide := by
    rw [hL4, sbL.legSide, hOthA iL hiL, hSideL]
  have hrSellEq : rSell = (Leg.read s4a (legPtrAt pL iL)).rawBasis := by
    rw [hrSellR, hL4, ← hSSo iL hiL]
  have hXferLe' : rawXfer.toNat ≤ (Leg.read s4a (legPtrAt pL iL)).rawBasis.toNat := by
    rw [← hrSellEq]
    exact hXferLe
  obtain ⟨hdD, hmidD, hstD, hpoolD, hrlD, hrsD, hpnlD, hactD, hDLact, hDLmkt, hDLmid, hDLpnl,
      hDLside, hDLraw, hDLlock, hDothL⟩ :=
    debitLegRaw_book qf.pfL hiL (r4a.mono (by decide)) hXferLe' hDeb
  obtain ⟨stDeb, hDebo⟩ := quad_rawLeg_other (side := none) qf hiL (r4a.mono (by decide)) hDeb
  have r5 := stDeb.room_after (need := 840) r4a
  obtain ⟨s5a, stSp, bSp, h⟩ := m23_spread_cont qf (r5.mono (by decide)) h
  have r5a := stSp.room_after (need := 824) r5
  obtain ⟨mp, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨bps, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨fee, s5b, hFee, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fFee, stFee⟩ := marginReq_rule (Nat.le_trans (by decide : 16 ≤ 824) r5a.1) r5a.2 hFee
  have bFee := BookReadPres.of_stack qf (fFee.mem.to_memStackOr r5a.2)
  have r5b := stFee.room_after (need := 808) r5a
  obtain ⟨s5c, stF2, bF2, h⟩ := m23_fee_cont qf r5b.2 h
  have r5c := stF2.room_after (need := 808) r5b
  have bSF := (bSp.trans bFee).trans bF2
  obtain ⟨_, s6, hCr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hdC, hmidC, hstC, hpoolC, hrlC, hrsC, hpnlC, hactC, hCSact, hCSmkt, hCSmid, hCSpnl,
      hCSside, hCSraw, hCothS⟩ :=
    creditLegRaw_book qf.pfS hiS (r5c.mono (by decide)) hCr
  obtain ⟨stCr, hCro⟩ := quad_rawLeg_other (side := some targetSide) qf.swap hiS (r5c.mono (by decide)) hCr
  have r6 := stCr.room_after (need := 768) r5c
  obtain ⟨s7, stIm, bIm, hFL⟩ := m23_im_cont qf (r6.mono (by decide)) h
  have r7 := stIm.room_after (need := 128) r6
  obtain ⟨hdFL, hmFL, hothFL, hFLc, hFLwf⟩ := freeLegIfEmpty_book qf.pfL hiL hFL
  obtain ⟨_, _, _, _, _, memFL, hspFL, _⟩ := freeLegIfEmpty_pres qf.pfL hiL hFL
  have stFL : StackStep s7 s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hspFL
  have hFLo := quad_pfl1_other qf (memFL.to_memStackOr r7.2)
  have hStAll : StackStep s s' 1056 :=
    ((((((((((stClk.trans stA).trans stSL).trans stSS).trans stSC).trans stCC).trans stDeb).trans
      ((stSp.trans stFee).trans stF2)).trans stCr).trans stIm).trans stFL).mono (by decide)
  have hMid0 : mid = (Market.read s m).marketId := hMid1.symm.trans bClk.mid
  have hL0 : Leg.read s1 (legPtrAt pL iL) = Leg.read s (legPtrAt pL iL) := bClk.legs1 iL hiL
  have hOthL (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iL) :
      Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    (hothFL j hj hne).trans ((bIm.legs1 j hj).trans ((hCro j hj).trans ((bSF.legs1 j hj).trans
      ((hDothL j hj hne).trans ((b4.legs1 j hj).trans ((hSSo j hj).trans
        ((sbL.otherLeg j hj hne).trans ((hOthA j hj).trans (bClk.legs1 j hj)))))))))
  have hOthS1a (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iS) :
      Leg.read s' (legPtrAt pS j) = Leg.read s1a (legPtrAt pS j) :=
    (hFLo j hj).trans ((bIm.legs2 j hj).trans ((hCothS j hj hne).trans ((bSF.legs2 j hj).trans
      ((hDebo j hj).trans ((b4.legs2 j hj).trans ((sbS.otherLeg j hj hne).trans (hSLo j hj)))))))
  have hOthS (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iS) :
      Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    (hOthS1a j hj hne).trans ((hAoth j hj hne).trans (bClk.legs2 j hj))
  have hS5c : Leg.read s5c (legPtrAt pS iS) = Leg.read s3 (legPtrAt pS iS) :=
    (bSF.legs2 iS hiS).trans ((hDebo iS hiS).trans (b4.legs2 iS hiS))
  have hS3 : (Leg.read s3 (legPtrAt pS iS)).active = (Leg.read s1a (legPtrAt pS iS)).active ∧
      (Leg.read s3 (legPtrAt pS iS)).market = mk ∧
      (Leg.read s3 (legPtrAt pS iS)).marketId = mid ∧
      (Leg.read s3 (legPtrAt pS iS)).side = (Leg.read s1a (legPtrAt pS iS)).side ∧
      (Leg.read s3 (legPtrAt pS iS)).rawBasis = (Leg.read s1a (legPtrAt pS iS)).rawBasis :=
    ⟨by rw [sbS.legAct, hSLo iS hiS], by rw [sbS.legMkt, hSLo iS hiS, hAmkt],
     by rw [sbS.legMid, hSLo iS hiS, hAmid], by rw [sbS.legSide, hSLo iS hiS],
     by rw [sbS.legRaw, hSLo iS hiS]⟩
  have hL7 : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL) :=
    (bIm.legs1 iL hiL).trans ((hCro iL hiL).trans (bSF.legs1 iL hiL))
  have hS' : Leg.read s' (legPtrAt pS iS) = Leg.read s6 (legPtrAt pS iS) :=
    (hFLo iS hiS).trans (bIm.legs2 iS hiS)
  have hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active := by
    rw [hDLact, hL4, sbL.legAct, hOthA iL hiL]
  have hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk := by
    rw [hDLmkt, hL4, sbL.legMkt, hOthA iL hiL, hMktL1]
  have hL5Mid : (Leg.read s5 (legPtrAt pL iL)).marketId = (Market.read s m).marketId := by
    rw [hDLmid, hL4, sbL.legMid, hOthA iL hiL, hMidL1, hMid0]
  have hS6Act : (Leg.read s6 (legPtrAt pS iS)).active = (Leg.read s1a (legPtrAt pS iS)).active := by
    rw [hCSact, hS5c, hS3.1]
  have hS6Mkt : (Leg.read s6 (legPtrAt pS iS)).market = mk := by rw [hCSmkt, hS5c, hS3.2.1]
  have hS6Mid : (Leg.read s6 (legPtrAt pS iS)).marketId = (Market.read s m).marketId := by
    rw [hCSmid, hS5c, hS3.2.2.1, hMid0]
  have hS6Side : (Leg.read s6 (legPtrAt pS iS)).side = targetSide := by
    rw [hCSside, hS5c, hS3.2.2.2.1]
    rcases hSideS with hF | hT
    · simp only [hF, ↓reduceIte, targetSide]
    · simp only [hT, ite_self, targetSide]
  have hFLslot := slot_contributions_free (mk := mk) hFLc
  have hL1 := svmPfl_single_slot (mk := mk) hiL hOthL
  have hS1 := svmPfl_single_slot (mk := mk) hiS hOthS1a
  have hS1a0 (mk' : Pubkey) := m23_s1a0 (hAsum mk') bClk.legs2
  have hWfS1 (ws : SvmPflWf s pS) : SvmPflWf s1 pS :=
    ⟨fun j hj => (bClk.legs2 j hj).symm ▸ ws.1 j hj,
     fun a b ha hb => by
       rw [bClk.legs2 a ha, bClk.legs2 b hb]
       exact ws.2 a b ha hb⟩
  have hBothSides (ws : SvmPflWf s pS) := by
    have hL1' := hL1.1
    have hS1' := hS1.1
    rw [hFLslot.1, hL7] at hL1'
    rw [hS', (hS1a0 mk).1] at hS1'
    have hL2' := hL1.2.1
    have hS2' := hS1.2.1
    rw [hFLslot.2.1, hL7] at hL2'
    rw [hS', (hS1a0 mk).2.1] at hS2'
    exact m23_raw_sides (s1 := s1a) ((hOthA iL hiL).symm ▸ hActL1)
      ((hOthA iL hiL).symm ▸ hMktL1) ((hOthA iL hiL).symm ▸ hSideL) hAact hAmkt hSideS
      (fun hF => (hAwf (hWfS1 ws)).1 hF)
      (by rw [hL5Act, hOthA iL hiL]) hL5Mkt (by rw [hDLside, hL4Raw, hL4Side, hOthA iL hiL])
      (by rw [hDLraw, hL4Raw, hOthA iL hiL]) ((hOthA iL hiL).symm ▸ hL4Raw ▸ hXferLe')
      hS6Act hS6Mkt hS6Side (by rw [hCSraw, hS5c, hS3.2.2.2.2]) hTarget ⟨hL1', hL2'⟩ ⟨hS1', hS2'⟩
      ((hOthA iL hiL).trans hL0)
  refine ⟨hStAll, ⟨?_, ?_, ?_, fun _ => by
      rw [hmFL, bIm.status, hstC, bSF.status, hstD, b4.status]
      exact sbS.notRes (sbL.notRes (by
        rw [hmA, bClk.status]
        exact hNotRes0)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hResD : ResidualDelta s4a s5 d m := by
      unfold ResidualDelta
      rw [hdD, hpoolD]
    have hResC : ResidualDelta s5c s6 d m := by
      unfold ResidualDelta
      rw [hdC, hpoolC]
    exact bClk.res.trans ((ResidualDelta.of_reads hdA hmA).trans (sbL.res.trans (sbS.res.trans
      (b4.res.trans (hResD.trans (bSF.res.trans (hResC.trans
        (bIm.res.trans (ResidualDelta.of_reads hdFL hmFL)))))))))
  · exact (congrArg Dex.nextMarketId hdFL).trans (bIm.nextId.trans ((congrArg Dex.nextMarketId hdC).trans
      (bSF.nextId.trans ((congrArg Dex.nextMarketId hdD).trans (b4.nextId.trans
      (sbS.nextId.trans (sbL.nextId.trans ((congrArg Dex.nextMarketId hdA).trans bClk.nextId))))))))
  · exact (congrArg Market.marketId hmFL).trans (bIm.mid.trans (hmidC.trans (bSF.mid.trans
      (hmidD.trans (b4.mid.trans (sbS.mid.trans (sbL.mid.trans ((congrArg Market.marketId hmA).trans bClk.mid))))))))
  · intro wp
    exact m23_sell_wf hiL wp hOthL hL0 hL7 hActL1 (hMidL1.trans hMid0) hL5Mid hTarget
      hL4Side hDLside (by omega) hDLlock hFLc hFLwf
  · intro ws
    obtain ⟨_, hWfOth, hWfDist⟩ := hAwf (hWfS1 ws)
    exact m23_buy_wf hOthS1a hS' hAact (hAmid.trans hMid0) hS6Mid hS6Side hTarget hXferPos
      hCSraw hWfOth hWfDist
  · intro j hj
    by_cases he : j = iL
    · subst j
      exact hFLc.elim (fun heq => Or.inr (Or.inr ⟨by rw [heq, hL7, hL5Mkt], by rw [heq, hL7, hL5Mid]⟩))
        (fun ⟨hz, _⟩ => Or.inr (Or.inl (congrArg Leg.active hz)))
    · exact Or.inl (hOthL j hj he)
  · intro j hj
    exact if he : j = iS then he ▸ Or.inr (Or.inr ⟨by rw [hS', hS6Mkt], by rw [hS', hS6Mid]⟩)
      else Or.inl (hOthS j hj he)
  · intro mk' hne
    exact m23_other_mkts hiL hne hOthL hL0 hL7 hL5Mkt hMktL1 hFLc
  · intro mk' hne
    exact m23_other_buy hiS hne hOthS1a hS' (hS1a0 mk') hS6Mkt hAmkt
  · intro _ ws
    have hRL := (congrArg Market.rawBasisLong hmFL).trans (bIm.rawL.trans (hrlC.trans (bSF.rawL.trans
      (hrlD.trans (b4.rawL.trans (sbS.rawL.trans (sbL.rawL.trans
        ((congrArg Market.rawBasisLong hmA).trans bClk.rawL))))))))
    have hBoth := hBothSides ws
    rw [hRL]
    omega
  · intro _ ws
    have hRS := (congrArg Market.rawBasisShort hmFL).trans (bIm.rawS.trans (hrsC.trans (bSF.rawS.trans
      (hrsD.trans (b4.rawS.trans (sbS.rawS.trans (sbL.rawS.trans
        ((congrArg Market.rawBasisShort hmA).trans bClk.rawS))))))))
    have hBoth := hBothSides ws
    rw [hRS]
    omega
  · intro _ _
    have hL := hL1.2.2.1
    have hS := hS1.2.2.1
    rw [hFLslot.2.2.1, hL7, ← hL0] at hL
    rw [hS', (hS1a0 mk).2.2.1] at hS
    have h5c := congrArg UInt64.toNat bSF.actL
    have h4a := congrArg UInt64.toNat (b4.actL.trans (sbS.actL.trans (sbL.actL.trans
      ((congrArg Market.activeLegs hmA).trans bClk.actL))))
    rw [hS5c, hS3.2.2.2.1] at hactC
    exact m23_deltaA hL hS (by
        rw [congrArg Market.activeLegs hmFL, bIm.actL]
        omega)
      hTarget hL5Act hL5Mkt hActL1 hMktL1 hSideL hS6Act hS6Mkt hS6Side hAact hAmkt hSideS
      (hL4Side ▸ hDLside)
  · intro _ _
    have hL := hL1.2.2.2
    have hS := hS1.2.2.2
    rw [hFLslot.2.2.2, hL7, ← hL0] at hL
    rw [hS', (hS1a0 mk).2.2.2] at hS
    have hPnlL := sbL.pnl
    have hPnlS := sbS.pnl
    rw [hOthA iL hiL, hmA, bClk.pnl] at hPnlL
    rw [hSLo iS hiS] at hPnlS
    exact m23_deltaP (s3 := s3) hL hS
      (by rw [congrArg Market.totalPosPnl hmFL, bIm.pnl, hpnlC, bSF.pnl, hpnlD, b4.pnl])
      (by
        rw [hL4, hS5c]
        omega)
      hL5Act hL5Mkt hActL1 hMktL1 hS6Act hS6Mkt hAact hAmkt hDLpnl hCSpnl

end Percolator.Verify.TypedMarketBookTradeCore23

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore23."
