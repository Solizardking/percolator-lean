import Percolator.Verify.TypedMarketBookTradeCore0Aux

/-!
# `tradeCore` Mode 0 (`open_book`) Complete Proof (Issue #146)

Composes `findOrAlloc_book_quad`, `settle_book_quad`, `open_fee_book`, and `open_tail_book`
into `open_book : StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s'`.
-/

namespace Percolator.Verify.TypedMarketBookTradeCore0

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedMarketSumsTransport TypedMarketSumsT1
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules TypedKernelInvPfl
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookTwoPfl TypedMarketBookT2Aux TypedMarketBookTradeRules
open TypedMarketBookTradeCore1 TypedMarketBookTradeCore0Aux
open TypedMarketBookTradeCoreOpen (findOrAlloc_book_quad settle_book_quad peel_ca64 open_fee_cont open_tail_book)

/-- Mode 0 (`open`) of `tradeCore` preserves `TwoPflBookRel` and stack room. -/
theorem open_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hK : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s' := by
  unfold tradeCore at h
  obtain ⟨key, hkeyR, h⟩ := SvmPeel.bind_pureM_ok h
  have hKeyEq : key = s.readU64 (args + TradeArgs.mktKeyOff) := ((loadU64_ok_iff ..).mp hkeyR).1
  subst hKeyEq
  obtain ⟨mode, hmodeR, h⟩ := SvmPeel.bind_pureM_ok h
  have hModeEq : mode = 0 := ((loadU8_ok_iff ..).mp hmodeR).1.trans hm
  subst hModeEq
  obtain ⟨allowWide, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨qty, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨execPrice, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨freshCtx, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hQtyReq, h⟩ := SvmPeel.bind_require_ok h
  have hQtyPos : 0 < qty.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyReq)
  obtain ⟨st, hstR, h⟩ := SvmPeel.bind_pureM_ok h
  have hStEq : (Market.read s m).status = st := ((loadU8_ok_iff ..).mp hstR).1.symm
  obtain ⟨s1, _, _, fClk, stClk, h⟩ := step_clock (room.mono (by decide)) h
  have bClk := BookReadPres.of_stack qf (fClk.to_memStackOr room.2)
  have hK1 := hK.of_stack (fClk.to_memStackOr room.2)
  have r1 := stClk.room_after (need := 1016) room
  obtain ⟨mid, hmidR, h⟩ := SvmPeel.bind_pureM_ok h
  have hMid1 : (Market.read s1 m).marketId = mid := ((loadU64_ok_iff ..).mp hmidR).1.symm
  simp only [beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨hActReq, h⟩ := SvmPeel.bind_require_ok h
  have hNotRes0 : (Market.read s m).status ≠ STATUS_RESOLVED := by
    rw [hStEq, beq_iff_eq.mp hActReq]
    decide
  replace h := oracle_rule h
  obtain ⟨iL, s2, hAL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiL, stAL, hK2, hdAL, hmAL, hALo, hALoth, hActL2, hMidL2, hMktL2, hSumL2, hWfL2⟩ :=
    findOrAlloc_book_quad qf r1.2 hK1 hAL
  have r2 := stAL.room_after (need := 1016) r1
  obtain ⟨iS, s3, hAS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, stAS, _, hdAS, hmAS, hASo, hASoth, hActS3, hMidS3, hMktS3, hSumS3, hWfS3⟩ :=
    findOrAlloc_book_quad qf.swap r2.2 hK2.swap hAS
  have r3 := stAS.room_after (need := 1016) r2
  obtain ⟨sL, hsLR, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨sS, hsSR, h⟩ := SvmPeel.bind_pureM_ok h
  have hSideL3 : (Leg.read s3 (legPtrAt pL iL)).side = sL := ((loadU8_ok_iff ..).mp hsLR).1.symm
  have hSideS3 : (Leg.read s3 (legPtrAt pS iS)).side = sS := ((loadU8_ok_iff ..).mp hsSR).1.symm
  obtain ⟨hReqSL, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hReqSS, h⟩ := SvmPeel.bind_require_ok h
  have hSideLOr : sL = SIDE_FLAT ∨ sL = SIDE_LONG := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hReqSL
  have hSideSOr : sS = SIDE_FLAT ∨ sS = SIDE_SHORT := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hReqSS
  obtain ⟨_, s4, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSL, sbL, hSLo⟩ := settle_book_quad qf hiL (r3.mono (by decide)) hSetL
  have r4 := stSL.room_after (need := 960) r3
  obtain ⟨_, s5, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSS, sbS, hSSo⟩ := settle_book_quad qf.swap hiS (r4.mono (by decide)) hSetS
  have r5 := stSS.room_after (need := 904) r4
  obtain ⟨_, s6, hSp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSp, bSp⟩ := BookReadPres.of_spread qf (r5.mono (by decide)) hSp
  have r6 := stSp.room_after (need := 888) r5
  obtain ⟨oiL, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨oiS, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rL, hrLR, h⟩ := SvmPeel.bind_pureM_ok h
  have hrLEq : (Market.read s6 m).rawBasisLong = rL := ((loadU64_ok_iff ..).mp hrLR).1.symm
  obtain ⟨rS, hrSR, h⟩ := SvmPeel.bind_pureM_ok h
  have hrSEq : (Market.read s6 m).rawBasisShort = rS := ((loadU64_ok_iff ..).mp hrSR).1.symm
  obtain ⟨maxOi, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨oiL', _, h⟩ := peel_ca64 h
  obtain ⟨oiS', _, h⟩ := peel_ca64 h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨markP, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨openNot, s6c, hNot, h⟩ := (bind_ok_iff ..).mp h
  have hNotOk := (mulDiv64Ceil_step (r6.mono (by decide)) hNot).2.2
  have hNotSt : StackStep s6 s6c 8 := hNotOk.1
  have bNot := BookReadPres.of_stack qf hNotOk.2.1
  have r6c := hNotSt.room_after (need := 880) r6
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rawAddL, s6d, hPA1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hPosL, stPA1, memPA1⟩ := postAdlRawAddU64_pos (r6c.mono (by decide)) hQtyPos hPA1
  have bPA1 := BookReadPres.of_stack qf memPA1
  have r6d := stPA1.room_after (need := 872) r6c
  obtain ⟨rawAddS, s6e, hPA2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hPosS, stPA2, memPA2⟩ := postAdlRawAddU64_pos (r6d.mono (by decide)) hQtyPos hPA2
  have bPA2 := BookReadPres.of_stack qf memPA2
  have r6e := stPA2.room_after (need := 864) r6d
  obtain ⟨rL', hrLNat, h⟩ := peel_ca64 h
  obtain ⟨rS', hrSNat, h⟩ := peel_ca64 h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨adlL', s6h, hA1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fA1, stA1, _⟩ := deriveAdl_frame (Nat.le_trans (by decide) r6e.1) r6e.2 hA1
  have bA1 := BookReadPres.of_stack qf (fA1.to_memStackOr r6e.2)
  have r6h := stA1.room_after (need := 856) r6e
  obtain ⟨adlS', s6i, hA2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fA2, stA2, _⟩ := deriveAdl_frame (Nat.le_trans (by decide) r6h.1) r6h.2 hA2
  have bA2 := BookReadPres.of_stack qf (fA2.to_memStackOr r6h.2)
  have r6i := stA2.room_after (need := 848) r6h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨newRawL, _, h⟩ := peel_ca64 h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨newRawS, _, h⟩ := peel_ca64 h
  obtain ⟨_, s6l, hCC1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fC1, stC1⟩ := closeCap_frame (Nat.le_trans (by decide) r6i.1) r6i.2 hCC1
  have bC1 := BookReadPres.of_stack qf (fC1.to_memStackOr r6i.2)
  have r6l := stC1.room_after (need := 840) r6i
  obtain ⟨_, s6m, hCC2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fC2, stC2⟩ := closeCap_frame (Nat.le_trans (by decide) r6l.1) r6l.2 hCC2
  have bC2 := BookReadPres.of_stack qf (fC2.to_memStackOr r6l.2)
  have r6m := stC2.room_after (need := 832) r6l
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨bps, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨fee, s6n, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  have hr6m1 := r6m.1
  obtain ⟨fFeeC, stFeeC⟩ := marginReq_rule (by omega) r6m.2 hFeeC
  have bFeeC := BookReadPres.of_stack qf (fFeeC.to_memStackOr r6m.2)
  have r6n := stFeeC.room_after (need := 816) r6m
  obtain ⟨s7, stFee, bFee, hTail⟩ := open_fee_cont qf r6n.2 h
  have r7 := (stFee.room_after (need := 816) r6n).mono (by decide : 720 ≤ 816)
  have bMid := (((((((bSp.trans bNot).trans bPA1).trans bPA2).trans bA1).trans bA2).trans bC1).trans bC2).trans
    (bFeeC.trans bFee)
  have hMktL5 : (Leg.read s5 (legPtrAt pL iL)).market = mk := by
    rw [hSSo iL hiL, sbL.legMkt, hASo iL hiL, hMktL2]
  have hMktS5 : (Leg.read s5 (legPtrAt pS iS)).market = mk := by
    rw [sbS.legMkt, hSLo iS hiS, hMktS3]
  have hSideL5 : (Leg.read s5 (legPtrAt pL iL)).side = sL := by
    rw [hSSo iL hiL, sbL.legSide, hSideL3]
  have hSideS5 : (Leg.read s5 (legPtrAt pS iS)).side = sS := by
    rw [sbS.legSide, hSLo iS hiS, hSideS3]
  obtain ⟨stT, hdT, hmidT, hstT, hpoolT, hpnlT, hrlT, hrsT, hactT, hothL, hothS,
      hLAct, hLMkt, hLMid, hLSide, hLRaw, hLPnl, hSAct, hSMkt, hSMid, hSSide, hSRaw, hSPnl⟩ :=
    open_tail_book qf hiL hiS r7
      (by
        rw [bMid.rawL, ← bSp.rawL, hrLEq]
        exact hrLNat)
      (by
        rw [bMid.rawS, ← bSp.rawS, hrSEq]
        exact hrSNat)
      (by rw [bMid.legs1 iL hiL, hMktL5])
      (by
        rw [bMid.legs1 iL hiL, hSideL5]
        exact hSideLOr)
      (by rw [bMid.legs2 iS hiS, hMktS5])
      (by
        rw [bMid.legs2 iS hiS, hSideS5]
        exact hSideSOr) hTail
  have hStAll : StackStep s s' 1056 :=
    ((((((((((((stClk.trans stAL).trans stAS).trans stSL).trans stSS).trans stSp).trans hNotSt).trans stPA1).trans
      stPA2).trans stA1).trans stA2).trans stC1).trans stC2).trans ((stFeeC.trans stFee).trans stT)
    |>.mono (by decide)
  have hActL5 : (Leg.read s5 (legPtrAt pL iL)).active ≠ 0 :=
    (hSSo iL hiL).symm ▸ sbL.legAct.symm ▸ (hASo iL hiL).symm ▸ hActL2
  have hActS5 : (Leg.read s5 (legPtrAt pS iS)).active ≠ 0 :=
    sbS.legAct.symm ▸ (hSLo iS hiS).symm ▸ hActS3
  have hMidL5 : (Leg.read s5 (legPtrAt pL iL)).marketId = (Market.read s m).marketId := by
    rw [hSSo iL hiL, sbL.legMid, hASo iL hiL, hMidL2, ← hMid1, bClk.mid]
  have hMidS5 : (Leg.read s5 (legPtrAt pS iS)).marketId = (Market.read s m).marketId := by
    rw [sbS.legMid, hSLo iS hiS, hMidS3, ← hMid1, bClk.mid]
  have hOthL3 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iL) :
      Leg.read s' (legPtrAt pL j) = Leg.read s2 (legPtrAt pL j) :=
    (hothL j hj hne).trans ((bMid.legs1 j hj).trans ((hSSo j hj).trans ((sbL.otherLeg j hj hne).trans (hASo j hj))))
  have hOthS3 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iS) :
      Leg.read s' (legPtrAt pS j) = Leg.read s3 (legPtrAt pS j) :=
    (hothS j hj hne).trans ((bMid.legs2 j hj).trans ((sbS.otherLeg j hj hne).trans (hSLo j hj)))
  have hSL_s' : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL) := bMid.legs1 iL hiL
  have hSS_s' : Leg.read s7 (legPtrAt pS iS) = Leg.read s5 (legPtrAt pS iS) := bMid.legs2 iS hiS
  have hLAct' : (Leg.read s' (legPtrAt pL iL)).active ≠ 0 := hLAct.symm ▸ hSL_s'.symm ▸ hActL5
  have hSAct' : (Leg.read s' (legPtrAt pS iS)).active ≠ 0 := hSAct.symm ▸ hSS_s'.symm ▸ hActS5
  have hLMid' : (Leg.read s' (legPtrAt pL iL)).marketId = (Market.read s m).marketId := by
    rw [hLMid, hSL_s', hMidL5]
  have hSMid' : (Leg.read s' (legPtrAt pS iS)).marketId = (Market.read s m).marketId := by
    rw [hSMid, hSS_s', hMidS5]
  have wpTo1 (wp : SvmPflWf s pL) : SvmPflWf s1 pL :=
    ⟨fun j hj => (bClk.legs1 j hj).symm ▸ wp.1 j hj, fun a b ha hb => by
      rw [bClk.legs1 a ha, bClk.legs1 b hb]
      exact wp.2 a b ha hb⟩
  have wsTo2 (ws : SvmPflWf s pS) : SvmPflWf s2 pS :=
    ⟨fun j hj => (hALo j hj).symm ▸ (bClk.legs2 j hj).symm ▸ ws.1 j hj, fun a b ha hb => by
      rw [hALo a ha, hALo b hb, bClk.legs2 a ha, bClk.legs2 b hb]
      exact ws.2 a b ha hb⟩
  have hRawL2 : (Leg.read s5 (legPtrAt pL iL)).rawBasis = (Leg.read s2 (legPtrAt pL iL)).rawBasis := by
    rw [hSSo iL hiL, sbL.legRaw, hASo iL hiL]
  have hSideL2 : (Leg.read s2 (legPtrAt pL iL)).side = sL := by rw [← hASo iL hiL, hSideL3]
  have hRawS3 : (Leg.read s5 (legPtrAt pS iS)).rawBasis = (Leg.read s3 (legPtrAt pS iS)).rawBasis := by
    rw [sbS.legRaw, hSLo iS hiS]
  have hL0 := hSumL2 mk
  have hL00 := svmPfl_eq_of_legs (mk := mk) bClk.legs1
  have hS0 := hSumS3 mk
  have hS00 := svmPfl_eq_of_legs (mk := mk) (fun j hj => (hALo j hj).trans (bClk.legs2 j hj))
  have hL1 := svmPfl_single_slot (mk := mk) hiL hOthL3
  have hS1 := svmPfl_single_slot (mk := mk) hiS hOthS3
  refine ⟨hStAll, ⟨?_, ?_, ?_, fun hnr => by
      rw [hstT, bMid.status]
      exact sbS.notRes (sbL.notRes (by
        rw [hmAS, hmAL, bClk.status]
        exact hNotRes0)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have r03 : ResidualDelta s s3 d m :=
      bClk.res.trans (ResidualDelta.of_reads (hdAS.trans hdAL) (hmAS.trans hmAL))
    exact ((r03.trans sbL.res).trans sbS.res).trans (bMid.res.trans (by
      unfold ResidualDelta
      rw [hdT, hpoolT]))
  · rw [congrArg Dex.nextMarketId hdT, bMid.nextId, sbS.nextId, sbL.nextId, congrArg Dex.nextMarketId hdAS,
      congrArg Dex.nextMarketId hdAL, bClk.nextId]
  · rw [hmidT, bMid.mid, sbS.mid, sbL.mid, congrArg Market.marketId hmAS, congrArg Market.marketId hmAL, bClk.mid]
  · intro wp
    obtain ⟨_, hOthWf, hDist2⟩ := hWfL2 (wpTo1 wp)
    exact open_wf_slot hOthL3 hActL2 (hMidL2.trans (hMid1.symm.trans bClk.mid)) hLMid'
      (fun _ => Or.inl ⟨Or.inl hLSide, by
        rw [hLRaw]
        omega⟩) hOthWf hDist2
  · intro ws
    obtain ⟨_, hOthWf, hDist3⟩ := hWfS3 (wsTo2 ws)
    exact open_wf_slot hOthS3 hActS3 (hMidS3.trans (hMid1.symm.trans bClk.mid)) hSMid'
      (fun _ => Or.inl ⟨Or.inr hSSide, by
        rw [hSRaw]
        omega⟩) hOthWf hDist3
  · intro j hj
    by_cases he : j = iL
    · subst j
      exact Or.inr (Or.inr ⟨hLMkt, hLMid'⟩)
    · exact Or.inl ((hOthL3 j hj he).trans ((hALoth j hj he).trans (bClk.legs1 j hj)))
  · intro j hj
    by_cases he : j = iS
    · subst j
      exact Or.inr (Or.inr ⟨hSMkt, hSMid'⟩)
    · exact Or.inl ((hOthS3 j hj he).trans ((hASoth j hj he).trans ((hALo j hj).trans (bClk.legs2 j hj))))
  · intro mk' hne
    have h1 := svmPfl_single_slot (mk := mk') hiL hOthL3
    have h2 := hSumL2 mk'
    have h3 := svmPfl_eq_of_legs (mk := mk') bClk.legs1
    simp only [slotLong, slotShort, slotActive, slotPosPnl, hLMkt, hMktL2, Ne.symm hne,
      and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
    exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.1.trans (h2.2.1.trans h3.2.1),
      h1.2.2.1.trans (h2.2.2.1.trans h3.2.2.1), h1.2.2.2.trans (h2.2.2.2.trans h3.2.2.2)⟩
  · intro mk' hne
    have h1 := svmPfl_single_slot (mk := mk') hiS hOthS3
    have h2 := hSumS3 mk'
    have h3 := svmPfl_eq_of_legs (mk := mk') (fun j hj => (hALo j hj).trans (bClk.legs2 j hj))
    simp only [slotLong, slotShort, slotActive, slotPosPnl, hSMkt, hMktS3, Ne.symm hne,
      and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
    exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.1.trans (h2.2.1.trans h3.2.1),
      h1.2.2.1.trans (h2.2.2.1.trans h3.2.2.1), h1.2.2.2.trans (h2.2.2.2.trans h3.2.2.2)⟩
  · intro wp _
    exact open_deltaL (sL := 0) (sS := 0) hL1.1 hS1.1 (hL0.1.trans hL00.1) (hS0.1.trans hS00.1)
      (by rw [hrlT, bMid.rawL, sbS.rawL, sbL.rawL, congrArg Market.rawBasisLong hmAS,
        congrArg Market.rawBasisLong hmAL, bClk.rawL])
      (hWfL2 (wpTo1 wp)).1 hLAct' hLMkt hLSide hLRaw hSL_s' hRawL2 hActL2 hMktL2 hSideL2
      hSAct' hSMkt hSSide hActS3 hMktS3 hSideS3 hSideLOr hSideSOr
  · intro _ ws
    exact open_deltaS hL1.2.1 hS1.2.1 (hL0.2.1.trans hL00.2.1) (hS0.2.1.trans hS00.2.1)
      (by rw [hrsT, bMid.rawS, sbS.rawS, sbL.rawS, congrArg Market.rawBasisShort hmAS,
        congrArg Market.rawBasisShort hmAL, bClk.rawS])
      (hWfS3 (wsTo2 ws)).1 hLAct' hLMkt hLSide hActL2 hMktL2 hSideL2
      hSAct' hSMkt hSSide hSRaw hSS_s' hRawS3 hActS3 hMktS3 hSideS3 hSideLOr hSideSOr
  · intro _ _
    exact open_deltaA hL1.2.2.1 hS1.2.2.1 (hL0.2.2.1.trans hL00.2.2.1) (hS0.2.2.1.trans hS00.2.2.1)
      (by rw [hactT, hSL_s', hSS_s', hSideL5, hSideS5, bMid.actL, sbS.actL, sbL.actL,
        congrArg Market.activeLegs hmAS, congrArg Market.activeLegs hmAL, bClk.actL])
      hLAct' hLMkt hLSide hActL2 hMktL2 hSideL2 hSAct' hSMkt hSSide hActS3 hMktS3 hSideS3
      hSideLOr hSideSOr
  · intro _ _
    have hPnlL := sbL.pnl
    have hPnlS := sbS.pnl
    rw [hASo iL hiL, congrArg Market.totalPosPnl hmAS, congrArg Market.totalPosPnl hmAL, bClk.pnl] at hPnlL
    rw [hSLo iS hiS] at hPnlS
    exact open_deltaP hL1.2.2.2 hS1.2.2.2 (hL0.2.2.2.trans hL00.2.2.2) (hS0.2.2.2.trans hS00.2.2.2)
      (hpnlT.trans bMid.pnl) hPnlL hPnlS hLAct' hLMkt (by rw [hLPnl, hSL_s', hSSo iL hiL])
      hActL2 hMktL2 hSAct' hSMkt (by rw [hSPnl, hSS_s']) hActS3 hMktS3

#print axioms open_book

end Percolator.Verify.TypedMarketBookTradeCore0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore0."
