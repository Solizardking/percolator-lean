import Percolator.Verify.AbstractReduceOnlyTradeBase

/-! Compiled `tradeCore` mode-1 forward existence from paying-side IM gates. -/

namespace Percolator.Verify.AbstractReduceOnlyTradeGates

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm
open Percolator.Verify.AbstractReduceOnlyTradeBase

theorem tradeCore_mode1_of_imGates {needRoom : Nat} (hNeed : 256 ≤ needRoom) {d m pL pS args : Ptr}
    (qf : QuadFrame d m pL pS) {s : SvmState} (H : TradeCoreBaseHyps needRoom d m pL pS args s)
    (hImS : ∀ (s5 : SvmState), H.execPrice ≠ 0 → H.execPrice > H.M.markPrice →
      H.freshCtx ≠ 0 → MathSpecs.StackRoom s5 (needRoom - 216) → Below s s5 (QuadWall d m pL pS) →
      Ctx s5 s5 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
        { reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty with
          capital := (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
            UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
        (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) →
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      ∃ s6, requirePortfolioIm pS H.freshCtx s.slot s5 = .ok () s6 ∧
        MemStackOr s5 s6 (fun _ => False))
    (hImL : ∀ (s5 : SvmState), H.execPrice ≠ 0 → H.execPrice < H.M.markPrice →
      H.freshCtx ≠ 0 → MathSpecs.StackRoom s5 (needRoom - 216) → Below s s5 (QuadWall d m pL pS) →
      Ctx s5 s5 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
        { reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty with
          capital := (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
            UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
        (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) →
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      ∃ s6, requirePortfolioIm pL H.freshCtx s.slot s5 = .ok () s6 ∧
        MemStackOr s5 s6 (fun _ => False)) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    all_goals simp [h]
  obtain ⟨sCk, hClk, hCkStep, hCkMem, bClk1, bClk2⟩ :=
    tradeCore_clock_ok s (H.room.mono (by omega)) H.align
  have roomCk : MathSpecs.StackRoom sCk (needRoom - 40) := hCkStep.room_after (H.room.mono (by omega))
  have hFindL_ck := findLegLoop_stackOnly qf.pfL H.M.marketId 0 hCkMem H.findL
  have hFindS_ck := findLegLoop_stackOnly qf.pfS H.M.marketId 0 hCkMem H.findS
  have cLCk := H.cL.stackOnly fL hCkMem
  have cSCk := H.cS.stackOnly fS hCkMem
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  obtain ⟨s2, _, _, hSetL, spSetL, _, _, c2L⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfL H.hiL s.slot false
      (⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩ : Ctx sCk sCk ..)
      (roomCk.mono (by omega)) (Or.inl H.sideL) hRawL H.entryL H.pnlL H.fitsSettleL
  have c2S := quad_transport_other_pfl qf H.hiS H.hiL c2L
    (⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩ : Ctx sCk sCk ..)
  have room2 : MathSpecs.StackRoom s2 (needRoom - 80) := spSetL.room_after (roomCk.mono (by omega))
  obtain ⟨s3, _, _, hSetS, spSetS, _, _, c3S⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfS H.hiS s.slot false c2S
      (room2.mono (by omega)) (Or.inr H.sideS) hRawS H.entryS H.pnlS H.fitsSettleS
  have c3L := quad_transport_other_pfl qf.swap H.hiL H.hiS c3S
    (⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩ : Ctx s2 s2 ..)
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have hW03 : MemStackOr s s3 (QuadWall d m pL pS) :=
    ((MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (op17Wall_quadL qf.pfL H.hiL hWck2_op)).trans_same (op17Wall_quadR qf.pfS H.hiS hW23_op)
  have room3 : MathSpecs.StackRoom s3 (needRoom - 120) := spSetS.room_after (room2.mono (by omega))
  have hCapL : sideCapAndRedU64 H.M.oiLong H.M.rawBasisLong (settledLeg H.HL H.LL H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := H.noAdlL ▸ sideCapAndRedU64_noAdl_ok H.M.oiLong H.LL.rawBasis H.qty s3 H.qtyPos H.leL H.mktL
  have hCapS : sideCapAndRedU64 H.M.oiShort H.M.rawBasisShort (settledLeg H.HS H.LS H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := H.noAdlS ▸ sideCapAndRedU64_noAdl_ok H.M.oiShort H.LS.rawBasis H.qty s3 H.qtyPos H.leS H.mktS
  have hRL_eq : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.LL.rawBasis := rfl
  have hRS_eq : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.LS.rawBasis := rfl
  have hCntS' : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.qty →
      1 ≤ (debitedMkt H.M (settledLeg H.HL H.LL H.M s.slot) H.qty).activeLegs.toNat := by
    intro hEq
    simpa only [debitedMkt, hRL_eq] using H.cntS hEq
  have hSideNeL : (settledLeg H.HL H.LL H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS : (settledLeg H.HS H.LS H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideS, SIDE_SHORT, SIDE_FLAT]
  obtain ⟨s4, hBilat, spBilat, hW34, hBilL, hBilS, c4L, c4S⟩ :=
    bilateralReduceCore_noAdl_exists qf H.hiL H.hiS H.qty s.slot c3L
      (⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩ : Ctx s3 s3 ..)
      (room3.mono (by omega)) hSideNeL hSideNeS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
      H.cntL hCntS' H.fullMmL H.fullImL H.fullMmS H.fullImS H.fitsRedL H.fitsRedS
  have room4 : MathSpecs.StackRoom s4 (needRoom - 200) := spBilat.room_after (room3.mono (by omega))
  have hM3_eq : debitedMkt (debitedMkt (baseRedMkt H.M H.qty)
      (settledLeg H.HL H.LL H.M s.slot) H.qty) (settledLeg H.HS H.LS H.M s.slot) H.qty =
      reducedMkt H.M H.LL H.LS H.qty := by simp only [reducedMkt, debitedMkt, hRL_eq, hRS_eq]
  obtain ⟨hM3_mark, hM3_im, hM3_mm, hM3_or⟩ := reducedMkt_fields H.M H.LL H.LS H.qty
  have hM2_nm (bps : UInt64) : newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
      (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty) bps =
      newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty) (reducedMkt H.M H.LL H.LS H.qty) bps := by
    have p := debitedMkt_preserves (debitedMkt (baseRedMkt H.M H.qty) H.LL H.qty) H.LS H.qty
    rw [show debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty =
      debitedMkt (baseRedMkt H.M H.qty) H.LL H.qty from by simp only [debitedMkt, hRL_eq]]
    unfold newMarginNat effNat marginAdlFloorNat adlDustNat
    simp only [reducedMkt, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2]
  have c4L' : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) :=
    ⟨c4L.rd, c4L.rm.trans hM3_eq, c4L.rh.trans (by simp [reducedHdr, hM3_mm, hM3_im, hM2_nm]),
      c4L.rl.trans (by simp [reducedLeg, hM3_mm, hM3_im, hM2_nm, hM3_or]), MemStackOr.refl _ _⟩
  have c4S' : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) :=
    ⟨c4S.rd, c4S.rm.trans hM3_eq, c4S.rh.trans (by simp [reducedHdr, hM3_eq, hM3_mm, hM3_im]),
      c4S.rl.trans (by simp [reducedLeg, hM3_eq, hM3_mm, hM3_im, hM3_or]), MemStackOr.refl _ _⟩
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 →
      H.execPrice ≠ (reducedMkt H.M H.LL H.LS H.qty).markPrice →
      (reducedMkt H.M H.LL H.LS H.qty).mmBps ≤ (reducedMkt H.M H.LL H.LS H.qty).imBps ∧
      floorMulDiv (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
        ((reducedMkt H.M H.LL H.LS H.qty).imBps - (reducedMkt H.M H.LL H.LS H.qty).mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat ≤
        coreMaxSlipNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
          (reducedMkt H.M H.LL H.LS H.qty).imBps.toNat (reducedMkt H.M H.LL H.LS H.qty).mmBps.toNat := fun hA h0 hNe =>
    hM3_mark ▸ hM3_im ▸ hM3_mm ▸ H.clampOk (beq_iff_eq.mp hA) h0 (hM3_mark ▸ hNe)
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S' c4L'
      (room4.mono (by omega)) hClamp' (hM3_mark ▸ H.sprBound)
      (fun h0 hgt => by
        rw [hM3_mark] at hgt ⊢
        exact H.payS h0 hgt)
      (fun h0 hgt => by
        rw [hM3_mark] at hgt ⊢
        exact H.recvL h0 hgt)
      (fun h0 hlt => by
        rw [hM3_mark] at hlt ⊢
        exact H.payL h0 hlt)
      (fun h0 hlt => by
        rw [hM3_mark] at hlt ⊢
        exact H.recvS h0 hlt)
  have hW05 := (hW03.trans_same hW34).trans_same (MemStackOr.weaken (fun _ => wall_swap) hW45)
  have hBel05 : Below s s5 (QuadWall d m pL pS) := by
    have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
    have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
    have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3.mono (by omega)) hBilat
    have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
    exact ((((Below.weaken (fun _ h => h.elim) ⟨bClk1, bClk2⟩).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hOtherL5 (j : UInt64) (hj : j.toNat < 8) (hneJ : j ≠ H.slotL) :
      Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    (hSprL j hj).trans ((hBilL j hj hneJ).trans ((foreign_leg qf.swap H.hiS hj hW23_op).trans
      ((Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L).trans
        (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h))))
  have hOtherS5 (j : UInt64) (hj : j.toNat < 8) (hneJ : j ≠ H.slotS) :
      Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    (hSprS j hj).trans ((hBilS j hj hneJ).trans ((Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S).trans
      ((foreign_leg qf H.hiL hj hWck2_op).trans
        (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h))))
  have room5 : MathSpecs.StackRoom s5 (needRoom - 216) := spSpr.room_after (room4.mono (by omega))
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true then
        if H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = reducedMkt H.M H.LL H.LS H.qty ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot := by
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hM3_mark ▸ bne_iff_ne.mp hmb
      have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · have hGt' : H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        simp only [hGt, ↓reduceIte]
        obtain ⟨s6, hReq, hM6, hm6, hs6, hl6⟩ := tradeCore_paying_im_step fS fL c5S c5L
          (hImS s5 h0 hGt' (H.freshNz h0 hne) room5 hBel05
            (by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using c5S) hOtherS5)
        exact ⟨s6, hReq, hM6, hm6,
          by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using hl6,
          by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using hs6⟩
      · have hLt' : H.execPrice < H.M.markPrice := by
          have := UInt64.le_iff_toNat_le.mp (hM3_mark ▸ UInt64.not_lt.mp hGt)
          have hneN : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have hNotGt' : ¬ H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        simp only [hGt, ↓reduceIte]
        obtain ⟨s6, hReq, hM6, hm6, hl6, hs6⟩ := tradeCore_paying_im_step fL fS c5L c5S
          (hImL s5 h0 hLt' (H.freshNz h0 hne) room5 hBel05
            (by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using c5L) hOtherL5)
        exact ⟨s6, hReq, hM6, hm6,
          by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using hl6,
          by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using hs6⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s5, rfl, MemStackOr.refl s5 _, c5S.rm, c5L.rl, c5S.rl⟩
  obtain ⟨s6, hImRun, hM56, hM6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  obtain ⟨wL7, zL7, kL7, _, _, _, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  obtain ⟨wS8, zS8, kS8, _, _, _, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hL7_pfl := freeLeg_inSpan_pfl qf.pfL H.hiL wL7
  have hS8_pfl := freeLeg_inSpan_pfl qf.pfS H.hiS wS8
  have hW08 : MemStackOr s s8 (QuadWall d m pL pS) :=
    ((hW05.trans_same (MemStackOr.weaken (fun _ h => h.elim) hM56)).trans_same
      (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) hL7_pfl)).trans_same
      (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr h))) hS8_pfl)
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_memStackOr fS.vl hL7_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint qf.disjLS (legPtrAt_inSpan_pfl qf.pfS H.hiS hx) h
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_memStackOr fL.vl hS8_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (legPtrAt_inSpan_pfl qf.pfL H.hiL hx) h
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      simpa [TradeArgs.get_mktKey, loadU64, rawLoadU64, TradeArgs.mktKeyOff, u64_add_0] using hMk)
      (bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
        simpa [TradeArgs.get_mode, loadU8, rawLoadU8] using hMd)
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
        simpa [TradeArgs.get_allowWideClose, loadU8, rawLoadU8] using hAw)
      (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
        simpa [TradeArgs.get_qty, loadU64, rawLoadU64] using hQy)
      (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
        simpa [TradeArgs.get_execPrice, loadU64, rawLoadU64] using hPx)
      (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
        simpa [TradeArgs.get_freshCtx, loadU64, rawLoadU64] using hFc)
      (bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm)
      (bind_step hClk (bind_step (fieldRun Market.marketId cLCk.rm) ?_)))))))))
    simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ((1 : UInt8) == 1) = true from rfl]
    refine bind_step (guard hStOk) (bind_step hFindL_ck (bind_step hFindS_ck
      (bind_step (guard (by simp [UInt64.lt_iff_toNat_lt, H.hiL, H.hiS, c_max]))
      (bind_step (reqMkt_ok cLCk H.mktKeyL H.mktKeyValid hCkMem)
      (bind_step (reqMkt_ok cSCk H.mktKeyS H.mktKeyValid hCkMem)
      (bind_step (fieldRun Leg.side cLCk.rl) (bind_step (fieldRun Leg.side cSCk.rl)
      (bind_step (guard (by
        rw [H.sideL, H.sideS]
        rfl)) (bind_step hSetL (bind_step hSetS
      (bind_step (fieldRun Market.oiLong c3L.rm) (bind_step (fieldRun Market.oiShort c3L.rm)
      (bind_step (fieldRun Leg.rawBasis c3L.rl) (bind_step (fieldRun Leg.rawBasis c3S.rl)
      (bind_step (fieldRun Market.rawBasisLong c3L.rm) (bind_step (fieldRun Market.rawBasisShort c3L.rm)
      (bind_step hCapL (bind_step hCapS (bind_step hBilat (bind_step hSpr
      (bind_step (fieldRun Market.markPrice c5S.rm) ?_)))))))))))))))))))))
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      all_goals simp only [hGt, ↓reduceIte] at hImRun ⊢
      all_goals exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  have hPostL := freeLeg_post_read hL6 zL7 kL7 H.actL H.pnlL H.leL
  have hPostS := freeLeg_post_read (hS7_eq.trans hS6) zS8 kS8 H.actS H.pnlS H.leS
  refine ⟨s8, hRunCore, hW08, hM8.trans (hM7.trans hM6),
    fun h => hL8_eq ▸ hPostL.1 h, fun h => hL8_eq ▸ hPostL.2 h, hPostS.1, hPostS.2⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyTradeGates."

end Percolator.Verify.AbstractReduceOnlyTradeGates
