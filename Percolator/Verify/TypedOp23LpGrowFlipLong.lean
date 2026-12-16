import Percolator.Verify.TypedOp23LpGrowFlipMid

/-!
**Deliverable 1c-Long (Case C: `tradeNettedCore` `mode = 4` Atomic LP Flip, Taker closes Long)**:
Post-ADL (`0 < oi ≤ rawBasis`), multi-leg, arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`),
where Taker holds Long (`closeS ≥ qty`) and LP holds a smaller Short (`0 < closeB < qty`).
Step 1 (`tradeCore` `mode = 1`, `cBoth = closeB`) closes LP Short to flat/unallocated and Step 2
(`tradeCore` `mode = 2`, `rem1 = qty - closeB`) opens LP Long from flat/unallocated.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipLong

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledStep Percolator.Verify.TypedOp23SettledTradeCore
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23SettledCoreSpMeta
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowTradeCore Percolator.Verify.TypedOp23LpGrowNetAux
open Percolator.Verify.TypedOp23LpGrowFlipAux Percolator.Verify.TypedOp23LpGrowFlipHyps
open Percolator.Verify.TypedOp23LpGrowFlipMid

/-- **Deliverable 1c-Long (Case C: Atomic LP Flip in `tradeNettedCore` `mode = 4`)**:
    Taker closes Long while LP holds a smaller Short (`0 < closeB < qty ≤ closeS`), so
    Step 1 (`mode = 1`) closes LP Short to flat/unalloc and Step 2 (`mode = 2`) opens LP Long! -/
theorem tradeNettedCore_lpFlip_closeLong_exists {d m pTaker pLp args : Ptr}
    (qf : QuadFrame d m pTaker pLp) {s : SvmState} (H : LpFlipCloseLongHyps d m pTaker pLp args s) :
    ∃ sMid sPost, tradeNettedCore d m pLp pTaker args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pTaker pLp) ∧ Below s sPost (QuadWall d m pTaker pLp) ∧
      StackStep s sPost 1760 ∧ SpMeta s sPost ∧
      LpFlipTradeOutcome 2 d m pTaker pLp (readPubkey s H.mktKey)
        (sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis)
        (H.qty - sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis) H.execPrice s.slot
        H.D H.M H.HTaker H.HLp H.LTaker H.LLp H.slotTaker H.slotLp H.slotLp2 sMid sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
        Leg.read sPost (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp → j ≠ H.slotLp2 →
        Leg.read sPost (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) := by
  let cBoth := sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis
  let capL := sideCapVal H.M.oiLong H.M.rawBasisLong H.LTaker.rawBasis
  let rem1 := H.qty - cBoth
  have hQtyPos : 0 < H.qty.toNat := Nat.lt_trans H.cBothPos (UInt64.lt_iff_toNat_lt.mp H.cBothLtQty)
  have hRedLp := sideRedVal_props H.oiSPos H.adlS H.mktLp H.cBothPos (UInt64.le_refl _)
  have hRawLp : 0 < H.LLp.rawBasis.toNat :=
    Nat.lt_of_lt_of_le hRedLp.1 (UInt64.le_iff_toNat_le.mp hRedLp.2.1)
  have hRedTk := sideRedVal_props H.oiLPos H.adlL H.mktTaker hQtyPos H.qtyLeCapTaker
  have hRawTk : 0 < H.LTaker.rawBasis.toNat :=
    Nat.lt_of_lt_of_le hRedTk.1 (UInt64.le_iff_toNat_le.mp hRedTk.2.1)
  have hShortNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiLp H.cLp SIDE_SHORT
    H.findLp H.sideLp hRawLp H.oiSPos H.adlS H.mktLp (H.room.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hCapB
  have roomA : StackRoom sA 1752 := spA.room_after H.room
  have hFindTkA := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    mA x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findTaker
  have cTkA := H.cTaker.stackOnly (qf.pfL.leg H.hiTaker) mA
  obtain ⟨sB, hCapS, spB, mB, bB, hSlB, hAlB⟩ := legCloseCapU64_adl_ok H.hiTaker
    ⟨cTkA.rd, cTkA.rm, cTkA.rh, cTkA.rl, MemStackOr.refl _ _⟩ SIDE_LONG hFindTkA H.sideTaker hRawTk
    H.oiLPos H.adlL H.mktTaker (roomA.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte] at hCapS
  have roomB : StackRoom sB 1744 := spB.room_after roomA
  have sp0B : StackStep s sB 16 := spA.trans spB
  have m0B : MemStackOr s sB (fun _ => False) := mA.trans_same mB
  have b0B : Below s sB (fun _ => False) := bA.trans bB
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have hAlloc := fwd_stackAlloc TradeArgs.size sB (by
    rw [h40_al]
    exact roomB.mono (by decide))
  rw [h40_al] at hAlloc
  let subArgs := sB.stackSp - 40
  let s1 := { sB with stackSp := subArgs }
  have hSpNat : subArgs.toNat = sB.stackSp.toNat - 40 := by
    have := roomB.1
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ sB.stackSp.toNat
      omega))]
    rfl
  have hFit : subArgs.toNat + 40 ≤ sB.stackSp.toNat := by
    have := roomB.1
    omega
  obtain ⟨s2, s3, s4, s5, s6a, s7, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6,
      hM17, hB17, hSp7, hSl7, hMk7, hMd7, hAw7, hQy7, hPx7, hFc7⟩ :=
    writeSubArgs_mode1_ok (s := s1) (subArgs := subArgs) (mktKey := H.mktKey)
      (execPrice := H.execPrice) (freshCtx := H.freshCtx) (cBoth := cBoth)
      (allowWide := H.allowWide) hFit roomB.2
  have hSp7n : s7.stackSp.toNat = sB.stackSp.toNat - 40 := (congrArg UInt64.toNat hSp7).trans hSpNat
  have hM07 : MemStackOr s s7 (fun _ => False) := m0B.trans_same hM17
  have hBel07 : Below s s7 (fun _ => False) :=
    b0B.trans ⟨fun x hx => hB17 x (fun h => hx (h.elim Or.inl Or.inr)), by omega⟩
  have hSl07 : s7.slot = s.slot := hSl7.trans (hSlB.trans hSlA)
  have hAl07 : s7.stackSp.toNat % 8 = 0 := by
    have := hAlB.trans (hAlA.trans H.align)
    have := roomB.1
    omega
  have hRoom7 : StackRoom s7 1704 := ⟨by
    have := roomB.1
    omega, by
    have := roomB.2
    omega⟩
  obtain ⟨H1, h1D, h1M, h1HL, h1HS, h1LL, h1LS, h1sL, h1sS, h1Q, h1P⟩ :=
    H.step1 s7 subArgs hM07 hBel07 hSl07 hAl07 (hRoom7.mono (by decide))
      hMd7 hAw7 hMk7 hQy7 hPx7 hFc7
  obtain ⟨sMid, hRun1, hW1, hB1, hSp1, hOut1, hOthTk1, hOthLp1⟩ :=
    tradeCore_mode1_settled_exists qf H1
  rw [h1D, h1M, h1HL, h1HS, h1LL, h1LS, h1sL, h1sS, h1Q, h1P, hSl07] at hOut1
  rw [h1sL] at hOthTk1
  rw [h1sS] at hOthLp1
  have hMeta1 : SpMeta s7 sMid := tradeCore_mode1_spMeta hMd7 hRun1
  have hW0M : MemStackOr s sMid (QuadWall d m pTaker pLp) :=
    (MemStackOr.weaken (fun _ h => h.elim) hM07).trans_same hW1
  have hB0M : Below s sMid (QuadWall d m pTaker pLp) :=
    (Below.weaken (fun _ h => h.elim) hBel07).trans hB1
  have hRoomM : StackRoom sMid 1016 := hSp1.room_after hRoom7
  have hOthTkM : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
      Leg.read sMid (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j) := fun j hj hne =>
    (hOthTk1 j hj hne).trans (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hM07 fun _ _ h => h)
  have hOthLpM : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j) := fun j hj hne =>
    (hOthLp1 j hj hne).trans (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hM07 fun _ _ h => h)
  have hRedTk1Lt := red_lt_raw_of_lt_cap H.oiLPos H.adlL H.cBothPos
    (UInt64.lt_of_lt_of_le H.cBothLtQty H.qtyLeCapTaker)
  have hTkMidF := flip_taker_mid_leg (H := H.HTaker) (M_set := H.M)
    (M_mid := postTradeMkt H.M H.HTaker H.HLp H.LTaker H.LLp cBoth) (curSlot := s.slot)
    H.actTaker H.midTaker H.sideTaker hRedTk1Lt
  have hLegTkM : Leg.read sMid (legPtrAt pTaker H.slotTaker) =
      postCloseLeg (settleFullH H.M H.HTaker H.LTaker) (settleFullL H.M H.HTaker H.LTaker s.slot)
        (postTradeMkt H.M H.HTaker H.HLp H.LTaker H.LLp cBoth)
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LTaker.rawBasis cBoth) s.slot := hOut1.2.2.2.2.1
  have hFindTkM := findLegLoop_preserve_hit H.hiTaker hOthTkM H.prevTaker
    (hLegTkM ▸ hTkMidF.1) (hLegTkM ▸ hTkMidF.2.1)
  have hMmidInv := reducedMktAdl_fields (settleFullM (settleFullM H.M H.HTaker H.LTaker) H.HLp H.LLp)
    H.LTaker H.LLp cBoth (sideRedVal H.M.oiLong H.M.rawBasisLong H.LTaker.rawBasis cBoth)
    (sideRedVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis cBoth)
  have hS2 := (settleFullM_inv (settleFullM H.M H.HTaker H.LTaker) H.HLp H.LLp).trans
    (settleFullM_inv H.M H.HTaker H.LTaker)
  have hOiMidEq : (Market.read sMid m).oiLong = H.M.oiLong - cBoth :=
    (congrArg Market.oiLong hOut1.2.1).trans (hMmidInv.1.trans (congrArg (· - cBoth) hS2.oiL))
  have hRawMidEq : (Market.read sMid m).rawBasisLong =
      H.M.rawBasisLong - sideRedVal H.M.oiLong H.M.rawBasisLong H.LTaker.rawBasis cBoth :=
    (congrArg Market.rawBasisLong hOut1.2.1).trans (hMmidInv.2.2.1.trans (congrArg (· - _) hS2.rawL))
  have hOiF := flip_mid_oi_facts H.oiLPos H.adlL H.mktTaker H.cBothPos H.cBothLtQty H.qtyLeCapTaker
  have hMidEq : (Market.read sMid m).marketId = H.M.marketId := by
    rw [hOut1.2.1]
    unfold postTradeMkt reducedMktAdl debitedMkt baseRedMktAdl
    split
    · split
      · exact hS2.mid
      · exact hS2.mid
    · split
      · exact hS2.mid
      · exact hS2.mid
  have cTkM : Ctx sMid sMid d m pTaker (legPtrAt pTaker H.slotTaker) (Dex.read sMid d)
      (Market.read sMid m) (PortfolioHeader.read sMid pTaker)
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  obtain ⟨sR, hRemS, spR, mR, bR, hSlR, hAlR⟩ := legCloseCapU64_adl_ok H.hiTaker cTkM SIDE_LONG
    (hMidEq.symm ▸ hFindTkM) (hLegTkM ▸ hTkMidF.2.2.1) (hLegTkM ▸ hTkMidF.2.2.2.2) (hOiMidEq ▸ hOiF.1)
    (hOiMidEq ▸ hRawMidEq ▸ hOiF.2.1) (hLegTkM ▸ hRawMidEq ▸ (hTkMidF.2.2.2.1 ▸ hOiF.2.2))
    (hRoomM.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte, hMidEq] at hRemS
  have hRemB0 : legCloseCapU64 m pLp H.M.marketId SIDE_SHORT sR = .ok 0 sR := by
    have hLegLpR : Leg.read sR (legPtrAt pLp H.slotLp) =
        postCloseLeg (settleFullH (settleFullM H.M H.HTaker H.LTaker) H.HLp H.LLp)
          (settleFullL (settleFullM H.M H.HTaker H.LTaker) H.HLp H.LLp s.slot)
          (postTradeMkt H.M H.HTaker H.HLp H.LTaker H.LLp cBoth) H.LLp.rawBasis s.slot := by
      rw [Leg.read_eq_of_memStackOr (qf.pfS.leg H.hiLp).vl mR fun _ _ h => h, hOut1.2.2.2.2.2.1]
      unfold postTradeLegS
      rw [sideRedVal_eq_raw_of_cap H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis]
    exact flip_lp_mid_zero_cap H.hiLp (by decide) H.actLp H.midLp hLegLpR
      (fun j hj hne => (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl mR fun _ _ h => h).trans
        (hOthLpM j hj hne)) H.prevLp H.noOtherLp
  have hBQ := hB1.trans (Below.weaken (fun _ h => h.elim) bR)
  have hMkR : sR.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hMk7
  have hPxR : sR.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hPx7
  have hFcR : sR.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hFc7
  obtain ⟨s8, s6, hSt7, hSt8, hM6, hB6, hSp6, hSl6, hMk6, hMd6, hQy6, hPx6, hFc6⟩ :=
    writeSubArgs_modeQty_ok (s := sR) (subArgs := subArgs) (mode := 2) (qty := rem1)
      hFit roomB.2 hMkR hPxR hFcR
  have hBel06 : Below s s6 (QuadWall d m pTaker pLp) := by
    have hB0R := hB0M.trans (Below.weaken (fun _ h => h.elim) bR)
    refine ⟨fun x hx => (hB6 x fun h => hx (h.elim (fun hlt => Or.inl (by
      have := b0B.2
      omega)) fun hF => hF.elim)).trans (hB0R.1 x hx), ?_⟩
    have h6n : s6.stackSp.toNat = sR.stackSp.toNat := congrArg UInt64.toNat hSp6
    have := hB0R.2
    omega
  have hSl06 : s6.slot = s.slot := hSl6.trans (hSlR.trans (hMeta1.1.trans hSl07))
  have hAl06 : s6.stackSp.toNat % 8 = 0 := by
    rw [hSp6]
    exact hAlR.trans (hMeta1.2.trans hAl07)
  have hRoom6 : StackRoom s6 960 := (spR.room_after hRoomM).mono (by omega) |>.of_sp_eq hSp6
  obtain ⟨H2, h2D, h2M, h2HS, h2HB, h2LS, h2LB, h2sS, h2sB, h2Mk, h2Q, h2P⟩ :=
    H.step2 sMid s6 subArgs hOut1 hOthTkM hOthLpM hW0M hB0M (mR.trans_same hM6) hBel06 hSl06 hAl06
      hRoom6 hMd6 hMk6 hQy6 hPx6 hFc6
  obtain ⟨sPost, hRun2, hW2, hB2, hSp2, hMeta2, hOut2, hOthTk2, hOthLp2⟩ :=
    tradeCore_mode23_lpGrow_exists qf H2
  have hMkEq6 : readPubkey s6 H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using (hW0M.trans_same (MemStackOr.weaken (fun _ h => h.elim)
      (mR.trans_same hM6))).readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun x hx =>
      H.mktKeyDisj x (by simpa only [u64_add_0] using hx)
  have hRem1Pos : rem1 > 0 := flip_rem1_pos H.cBothLtQty
  have hRem1Le : rem1 ≤ sideCapVal (Market.read sMid m).oiLong (Market.read sMid m).rawBasisLong
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)).rawBasis := by
    rw [hOut1.2.1, hLegTkM, hTkMidF.2.2.2.1]
    exact H.rem1LeCapMid
  have hRemSPos : sideCapVal (Market.read sMid m).oiLong (Market.read sMid m).rawBasisLong
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)).rawBasis > 0 :=
    UInt64.lt_of_lt_of_le hRem1Pos hRem1Le
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hRunNet : tradeNettedCore d m pLp pTaker args s = .ok () sPost := by
    unfold tradeNettedCore
    rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      simp [TradeArgs.get_mktKey, loadU64, rawLoadU64, hMk])
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
        simp [TradeArgs.get_allowWideClose, loadU8, rawLoadU8, hAw])
      (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
        simp [TradeArgs.get_qty, loadU64, rawLoadU64, hQy])
      (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
        simp [TradeArgs.get_execPrice, loadU64, rawLoadU64, hPx])
      (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
        simp [TradeArgs.get_freshCtx, loadU64, rawLoadU64, hFc])
      (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hQtyPos)))
      (bind_step (fieldRun Market.marketId H.cTaker.rm) (bind_step hCapB (bind_step hCapS ?_))))))))
    have hMinCS : (if cBoth < capL then cBoth else capL) = cBoth :=
      ite_eq_left (UInt64.lt_of_lt_of_le H.cBothLtQty H.qtyLeCapTaker)
    have hCB : (if H.qty < cBoth then H.qty else cBoth) = cBoth :=
      ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt H.cBothLtQty))
    have hCBgt0 : cBoth > 0 := UInt64.lt_iff_toNat_lt.mpr H.cBothPos
    dsimp only [cBoth, capL] at hMinCS hCB hCBgt0
    rw [hMinCS, hCB]
    refine bind_step hAlloc.run (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    rw [ite_eq_left hCBgt0]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hSt6 (bind_step hRun1 ?_)))
    rw [ite_eq_left hRem1Pos]
    refine bind_step hRemS (bind_step hRemB0 ?_)
    have hMin2 := min_eq_qty hRem1Le
    dsimp only [rem1, cBoth] at hMin2
    simp only [hRemSPos, ↓reduceIte, hMin2]
    refine bind_step hSt7 (bind_step hSt8 (bind_step hRun2 ?_))
    rw [UInt64.sub_self]
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
    rfl
  refine ⟨sMid, sPost, hRunNet,
    (hW0M.trans_same (MemStackOr.weaken (fun _ h => h.elim) (mR.trans_same hM6))).trans_same hW2,
    hBel06.trans hB2,
    step_flip_combine (k5 := 1712) sp0B hSp7n hSp1 spR hSp6 hSp2 (by decide) (by decide),
    ⟨hMeta2.1.trans hSl06, hMeta2.2.trans (hAl06.trans H.align.symm)⟩,
    ⟨hOut1, by
      rw [h2D, h2M, h2HS, h2HB, h2LS, h2LB, h2sS, h2sB, h2Mk, h2Q, h2P, hMkEq6, hSl06] at hOut2
      exact hOut2⟩,
    fun j hj hne => (hOthTk2 j hj (h2sS ▸ hne)).trans
      ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl (mR.trans_same hM6) fun _ _ h => h).trans
        (hOthTkM j hj hne)),
    fun j hj hne1 hne2 => (hOthLp2 j hj (h2sB ▸ hne2)).trans
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl (mR.trans_same hM6) fun _ _ h => h).trans
        (hOthLpM j hj hne1))⟩

end Percolator.Verify.TypedOp23LpGrowFlipLong

#print axioms Percolator.Verify.TypedOp23LpGrowFlipLong.tradeNettedCore_lpFlip_closeLong_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipLong."
