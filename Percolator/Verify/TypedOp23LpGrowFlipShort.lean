import Percolator.Verify.TypedOp23LpGrowFlipMid

/-!
**Deliverable 1c-Short (Case C: `tradeNettedCore` `mode = 4` Atomic LP Flip, Taker closes Short)**:
Post-ADL (`0 < oi ≤ rawBasis`), multi-leg, arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`),
where Taker holds Short (`closeB ≥ qty`) and LP holds a smaller Long (`0 < closeS < qty`).
Step 1 (`tradeCore` `mode = 1`, `cBoth = closeS`) closes LP Long to flat/unallocated and Step 2
(`tradeCore` `mode = 3`, `rem1 = qty - closeS`) opens LP Short from flat/unallocated.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipShort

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

/-- **Deliverable 1c-Short (Case C: Atomic LP Flip in `tradeNettedCore` `mode = 4`)**:
    Taker closes Short while LP holds a smaller Long (`0 < closeS < qty ≤ closeB`), so
    Step 1 (`mode = 1`) closes LP Long to flat/unalloc and Step 2 (`mode = 3`) opens LP Short! -/
theorem tradeNettedCore_lpFlip_closeShort_exists {d m pTaker pLp args : Ptr}
    (qf : QuadFrame d m pTaker pLp) {s : SvmState} (H : LpFlipCloseShortHyps d m pTaker pLp args s) :
    ∃ sMid sPost, tradeNettedCore d m pTaker pLp args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pTaker pLp) ∧ Below s sPost (QuadWall d m pTaker pLp) ∧
      StackStep s sPost 1760 ∧ SpMeta s sPost ∧
      LpFlipTradeOutcome 3 d m pTaker pLp (readPubkey s H.mktKey)
        (sideCapVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis)
        (H.qty - sideCapVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis) H.execPrice s.slot
        H.D H.M H.HTaker H.HLp H.LTaker H.LLp H.slotTaker H.slotLp H.slotLp2 sMid sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
        Leg.read sPost (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp → j ≠ H.slotLp2 →
        Leg.read sPost (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) := by
  let cBoth := sideCapVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis
  let capS := sideCapVal H.M.oiShort H.M.rawBasisShort H.LTaker.rawBasis
  let rem1 := H.qty - cBoth
  have hQtyPos : 0 < H.qty.toNat := Nat.lt_trans H.cBothPos (UInt64.lt_iff_toNat_lt.mp H.cBothLtQty)
  have hRedLp := sideRedVal_props H.oiLPos H.adlL H.mktLp H.cBothPos (UInt64.le_refl _)
  have hRawLp : 0 < H.LLp.rawBasis.toNat :=
    Nat.lt_of_lt_of_le hRedLp.1 (UInt64.le_iff_toNat_le.mp hRedLp.2.1)
  have hRedTk := sideRedVal_props H.oiSPos H.adlS H.mktTaker hQtyPos H.qtyLeCapTaker
  have hRawTk : 0 < H.LTaker.rawBasis.toNat :=
    Nat.lt_of_lt_of_le hRedTk.1 (UInt64.le_iff_toNat_le.mp hRedTk.2.1)
  have hShortNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiTaker H.cTaker SIDE_SHORT
    H.findTaker H.sideTaker hRawTk H.oiSPos H.adlS H.mktTaker (H.room.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hCapB
  have roomA : StackRoom sA 1752 := spA.room_after H.room
  have hFindLpA := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
    mA x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findLp
  have cLpA := H.cLp.stackOnly (qf.pfS.leg H.hiLp) mA
  obtain ⟨sB, hCapS, spB, mB, bB, hSlB, hAlB⟩ := legCloseCapU64_adl_ok H.hiLp
    ⟨cLpA.rd, cLpA.rm, cLpA.rh, cLpA.rl, MemStackOr.refl _ _⟩ SIDE_LONG hFindLpA H.sideLp hRawLp
    H.oiLPos H.adlL H.mktLp (roomA.mono (by omega))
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
  obtain ⟨sMid, hRun1, hW1s, hB1s, hSp1, hOut1, hOthLp1, hOthTk1⟩ :=
    tradeCore_mode1_settled_exists qf.swap H1
  rw [h1D, h1M, h1HL, h1HS, h1LL, h1LS, h1sL, h1sS, h1Q, h1P, hSl07] at hOut1
  rw [h1sS] at hOthTk1
  rw [h1sL] at hOthLp1
  have hSwapW : ∀ x, QuadWall d m pLp pTaker x → QuadWall d m pTaker pLp x := fun _ h => by
    rcases h with hd | hm | hl | hs
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inr hl))
    · exact Or.inr (Or.inr (Or.inl hs))
  have hW1 : MemStackOr s7 sMid (QuadWall d m pTaker pLp) := MemStackOr.weaken hSwapW hW1s
  have hB1 : Below s7 sMid (QuadWall d m pTaker pLp) := Below.weaken hSwapW hB1s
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
  have hRemS0 : legCloseCapU64 m pLp H.M.marketId SIDE_LONG sMid = .ok 0 sMid := by
    have hLegLpM : Leg.read sMid (legPtrAt pLp H.slotLp) =
        postCloseLeg (settleFullH H.M H.HLp H.LLp) (settleFullL H.M H.HLp H.LLp s.slot)
          (postTradeMkt H.M H.HLp H.HTaker H.LLp H.LTaker cBoth) H.LLp.rawBasis s.slot := by
      rw [hOut1.2.2.2.2.1]
      unfold postTradeLegL
      rw [sideRedVal_eq_raw_of_cap H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis]
    exact flip_lp_mid_zero_cap H.hiLp (by decide) H.actLp H.midLp hLegLpM hOthLpM H.prevLp H.noOtherLp
  have hRedTk1Lt := red_lt_raw_of_lt_cap H.oiSPos H.adlS H.cBothPos
    (UInt64.lt_of_lt_of_le H.cBothLtQty H.qtyLeCapTaker)
  have hTkMidF := flip_taker_mid_leg (H := H.HTaker) (M_set := settleFullM H.M H.HLp H.LLp)
    (M_mid := postTradeMkt H.M H.HLp H.HTaker H.LLp H.LTaker cBoth) (curSlot := s.slot)
    H.actTaker H.midTaker H.sideTaker hRedTk1Lt
  have hLegTkM : Leg.read sMid (legPtrAt pTaker H.slotTaker) =
      postCloseLeg (settleFullH (settleFullM H.M H.HLp H.LLp) H.HTaker H.LTaker)
        (settleFullL (settleFullM H.M H.HLp H.LLp) H.HTaker H.LTaker s.slot)
        (postTradeMkt H.M H.HLp H.HTaker H.LLp H.LTaker cBoth)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LTaker.rawBasis cBoth) s.slot := hOut1.2.2.2.2.2.1
  have hFindTkM := findLegLoop_preserve_hit H.hiTaker hOthTkM H.prevTaker
    (hLegTkM ▸ hTkMidF.1) (hLegTkM ▸ hTkMidF.2.1)
  have hMmidInv := reducedMktAdl_fields (settleFullM (settleFullM H.M H.HLp H.LLp) H.HTaker H.LTaker)
    H.LLp H.LTaker cBoth (sideRedVal H.M.oiLong H.M.rawBasisLong H.LLp.rawBasis cBoth)
    (sideRedVal H.M.oiShort H.M.rawBasisShort H.LTaker.rawBasis cBoth)
  have hS2 := (settleFullM_inv (settleFullM H.M H.HLp H.LLp) H.HTaker H.LTaker).trans
    (settleFullM_inv H.M H.HLp H.LLp)
  have hOiMidEq : (Market.read sMid m).oiShort = H.M.oiShort - cBoth :=
    (congrArg Market.oiShort hOut1.2.1).trans (hMmidInv.2.1.trans (congrArg (· - cBoth) hS2.oiS))
  have hRawMidEq : (Market.read sMid m).rawBasisShort =
      H.M.rawBasisShort - sideRedVal H.M.oiShort H.M.rawBasisShort H.LTaker.rawBasis cBoth :=
    (congrArg Market.rawBasisShort hOut1.2.1).trans (hMmidInv.2.2.2.1.trans (congrArg (· - _) hS2.rawS))
  have hOiF := flip_mid_oi_facts H.oiSPos H.adlS H.mktTaker H.cBothPos H.cBothLtQty H.qtyLeCapTaker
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
  obtain ⟨sR, hRemB, spR, mR, bR, hSlR, hAlR⟩ := legCloseCapU64_adl_ok H.hiTaker cTkM SIDE_SHORT
    (hMidEq.symm ▸ hFindTkM) (hLegTkM ▸ hTkMidF.2.2.1) (hLegTkM ▸ hTkMidF.2.2.2.2) (hOiMidEq ▸ hOiF.1)
    (hOiMidEq ▸ hRawMidEq ▸ hOiF.2.1) (hLegTkM ▸ hRawMidEq ▸ (hTkMidF.2.2.2.1 ▸ hOiF.2.2))
    (hRoomM.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte, hMidEq] at hRemB
  have hBQ := hB1.trans (Below.weaken (fun _ h => h.elim) bR)
  have hMkR : sR.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hMk7
  have hPxR : sR.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hPx7
  have hFcR : sR.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx :=
    (subArgs_read_after_quad qf hSp7 hFit roomB.2 hBQ (by decide)).trans hFc7
  obtain ⟨s8, s6, hSt7, hSt8, hM6, hB6, hSp6, hSl6, hMk6, hMd6, hQy6, hPx6, hFc6⟩ :=
    writeSubArgs_modeQty_ok (s := sR) (subArgs := subArgs) (mode := 3) (qty := rem1)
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
  have hRem1Le : rem1 ≤ sideCapVal (Market.read sMid m).oiShort (Market.read sMid m).rawBasisShort
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)).rawBasis := by
    rw [hOut1.2.1, hLegTkM, hTkMidF.2.2.2.1]
    exact H.rem1LeCapMid
  have hRemBPos : sideCapVal (Market.read sMid m).oiShort (Market.read sMid m).rawBasisShort
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)).rawBasis > 0 :=
    UInt64.lt_of_lt_of_le hRem1Pos hRem1Le
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hRunNet : tradeNettedCore d m pTaker pLp args s = .ok () sPost := by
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
    have hMinCS : (if capS < cBoth then capS else cBoth) = cBoth :=
      ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_lt_of_le H.cBothLtQty H.qtyLeCapTaker)))
    have hCB : (if H.qty < cBoth then H.qty else cBoth) = cBoth :=
      ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt H.cBothLtQty))
    have hCBgt0 : cBoth > 0 := UInt64.lt_iff_toNat_lt.mpr H.cBothPos
    dsimp only [cBoth, capS] at hMinCS hCB hCBgt0
    rw [hMinCS, hCB]
    refine bind_step hAlloc.run (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    rw [ite_eq_left hCBgt0]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hSt6 (bind_step hRun1 ?_)))
    rw [ite_eq_left hRem1Pos]
    refine bind_step hRemS0 (bind_step hRemB ?_)
    have hMin2 := min_eq_qty hRem1Le
    dsimp only [rem1, cBoth] at hMin2
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte, hRemBPos, hMin2]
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

end Percolator.Verify.TypedOp23LpGrowFlipShort

#print axioms Percolator.Verify.TypedOp23LpGrowFlipShort.tradeNettedCore_lpFlip_closeShort_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipShort."
