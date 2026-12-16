import Percolator.Verify.AbstractOp23LpGrowFlipMid

/-!
**Deliverable 1c-Long (Case C: `tradeNettedCore` `mode = 4` Atomic LP Flip, Taker closes Long)**:
Post-ADL (`0 < oi ≤ rawBasis`), multi-leg, arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`),
where Taker holds Long (`closeS ≥ qty`) and LP holds a smaller Short (`0 < closeB < qty`).
Step 1 (`tradeCore` `mode = 1`, `cBoth = closeB`) closes LP Short to flat/unallocated and Step 2
(`tradeCore` `mode = 2`, `rem1 = qty - closeB`) opens LP Long from flat/unallocated.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowFlipLong

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledTradeCore
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23SettledCoreSpMeta
open Percolator.Verify.AbstractOp23LpGrowModel Percolator.Verify.AbstractOp23LpGrowTradeCore
open Percolator.Verify.AbstractOp23LpGrowNetAux Percolator.Verify.AbstractOp23LpGrowFlipAux
open Percolator.Verify.AbstractOp23LpGrowFlipHyps Percolator.Verify.AbstractOp23LpGrowFlipMid
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)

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
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiLp H.cLp SIDE_SHORT
    H.findLp H.sideLp hRawLp H.oiSPos H.adlS H.mktLp (H.room.mono (by omega))
  simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hCapB
  have roomA : StackRoom sA 1752 := spA.room_after H.room
  have hFindTkA := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    mA x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findTaker
  obtain ⟨sB, hCapS, spB, mB, bB, hSlB, hAlB⟩ := legCloseCapU64_adl_ok H.hiTaker
    (H.cTaker.stackOnly (qf.pfL.leg H.hiTaker) mA) SIDE_LONG hFindTkA H.sideTaker hRawTk
    H.oiLPos H.adlL H.mktTaker (roomA.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte] at hCapS
  have roomB : StackRoom sB 1744 := spB.room_after roomA
  have sp0B : StackStep s sB 16 := spA.trans spB
  have b0B : Below s sB (fun _ => False) := bA.trans bB
  let subArgs := sB.stackSp - 40
  obtain ⟨s2, s3, s4, s5, s6a, s7, hAlloc, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hFit, hSp7, hSp7n,
      hM07, hBel07, hSl07, hAl07, hRoom7, hMk7, hMd7, hAw7, hQy7, hPx7, hFc7⟩ :=
    allocSubArgs_mode1_ok (n := 1704) (mktKey := H.mktKey) (execPrice := H.execPrice)
      (freshCtx := H.freshCtx) (cBoth := cBoth) (allowWide := H.allowWide) roomB (mA.trans_same mB)
      b0B (hSlB.trans hSlA) (hAlB.trans (hAlA.trans H.align))
  obtain ⟨H1, h1D, h1M, h1HL, h1HS, h1LL, h1LS, h1sL, h1sS, h1Q, h1P⟩ :=
    H.step1 s7 subArgs hM07 hBel07 hSl07 hAl07 (hRoom7.mono (by decide))
      hMd7 hAw7 hMk7 hQy7 hPx7 hFc7
  obtain ⟨sMid, hRun1, hW1, hB1, hSp1, hOut1, hOthTk1, hOthLp1⟩ :=
    tradeCore_mode1_settled_exists qf H1
  rw [h1D, h1M, h1HL, h1HS, h1LL, h1LS, h1sL, h1sS, h1Q, h1P, hSl07] at hOut1
  have hMeta1 : SpMeta s7 sMid := tradeCore_mode1_spMeta hMd7 hRun1
  have hW0M : MemStackOr s sMid (QuadWall d m pTaker pLp) :=
    (MemStackOr.weaken (fun _ h => h.elim) hM07).trans_same hW1
  have hB0M : Below s sMid (QuadWall d m pTaker pLp) :=
    (Below.weaken (fun _ h => h.elim) hBel07).trans hB1
  have hRoomM : StackRoom sMid 1016 := hSp1.room_after hRoom7
  have hOthTkM : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
      Leg.read sMid (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j) := fun j hj hne =>
    (hOthTk1 j hj (h1sL ▸ hne)).trans (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hM07 fun _ _ h => h)
  have hOthLpM : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotLp →
      Leg.read sMid (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j) := fun j hj hne =>
    (hOthLp1 j hj (h1sS ▸ hne)).trans (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hM07 fun _ _ h => h)
  have hTkMidF := flip_taker_mid hOut1.2.2.2.2.1 H.actTaker H.midTaker H.sideTaker H.oiLPos H.adlL H.mktTaker
    H.cBothPos H.cBothLtQty H.qtyLeCapTaker
  have hFindTkM := findLegLoop_preserve_hit H.hiTaker hOthTkM H.prevTaker hTkMidF.1 hTkMidF.2.1
  obtain ⟨hOiMidEq, hRawMidEq, -, -, hMidEq⟩ := postTradeMkt_mid_fields hOut1.2.1
  obtain ⟨sR, hRemS, spR, mR, bR, hSlR, hAlR⟩ := legCloseCapU64_adl_ok (d := d) H.hiTaker Ctx.init SIDE_LONG
    (hMidEq.symm ▸ hFindTkM) hTkMidF.2.2.1 hTkMidF.2.2.2.2.1 (hOiMidEq ▸ hTkMidF.2.2.2.2.2.1)
    (hOiMidEq ▸ hRawMidEq ▸ hTkMidF.2.2.2.2.2.2.1) (hRawMidEq ▸ hTkMidF.2.2.2.2.2.2.2)
    (hRoomM.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte, hMidEq] at hRemS
  have hRemB0 : legCloseCapU64 m pLp H.M.marketId SIDE_SHORT sR = .ok 0 sR :=
    flip_lp_zero_cap H.hiLp (by decide)
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg H.hiLp).vl mR fun _ _ h => h).trans hOut1.2.2.2.2.2.1)
      sideRedVal_full H.actLp H.midLp
      (fun j hj hne => (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl mR fun _ _ h => h).trans
        (hOthLpM j hj hne)) H.prevLp H.noOtherLp
  have hBQ := hB1.trans (Below.weaken (fun _ h => h.elim) bR)
  have hRd := fun off h => subArgs_read_after_quad (off := off) qf hSp7 hFit roomB.2 hBQ h
  obtain ⟨s8, s6, hSt7, hSt8, hM6, hB6, hSp6, hSl6, hMk6, hMd6, hQy6, hPx6, hFc6⟩ :=
    writeSubArgs_modeQty_ok (s := sR) (subArgs := subArgs) (mode := 2) (qty := rem1)
      hFit roomB.2 ((hRd _ (by decide)).trans hMk7) ((hRd _ (by decide)).trans hPx7)
      ((hRd _ (by decide)).trans hFc7)
  have hBel06 : Below s s6 (QuadWall d m pTaker pLp) := by
    have hB0R := hB0M.trans (Below.weaken (fun _ h => h.elim) bR)
    exact ⟨fun x hx => (hB6 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt b0B.2))
      fun hF => hF.elim)).trans (hB0R.1 x hx), Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat hSp6)) hB0R.2⟩
  have hSl06 : s6.slot = s.slot := hSl6.trans (hSlR.trans (hMeta1.1.trans hSl07))
  have hAl06 : s6.stackSp.toNat % 8 = 0 := hSp6 ▸ hAlR.trans (hMeta1.2.trans hAl07)
  have hRoom6 : StackRoom s6 960 := (spR.room_after hRoomM).mono (by omega) |>.of_sp_eq hSp6
  obtain ⟨H2, h2D, h2M, h2HS, h2HB, h2LS, h2LB, h2sS, h2sB, h2Mk, h2Q, h2P⟩ :=
    H.step2 sMid s6 subArgs hOut1 hOthTkM hOthLpM hW0M hB0M (mR.trans_same hM6) hBel06 hSl06 hAl06
      hRoom6 hMd6 hMk6 hQy6 hPx6 hFc6
  obtain ⟨sPost, hRun2, hW2, hB2, hSp2, hMeta2, hOut2, hOthTk2, hOthLp2⟩ :=
    tradeCore_mode23_lpGrow_exists qf H2
  have hW06 := hW0M.trans_same (MemStackOr.weaken (fun _ h => h.elim) (mR.trans_same hM6))
  have hMkEq6 : readPubkey s6 H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using hW06.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun x hx =>
      H.mktKeyDisj x (by simpa only [u64_add_0] using hx)
  have hRem1Pos : rem1 > 0 := flip_rem1_pos H.cBothLtQty
  have hRem1Le : rem1 ≤ sideCapVal (Market.read sMid m).oiLong (Market.read sMid m).rawBasisLong
      (Leg.read sMid (legPtrAt pTaker H.slotTaker)).rawBasis := by
    rw [hOut1.2.1, hTkMidF.2.2.2.1]
    exact H.rem1LeCapMid
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hRunNet : tradeNettedCore d m pLp pTaker args s = .ok () sPost := by
    unfold tradeNettedCore TradeArgs.get_mktKey TradeArgs.get_allowWideClose
      TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx
    refine bind_step ((loadU64_ok_iff ..).mpr ⟨hMk.symm, rfl⟩)
      (bind_step ((loadU8_ok_iff ..).mpr ⟨hAw.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨hQy.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨hPx.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨hFc.symm, rfl⟩)
      (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hQtyPos)))
      (bind_step (fieldRun Market.marketId H.cTaker.rm) (bind_step hCapB (bind_step hCapS ?_))))))))
    rw [ite_eq_left (UInt64.lt_of_lt_of_le H.cBothLtQty H.qtyLeCapTaker),
      ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt H.cBothLtQty))]
    refine bind_step hAlloc (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    rw [ite_eq_left (show cBoth > 0 from UInt64.lt_iff_toNat_lt.mpr H.cBothPos)]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hSt6 (bind_step hRun1 ?_)))
    rw [ite_eq_left hRem1Pos]
    refine bind_step hRemS (bind_step hRemB0 ?_)
    have hMin2 := min_eq_qty hRem1Le
    dsimp only [rem1, cBoth] at hMin2
    simp only [UInt64.lt_of_lt_of_le hRem1Pos hRem1Le, ↓reduceIte, hMin2]
    refine bind_step hSt7 (bind_step hSt8 (bind_step hRun2 ?_))
    rw [UInt64.sub_self]
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
    rfl
  refine ⟨sMid, sPost, hRunNet, hW06.trans_same hW2, hBel06.trans hB2,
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

end Percolator.Verify.AbstractOp23LpGrowFlipLong

#print axioms Percolator.Verify.AbstractOp23LpGrowFlipLong.tradeNettedCore_lpFlip_closeLong_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowFlipLong."
