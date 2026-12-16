import Percolator.Verify.TypedOp23LpGrowNetAux

/-!
**Deliverable 1b-Short (`tradeNettedCore` `mode = 4`, Taker closes Short, LP flat or Short)**:
Post-ADL (`0 < oiShort ≤ rawBasisShort`), multi-leg, arbitrary unsettled PnL (`entryK ≠ kShort`,
`posPnl ≥ 0`), covering Case A (LP unallocated/flat) and Case B (LP already Short).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowNetShort

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowTradeCore
open Percolator.Verify.TypedOp23LpGrowNetAux

/-- **Deliverable 1b-Short (`tradeNettedCore` `mode = 4`, Taker closes Short, LP flat or Short)**:
    `fBuyer = pTaker`, `fSeller = pLp`, dispatches cleanly to `tradeCore(mode = 3)`! -/
theorem tradeNettedCore_lpGrow_closeShort_exists {kind : LpStartKind} {d m pTaker pLp args : Ptr}
    (qf : QuadFrame d m pTaker pLp) {s : SvmState}
    (H : LpGrowCoreHyps 1040 kind 3 d m pTaker pLp args s) :
    ∃ sPost, tradeNettedCore d m pTaker pLp args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pTaker pLp) ∧
      Below s sPost (QuadWall d m pTaker pLp) ∧
      StackStep s sPost 1040 ∧ SpMeta s sPost ∧
      LpGrowTradeOutcome kind d m pTaker pLp (readPubkey s H.mktKey) 3 H.qty H.execPrice s.slot
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt pTaker j) = Leg.read s (legPtrAt pTaker j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
        Leg.read sPost (legPtrAt pLp j) = Leg.read s (legPtrAt pLp j)) := by
  let capS := sideCapVal H.M.oiShort H.M.rawBasisShort H.LSell.rawBasis
  obtain ⟨hRedPos, hRedLe, _, _⟩ := sideRedVal_props H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
  have hRawS : 0 < H.LSell.rawBasis.toNat :=
    Nat.lt_of_lt_of_le hRedPos (UInt64.le_iff_toNat_le.mp hRedLe)
  have hShortNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiSell H.cSell SIDE_SHORT
    H.findSell H.sideSell hRawS H.oiPos H.adlOk H.mktSell (H.room.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hCapB
  have hCapS0 : legCloseCapU64 m pLp H.M.marketId SIDE_LONG sA = .ok 0 sA :=
    lp_closeCap_zero qf H mA
  have roomA : StackRoom sA 1032 := spA.room_after H.room
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size sA (by
    rw [h40_al]
    exact roomA.mono (by decide))
  rw [h40_al] at hAllocExec
  let subArgs := sA.stackSp - 40
  let s1 := { sA with stackSp := subArgs }
  have hSpNat : subArgs.toNat = sA.stackSp.toNat - 40 := by
    have := roomA.1
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ sA.stackSp.toNat
      omega))]
    rfl
  have hFit : subArgs.toNat + 40 ≤ sA.stackSp.toNat := by
    have := roomA.1
    omega
  obtain ⟨s2, s3, s4, hSt1, hSt2, hSt3, hM14, hB14, hSp4, hSl4, hMk4, hPx4, hFc4⟩ :=
    writeSubArgs_hdr_ok (s := s1) (subArgs := subArgs) (mktKey := H.mktKey)
      (execPrice := H.execPrice) (freshCtx := H.freshCtx) hFit roomA.2
  have hM04 : MemStackOr s s4 (fun _ => False) := mA.trans_same hM14
  have hRoom4 : StackRoom s4 992 := ⟨by
    rw [hSp4]
    change 992 ≤ subArgs.toNat
    have := roomA.1
    omega, by
    rw [hSp4]
    change subArgs.toNat ≤ STACK_MEM_HI.toNat
    have := roomA.2
    omega⟩
  have hRemS0 : legCloseCapU64 m pLp H.M.marketId SIDE_LONG s4 = .ok 0 s4 :=
    lp_closeCap_zero qf H hM04
  have hFindS4 := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    hM04 x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findSell
  have cS4 := H.cSell.stackOnly (qf.pfL.leg H.hiSell) hM04
  obtain ⟨sR, hRemB, spR, mR, bR, hSlR, hAlR⟩ := legCloseCapU64_adl_ok H.hiSell
    ⟨cS4.rd, cS4.rm, cS4.rh, cS4.rl, MemStackOr.refl _ _⟩ SIDE_SHORT hFindS4 H.sideSell hRawS
    H.oiPos H.adlOk H.mktSell (hRoom4.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hRemB
  have hM0R : MemStackOr s sR (fun _ => False) := hM04.trans_same mR
  have hMkR : sR.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey :=
    (subArgs_read_after_cap hSp4 hFit roomA.2 bR.1 (by decide)).trans hMk4
  have hPxR : sR.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice :=
    (subArgs_read_after_cap hSp4 hFit roomA.2 bR.1 (by decide)).trans hPx4
  have hFcR : sR.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx :=
    (subArgs_read_after_cap hSp4 hFit roomA.2 bR.1 (by decide)).trans hFc4
  obtain ⟨s5, s6, hSt4, hSt5, hM56, hB56, hSp6, hSl6, hMk6, hMd6, hQy6, hPx6, hFc6⟩ :=
    writeSubArgs_modeQty_ok (s := sR) (subArgs := subArgs) (mode := 3) (qty := H.qty)
      hFit roomA.2 hMkR hPxR hFcR
  have hM06 : MemStackOr s s6 (fun _ => False) := hM0R.trans_same hM56
  have hSpR_le : sR.stackSp.toNat ≤ subArgs.toNat := by
    have := spR.2
    rw [hSp4] at this
    exact this
  have hBel06 : Below s s6 (fun _ => False) := by
    refine bA.trans ⟨fun x hx => ?_, by
      rw [hSp6]
      omega⟩
    have h1 := hB14 x (fun h => hx (h.elim Or.inl Or.inr))
    have h2 := bR.1 x (fun h => hx (h.elim (fun hlt => Or.inl (by
      have h4n : s4.stackSp.toNat = subArgs.toNat := congrArg UInt64.toNat hSp4
      omega)) Or.inr))
    have h3 := hB56 x (fun h => hx (h.elim Or.inl Or.inr))
    exact h3.trans (h2.trans h1)
  have hSl06 : s6.slot = s.slot := hSl6.trans (hSlR.trans (hSl4.trans hSlA))
  have hAl06 : s6.stackSp.toNat % 8 = 0 := by
    rw [hSp6]
    have h4 : s4.stackSp.toNat % 8 = 0 := by
      rw [hSp4, hSpNat]
      have := hAlA.trans H.align
      have := roomA.1
      omega
    exact hAlR.trans h4
  have hRoom6 : StackRoom s6 960 := (spR.room_after hRoom4).mono (by omega) |>.of_sp_eq hSp6
  let hSub := buildSubHoHyps qf H hM06 hBel06 hSl06 hRoom6 hAl06 hMd6 ⟨hMk6, hQy6, hPx6, hFc6⟩
  obtain ⟨sPost, hCoreRun, hWallPost, hBelPost, hSpCore, hMetaCore, hOut, hSibS, hSibB⟩ :=
    tradeCore_mode23_lpGrow_exists qf hSub
  obtain ⟨hMk, hQy, hPx, hFc⟩ := H.argsRead
  have hGt0 : H.qty > 0 := UInt64.lt_iff_toNat_lt.mpr H.qtyPos
  have hCapPos : capS > 0 :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.qtyLeCap))
  have hRunNet : tradeNettedCore d m pTaker pLp args s = .ok () sPost := by
    unfold tradeNettedCore
    rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      simp [TradeArgs.get_mktKey, loadU64, rawLoadU64, hMk])
      (bind_step (show TradeArgs.get_allowWideClose args s =
          .ok (s.readU8 (args + TradeArgs.allowWideCloseOff)) s from rfl)
      (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
        simp [TradeArgs.get_qty, loadU64, rawLoadU64, hQy])
      (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
        simp [TradeArgs.get_execPrice, loadU64, rawLoadU64, hPx])
      (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
        simp [TradeArgs.get_freshCtx, loadU64, rawLoadU64, hFc])
      (bind_step (guard (decide_eq_true hGt0)) (bind_step (fieldRun Market.marketId H.cSell.rm)
      (bind_step hCapB (bind_step hCapS0 ?_))))))))
    have hMin0 : (if capS < (0 : UInt64) then capS else (0 : UInt64)) = 0 := by
      have hN : ¬ (capS < (0 : UInt64)) := by
        rw [UInt64.lt_iff_toNat_lt]
        change ¬ (capS.toNat < 0)
        omega
      simp only [hN, ↓reduceIte]
    have hCB0 : (if H.qty < 0 then H.qty else (0 : UInt64)) = 0 := by
      have hN : ¬ (H.qty < (0 : UInt64)) := by
        rw [UInt64.lt_iff_toNat_lt]
        change ¬ (H.qty.toNat < 0)
        omega
      simp only [hN, ↓reduceIte]
    dsimp only [capS] at hMin0 hCapPos
    rw [hMin0, hCB0]
    refine bind_step hAllocExec.run (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte, UInt64.sub_zero, hGt0]
    refine bind_step hRemS0 (bind_step hRemB ?_)
    have hLeCap : H.qty ≤ sideCapVal H.M.oiShort H.M.rawBasisShort H.LSell.rawBasis := H.qtyLeCap
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte, hCapPos, min_eq_qty hLeCap]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hCoreRun ?_))
    rw [UInt64.sub_self]
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
    rfl
  have hMeta06 : SpMeta s s6 := ⟨hSl06, hAl06.trans H.align.symm⟩
  have hSpAll : StackStep s sPost 1040 := step_net_ho spA (by
    rw [hSp6]
    omega) (by
    have := spR.1
    rw [hSp4, hSpNat] at this
    exact this) hSp6 hSpCore (by decide)
  exact ⟨sPost, hRunNet, (MemStackOr.weaken (fun _ h => h.elim) hM06).trans_same hWallPost,
    (Below.weaken (fun _ h => h.elim) hBel06).trans hBelPost, hSpAll, hMeta06.trans hMetaCore,
    by
      have hMkEq : readPubkey s6 H.mktKey = readPubkey s H.mktKey := by
        simpa only [u64_add_0] using
          hM06.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
      dsimp only [hSub, buildSubHoHyps] at hOut
      rw [hMkEq, hSl06] at hOut
      exact hOut,
    fun j hj hNe => (hSibS j hj hNe).trans
      (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hM06 fun _ _ h => h),
    fun j hj hNe => (hSibB j hj hNe).trans
      (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hM06 fun _ _ h => h)⟩

end Percolator.Verify.TypedOp23LpGrowNetShort

#print axioms Percolator.Verify.TypedOp23LpGrowNetShort.tradeNettedCore_lpGrow_closeShort_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowNetShort."
