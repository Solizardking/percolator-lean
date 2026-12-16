import Percolator.Verify.AbstractOp23SettledCoreSpMeta
import Percolator.Verify.TypedMatcherBatchLoop
import Percolator.Verify.AbstractReduceOnlyNettedPrims

/-!
Post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg constructive forward existence for
`Core.Kernels.tradeNettedCore` (`mode = 4`) and unified `dispatchOfferCore` (`mode ∈ {1, 4}`,
both taker directions) WITHOUT `entryK = kSide` or `posPnl = 0` assumptions, returning exact
`SettledTradeOutcome` (including both portfolios' capital/`posPnl`/spread deltas) and sibling-leg
preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledNettedCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledTradeCore
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23SettledCoreSpMeta

private theorem step_netted_combine {s sA sB s1 s7 sPost : SvmState} {k1 k2 k3 k4 k5 : Nat}
    (spA : StackStep s sA k1) (spB : StackStep sA sB k2)
    (h1 : s1.stackSp.toNat = sB.stackSp.toNat - k3) (h7 : s7.stackSp = s1.stackSp)
    (spCore : StackStep s7 sPost k4) (hk : k1 + k2 + k3 + k4 ≤ k5) : StackStep s sPost k5 := by
  rcases spA with ⟨a1, b1⟩
  rcases spB with ⟨a2, b2⟩
  rcases spCore with ⟨a3, b3⟩
  have h7n : s7.stackSp.toNat = sB.stackSp.toNat - k3 := (congrArg UInt64.toNat h7).trans h1
  exact ⟨by omega, by omega⟩

/-- Post-ADL multi-leg `tradeNettedCore` (`mode = 4`) forward existence WITHOUT `entryK = kSide`
    or `posPnl = 0`, returning exact `SettledTradeOutcome` and sibling-leg preservation. -/
theorem tradeNettedCore_settled_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : SettledMultiNettedHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Below s sPost (QuadWall d m pSeller pBuyer) ∧
      StackStep s sPost 752 ∧
      SpMeta s sPost ∧
      SettledTradeOutcome d m pSeller pBuyer H.qty H.execPrice s.slot H.D H.M H.HL H.HS H.LL H.LS
        H.slotL H.slotS sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read sPost (legPtrAt pSeller j) = Leg.read s (legPtrAt pSeller j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read sPost (legPtrAt pBuyer j) = Leg.read s (legPtrAt pBuyer j)) := by
  let capL := sideCapVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis
  let capS := sideCapVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hGt0 : H.qty > 0 := UInt64.lt_iff_toNat_lt.mpr H.qtyPos
  obtain ⟨hRedLPos, hRedLLeg, _, _⟩ := sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL
  obtain ⟨hRedSPos, hRedSLeg, _, _⟩ := sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le hRedLPos (UInt64.le_iff_toNat_le.mp hRedLLeg)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le hRedSPos (UInt64.le_iff_toNat_le.mp hRedSLeg)
  have hShortNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiS H.cS SIDE_SHORT H.findS
    H.sideS hRawS (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.oiSPos)
    (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.adlS)
    (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.mktS) (H.room.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hCapB
  have roomA : StackRoom sA 744 := spA.room_after H.room
  have cLA := H.cL.stackOnly fL mA
  have offStack {p : Ptr} (vp : SpanValid p PflOff.size) {u : SvmState}
      (hm : MemStackOr s u (fun _ => False)) (x : Ptr) (hx : inSpan p PflOff.size x) :
      u.mem x = s.mem x :=
    hm x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)
  have hFindLA := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (offStack qf.pfL.vp mA) H.findL
  obtain ⟨sB, hCapS, spB, mB, bB, hSlB, hAlB⟩ := legCloseCapU64_adl_ok H.hiL cLA SIDE_LONG hFindLA
    H.sideL hRawL (by simpa only [beq_self_eq_true, ↓reduceIte] using H.oiLPos)
    (by simpa only [beq_self_eq_true, ↓reduceIte] using H.adlL)
    (by simpa only [beq_self_eq_true, ↓reduceIte] using H.mktL) (roomA.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte] at hCapS
  have roomB : StackRoom sB 736 := spB.room_after roomA
  have hMin : H.qty ≤ (if capS < capL then capS else capL) := by
    split
    · exact H.leS
    · exact H.leL
  have hCBoth : (if H.qty < (if capS < capL then capS else capL)
      then H.qty else (if capS < capL then capS else capL)) = H.qty :=
    ite_eq_left_iff.mpr fun h => UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size sB (by
    rw [h40_al, h40n]
    exact roomB.mono (by omega))
  let subArgs := sB.stackSp - 40
  let s1 := { sB with stackSp := subArgs }
  have hr1 := roomB.1
  have hr2 := roomB.2
  have hSpNat : subArgs.toNat = sB.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by omega), h40n]
  have hRoom1 : StackRoom s1 688 := by
    constructor
    · change 688 ≤ subArgs.toNat
      omega
    · change subArgs.toNat ≤ STACK_MEM_HI.toNat
      omega
  have hAlign1 : s1.stackSp.toNat % 8 = 0 := by
    have hAB : sB.stackSp.toNat % 8 = 0 := hAlB.trans (hAlA.trans H.align)
    change subArgs.toNat % 8 = 0
    omega
  obtain ⟨s2, s3, s4, s5, s6, s7, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6,
      hMem17, hBel17, hSp7, hSl7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :=
    AbstractReduceOnlyNettedPrims.write_subArgs_ok s1 subArgs H.mktKey H.qty H.execPrice H.freshCtx
      H.allowWide sB.stackSp.toNat (by omega) (Nat.le_trans (by omega) (Nat.le_trans hr2 (by decide)))
      (by omega)
  have hMem07 : MemStackOr s s7 (fun _ => False) := (mA.trans_same mB).trans_same hMem17
  have hBel07 : Below s s7 (fun _ => False) :=
    (bA.trans bB).trans ⟨hBel17, by
      rw [hSp7]
      change subArgs.toNat ≤ sB.stackSp.toNat
      omega⟩
  have hSl07 : s7.slot = s.slot := hSl7.trans (hSlB.trans hSlA)
  have cL7_0 := H.cL.stackOnly fL hMem07
  have cS7_0 := H.cS.stackOnly fS hMem07
  have hMk7 : readPubkey s7 H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using
      hMem07.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  let hSub : SettledMultiMode1Hyps d m pSeller pBuyer subArgs s7 :=
    { H with
      room := hRoom1.of_sp_eq hSp7,
      align := by
        rw [hSp7]
        exact hAlign1,
      modeRead := fun _ => hRdMd, argsRead := ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩,
      cL := ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩,
      cS := ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩,
      findL := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (offStack qf.pfL.vp hMem07) H.findL,
      findS := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (offStack qf.pfS.vp hMem07) H.findS,
      mktKeyL := H.mktKeyL.trans hMk7.symm, mktKeyS := H.mktKeyS.trans hMk7.symm,
      fullMmL := hSl07 ▸ H.fullMmL, fullImL := hSl07 ▸ H.fullImL,
      fullMmS := hSl07 ▸ H.fullMmS, fullImS := hSl07 ▸ H.fullImS,
      fitsRedL := hSl07 ▸ H.fitsRedL, fitsRedS := hSl07 ▸ H.fitsRedS,
      payS := hSl07 ▸ H.payS, recvL := hSl07 ▸ H.recvL,
      payL := hSl07 ▸ H.payL, recvS := hSl07 ▸ H.recvS,
      multiGateL := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateL h0 hCmp t ((Below.weaken (fun _ h => h.elim) hBel07).trans hMemT)
        rw [hSl07] at hPt hLt ⊢
        exact hg hPt hLt hMt fun j hj hNe =>
          (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h),
      multiGateS := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateS h0 hCmp t ((Below.weaken (fun _ h => h.elim) hBel07).trans hMemT)
        rw [hSl07] at hPt hLt ⊢
        exact hg hPt hLt hMt fun j hj hNe =>
          (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h) }
  obtain ⟨sPost, hCoreRun, hWallPost, hBelPost, hSpCore, hOut, hSibL, hSibS⟩ :=
    tradeCore_mode1_settled_exists qf hSub
  have hRemZero : ¬ (H.qty - H.qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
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
      (bind_step (guard (decide_eq_true hGt0)) (bind_step (fieldRun Market.marketId H.cL.rm)
      (bind_step hCapB (bind_step hCapS ?_))))))))
    rw [hCBoth]
    refine bind_step hAllocExec.run (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    simp only [hGt0, ↓reduceIte]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hSt6 (bind_step hCoreRun ?_)))
    simp only [hRemZero, ↓reduceIte]
    rfl
  have hMetaCore := tradeCore_mode1_spMeta hRdMd hCoreRun
  have hMeta07 : SpMeta s s7 := ⟨hSl07, by rw [hSp7, hAlign1, H.align]⟩
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    (Below.weaken (fun _ h => h.elim) hBel07).trans hBelPost,
    step_netted_combine spA spB hSpNat hSp7 hSpCore (by decide),
    hMeta07.trans hMetaCore,
    hSl07 ▸ hOut,
    fun j hj hNe => (hSibL j hj hNe).trans
      (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h),
    fun j hj hNe => (hSibS j hj hNe).trans
      (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h)⟩

end Percolator.Verify.AbstractOp23SettledNettedCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledNettedCore."
