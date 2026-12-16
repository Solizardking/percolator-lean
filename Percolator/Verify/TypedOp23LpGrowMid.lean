import Percolator.Verify.TypedOp23LpGrowFee

/-!
Middle execution steps (`applyExecSpread` -> `computeMarginReq` -> fee/`creditTradeFee`/
`updatePremiumEwma` -> `creditLegRaw`) for `tradeCore` hand-off modes (`mode = 2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg)
open Percolator.Verify.AbstractLiqMode1HelpersA (creditLegRaw_exists)
open Percolator.Verify.AbstractLiqMode1StackFrame (creditLegRaw_belowSp)
open Percolator.Verify.TypedKernelInvPfl (creditLegRaw_stack)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledStep
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowPrims
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowInv
open Percolator.Verify.TypedOp23LpGrowStep Percolator.Verify.TypedOp23LpGrowFee

/-- Intermediate state after `creditLegRaw` on buyer (LP) in `tradeCore` `mode = 2/3`. -/
structure HoMidState {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    {s : SvmState} (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s)
    (P : HoPrefixState H) where
  s5 : SvmState
  s5a : SvmState
  s5b : SvmState
  s6 : SvmState
  hSpr : (if reqMode == 2 then applyExecSpread m pBuy pSell H.qty H.execPrice
    else applyExecSpread m pSell pBuy H.qty H.execPrice) P.s4 = .ok () s5
  rm5 : Market.read s5 m =
    hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
  hFeeComp : computeMarginReq H.qty H.M.markPrice H.M.tradeFeeBps s5 =
    .ok (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) s5a
  hFeeStep : (if hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0 then do
      let cBuy ← PortfolioHeader.get_capital pBuy
      SolanaM.require (cBuy ≥ hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) PErr.insufficientFunds
      PortfolioHeader.set_capital pBuy (cBuy - hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
      creditTradeFee d m (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
      updatePremiumEwma m H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
    else pure ()) s5a = .ok () s5b
  hCred : creditLegRaw m pBuy H.slotBuy (hoTargetSide reqMode) (hoRawXfer H.M H.LSell reqMode H.qty)
    s.slot s5b = .ok () s6
  hW46 : MemStackOr P.s4 s6 (QuadWall d m pSell pBuy)
  hB46 : Below P.s4 s6 (QuadWall d m pSell pBuy)
  hSp46 : StackStep P.s4 s6 80
  room6 : StackRoom s6 656
  hOthS6 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
    Leg.read s6 (legPtrAt pSell j) = Leg.read P.s4 (legPtrAt pSell j)
  hOthB6 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
    Leg.read s6 (legPtrAt pBuy j) = Leg.read P.s4 (legPtrAt pBuy j)
  c6S : Ctx s6 s6 d m pSell (legPtrAt pSell H.slotSell)
    (hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) H.qty)
    (hoPostMkt kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
      H.execPrice)
    (hoPostHdrSell kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
      H.execPrice s.slot)
    (reducedLegAdl (settleFullH H.M H.HSell H.LSell) (settleFullL H.M H.HSell H.LSell s.slot)
      (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
      (hoRawXfer H.M H.LSell reqMode H.qty) s.slot)
  c6B : Ctx s6 s6 d m pBuy (legPtrAt pBuy H.slotBuy)
    (hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) H.qty)
    (hoPostMkt kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
      H.execPrice)
    (hoPostHdrBuy kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
      H.execPrice s.slot)
    (hoPostLegBuy kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
      H.execPrice s.slot)

theorem ho_mid_exists {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    (qf : QuadFrame d m pSell pBuy) {s : SvmState}
    (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s) (P : HoPrefixState H) :
    Nonempty (HoMidState H P) := by
  let mk := readPubkey s H.mktKey
  let LBuy0 := lpAfterAlloc kind H.LBuy H.M.marketId mk
  let rawXfer := hoRawXfer H.M H.LSell reqMode H.qty
  let M3 := hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty
  have hInv1 := settleFullM_inv H.M H.HSell H.LSell
  have hInv2 := (lpSettleM_inv kind (settleFullM H.M H.HSell H.LSell) H.HBuy LBuy0).trans hInv1
  have hD3 := debitedMkt_inv (lpSettleM kind (settleFullM H.M H.HSell H.LSell) H.HBuy LBuy0)
    (settleFullL H.M H.HSell H.LSell 0) rawXfer
  have hMark3 : M3.markPrice = H.M.markPrice := hD3.2.2.2.2.2.2.1.trans hInv2.mark
  have hIm3 : M3.imBps = H.M.imBps := hD3.2.2.2.2.2.2.2.1.trans hInv2.im
  have hMm3 : M3.mmBps = H.M.mmBps := hD3.2.2.2.2.2.2.2.2.1.trans hInv2.mm
  have hClamp3 : true = true → H.execPrice ≠ 0 → H.execPrice ≠ M3.markPrice →
      M3.mmBps ≤ M3.imBps ∧
      floorMulDiv M3.markPrice.toNat (M3.imBps - M3.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat M3.markPrice.toNat ≤
        coreMaxSlipNat M3.markPrice.toNat M3.imBps.toNat M3.mmBps.toNat := by
    intro _ h0 hNe
    rw [hMark3] at hNe
    rw [hMark3, hIm3, hMm3]
    exact H.clampOk h0 hNe
  let D2 := lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
    H.HBuy LBuy0
  let LSell4 := reducedLegAdl (settleFullH H.M H.HSell H.LSell)
    (settleFullL H.M H.HSell H.LSell s.slot) M3 rawXfer s.slot
  let LBuy2 := lpSettleL kind (settleFullM H.M H.HSell H.LSell) H.HBuy LBuy0 s.slot
  obtain ⟨s5, hSpr, spSpr, hW45, hB45, hOthS5, hOthB5, c5S, c5B⟩ :
      ∃ s5, (if reqMode == 2 then applyExecSpread m pBuy pSell H.qty H.execPrice
        else applyExecSpread m pSell pBuy H.qty H.execPrice) P.s4 = .ok () s5 ∧
      StackStep P.s4 s5 24 ∧ MemStackOr P.s4 s5 (QuadWall d m pSell pBuy) ∧
      Below P.s4 s5 (QuadWall d m pSell pBuy) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s5 (legPtrAt pSell j) = Leg.read P.s4 (legPtrAt pSell j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s5 (legPtrAt pBuy j) = Leg.read P.s4 (legPtrAt pBuy j)) ∧
      Ctx s5 s5 d m pSell (legPtrAt pSell H.slotSell) D2 M3
        (hoPostHdrSell kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice s.slot)
        LSell4 ∧
      Ctx s5 s5 d m pBuy (legPtrAt pBuy H.slotBuy) D2 M3
        (hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy LBuy0)
          reqMode H.qty H.execPrice H.M.markPrice) LBuy2 := by
    rcases H.modeValid with rfl | rfl
    · obtain ⟨s5, hS, spS, hW, hOB, hOS, cB5, cS5⟩ := applyExecSpread_exists qf.swap H.hiBuy H.hiSell
        H.qty H.execPrice true P.c4B P.c4S (P.room4.mono (by omega)) hClamp3 (hMark3 ▸ H.sprBound)
        (fun h0 hgt => hMark3 ▸ H.sprPayBuy h0 (Or.inl ⟨rfl, hMark3 ▸ hgt⟩))
        (fun h0 hgt => hMark3 ▸ H.sprRecvSell h0 (Or.inl ⟨rfl, hMark3 ▸ hgt⟩))
        (fun h0 hlt => hMark3 ▸ H.sprPaySell h0 (Or.inl ⟨rfl, hMark3 ▸ hlt⟩))
        (fun h0 hlt => hMark3 ▸ H.sprRecvBuy h0 (Or.inl ⟨rfl, hMark3 ▸ hlt⟩))
      have bX := applyExecSpread_belowSp qf.swap (P.room4.mono (by omega)) hS
      refine ⟨s5, hS, spS.mono (by omega), MemStackOr.weaken (fun _ => wall_swap) hW,
        Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩, hOS, hOB,
        ⟨cS5.rd, cS5.rm, cS5.rh.trans (by
          unfold hoPostHdrSell hoSpreadSellH applySpreadToLongHdr
          change (if H.execPrice = 0 ∨ H.execPrice = M3.markPrice then _ else _) = _
          rw [hMark3]
          rfl), cS5.rl, MemStackOr.refl _ _⟩,
        ⟨cB5.rd, cB5.rm, cB5.rh.trans (by
          unfold hoSpreadBuyH applySpreadToShortHdr
          change (if H.execPrice = 0 ∨ H.execPrice = M3.markPrice then _ else _) = _
          rw [hMark3]
          rfl), cB5.rl, MemStackOr.refl _ _⟩⟩
    · obtain ⟨s5, hS, spS, hW, hOS, hOB, cS5, cB5⟩ := applyExecSpread_exists qf H.hiSell H.hiBuy
        H.qty H.execPrice true P.c4S P.c4B (P.room4.mono (by omega)) hClamp3 (hMark3 ▸ H.sprBound)
        (fun h0 hgt => hMark3 ▸ H.sprPaySell h0 (Or.inr ⟨rfl, hMark3 ▸ hgt⟩))
        (fun h0 hgt => hMark3 ▸ H.sprRecvBuy h0 (Or.inr ⟨rfl, hMark3 ▸ hgt⟩))
        (fun h0 hlt => hMark3 ▸ H.sprPayBuy h0 (Or.inr ⟨rfl, hMark3 ▸ hlt⟩))
        (fun h0 hlt => hMark3 ▸ H.sprRecvSell h0 (Or.inr ⟨rfl, hMark3 ▸ hlt⟩))
      have bX := applyExecSpread_belowSp qf (P.room4.mono (by omega)) hS
      refine ⟨s5, hS, spS.mono (by omega), hW, ⟨bX.mem, bX.stack.2⟩, hOS, hOB,
        ⟨cS5.rd, cS5.rm, cS5.rh.trans (by
          unfold hoPostHdrSell hoSpreadSellH applySpreadToShortHdr
          change (if H.execPrice = 0 ∨ H.execPrice = M3.markPrice then _ else _) = _
          rw [hMark3]
          rfl), cS5.rl, MemStackOr.refl _ _⟩,
        ⟨cB5.rd, cB5.rm, cB5.rh.trans (by
          unfold hoSpreadBuyH applySpreadToLongHdr
          change (if H.execPrice = 0 ∨ H.execPrice = M3.markPrice then _ else _) = _
          rw [hMark3]
          rfl), cB5.rl, MemStackOr.refl _ _⟩⟩
  have room5 : StackRoom s5 712 := spSpr.room_after P.room4
  obtain ⟨s5a, hFeeComp, spFee, mFee, bFee0⟩ := computeMarginReq_exists H.qty H.M.markPrice
    H.M.tradeFeeBps s5 (room5.mono (by omega)) H.feeNotBound H.feeValBound
  have room5a : StackRoom s5a 696 := spFee.room_after room5
  have bFee : Below s5 s5a (QuadWall d m pSell pBuy) := Below.weaken (fun _ h => h.elim) bFee0
  have c5aS := c5S.stackOnly (qf.pfL.leg H.hiSell) mFee
  have c5aB := c5B.stackOnly (qf.pfS.leg H.hiBuy) mFee
  obtain ⟨s5b, hFeeStep, sp5b, hW5ab, hB5ab, hOthS5b, hOthB5b, c5bS, c5bB⟩ :=
    fee_step_exists qf H ⟨c5aS.rd, c5aS.rm, c5aS.rh, c5aS.rl, MemStackOr.refl _ _⟩
      ⟨c5aB.rd, c5aB.rm, c5aB.rh, c5aB.rl, MemStackOr.refl _ _⟩
  have room5b : StackRoom s5b 696 := room5a.of_sp_eq sp5b
  have hOpenTarget : hoTargetSide reqMode ≠ SIDE_FLAT := by
    unfold hoTargetSide
    split
    · decide
    · decide
  obtain ⟨hRedPos, _, _, _⟩ := sideRedVal_props H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
  have hBuyPos : 0 < LBuy0.rawBasis.toNat + rawXfer.toNat :=
    Nat.lt_of_lt_of_le hRedPos (Nat.le_add_left _ _)
  obtain ⟨s6, hCred, c6B_raw⟩ : ∃ s6,
      creditLegRaw m pBuy H.slotBuy (hoTargetSide reqMode) rawXfer s.slot s5b = .ok () s6 ∧
      Ctx s5b s6 d m pBuy (legPtrAt pBuy H.slotBuy)
        (hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy mk H.qty)
        (hoPostMkt kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice)
        (hoPostHdrBuy kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice s.slot)
        (hoPostLegBuy kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice s.slot) := by
    cases kind with
    | unalloc =>
      obtain ⟨s6, nM, nI, hC, hnM, hnI, c6⟩ := creditLegRaw_exists qf.pfS H.hiBuy s.slot
        (hoTargetSide reqMode) rawXfer c5bB (room5b.mono (by omega)) rfl hOpenTarget
        (H.cntBuy (by decide)) H.rawBuyOvf hBuyPos H.fitsCredBuy
      have hNmW : nM = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
      have hNiW : nI = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
      exact ⟨s6, hC, c6.cc rfl rfl (by
        rw [hNmW, hNiW]
        rfl) (by
        rw [hNmW, hNiW]
        rfl)⟩
    | flat =>
      obtain ⟨s6, nM, nI, hC, hnM, hnI, c6⟩ := creditLegRaw_exists qf.pfS H.hiBuy s.slot
        (hoTargetSide reqMode) rawXfer c5bB (room5b.mono (by omega)) H.lpSide hOpenTarget
        (H.cntBuy (by decide)) H.rawBuyOvf hBuyPos H.fitsCredBuy
      have hNmW : nM = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
      have hNiW : nI = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
      exact ⟨s6, hC, c6.cc rfl rfl (by
        rw [hNmW, hNiW]
        rfl) (by
        rw [hNmW, hNiW]
        rfl)⟩
    | sameSide =>
      have hSideNe : (lpSettleL .sameSide (settleFullM H.M H.HSell H.LSell) H.HBuy
          (lpAfterAlloc .sameSide H.LBuy H.M.marketId mk) s.slot).side ≠ SIDE_FLAT := by
        change H.LBuy.side ≠ SIDE_FLAT
        rw [H.lpSide.1]
        exact hOpenTarget
      obtain ⟨s6, nM, nI, hC, hnM, hnI, c6⟩ := creditLegRaw_sameSide_exists qf.pfS H.hiBuy s.slot
        (hoTargetSide reqMode) rawXfer c5bB (room5b.mono (by omega)) hSideNe H.rawBuyOvf hBuyPos
        H.fitsCredBuy
      have hNmW : nM = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
      have hNiW : nI = UInt64.ofNat (newMarginNat _ _ _) :=
        UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
      exact ⟨s6, hC, c6.cc rfl rfl (by
        rw [hNmW, hNiW]
        rfl) (by
        rw [hNmW, hNiW]
        rfl)⟩
  have spCred := creditLegRaw_stack qf.pfS H.hiBuy s5b s6 (room5b.mono (by omega)) hCred
  have bCred := creditLegRaw_belowSp qf.pfS H.hiBuy (room5b.mono (by omega)) hCred
  have hW5b6 := op17_wall_of_ctx (qf.pfS.leg H.hiBuy) c6B_raw
  have c6S := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy c6B_raw c5bS
  have hSp46 : StackStep P.s4 s6 80 := by
    rcases spSpr with ⟨a1, b1⟩
    rcases spFee with ⟨a2, b2⟩
    rcases spCred with ⟨a3, b3⟩
    have hsp5b : s5b.stackSp.toNat = s5a.stackSp.toNat := congrArg UInt64.toNat sp5b
    rw [hsp5b] at a3 b3
    exact ⟨by omega, by omega⟩
  exact ⟨⟨s5, s5a, s5b, s6, hSpr, c5S.rm, hFeeComp, hFeeStep, hCred,
    ((hW45.trans_same (MemStackOr.weaken (fun _ h => h.elim) mFee)).trans_same hW5ab).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiBuy) hW5b6),
    ((hB45.trans bFee).trans hB5ab).trans
      (Below.weaken (fun _ hx => hx.elim (fun hm => Or.inr (Or.inl hm))
        (fun hp => Or.inr (Or.inr (Or.inr hp)))) bCred),
    hSp46, spCred.room_after room5b,
    fun j hj _ => (foreign_leg qf.swap H.hiBuy hj hW5b6).trans ((hOthS5b j hj).trans
      ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl mFee fun _ _ h => h).trans (hOthS5 j hj))),
    fun j hj hne => (Ctx.other_leg qf.pfS H.hiBuy hj hne.symm c6B_raw).trans ((hOthB5b j hj hne).trans
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl mFee fun _ _ h => h).trans (hOthB5 j hj))),
    ⟨c6S.rd, c6S.rm, c6S.rh, c6S.rl, MemStackOr.refl _ _⟩,
    ⟨c6B_raw.rd, c6B_raw.rm, c6B_raw.rh, c6B_raw.rl, MemStackOr.refl _ _⟩⟩⟩

end Percolator.Verify.TypedOp23LpGrowMid

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowMid."
