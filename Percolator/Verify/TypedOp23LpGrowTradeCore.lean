import Percolator.Verify.TypedOp23LpGrowRun
import Percolator.Verify.TypedOp23LpGrowSpMeta

/-!
**Deliverable 1a (`tradeCore` `mode = 2` Long->Long and `mode = 3` Short->Short)**:
Post-ADL (`0 < oiSide ≤ rawSide`), multi-leg constructive forward existence for
`Core.Kernels.tradeCore` (`mode = 2` and `mode = 3`) covering Case A (LP open from
flat/unallocated) and Case B (LP grow same-side) WITHOUT `entryK = kSide` or `posPnl = 0`
assumptions, returning exact `LpGrowTradeOutcome`, `SpMeta`, and sibling-leg preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowTradeCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall legPtrAt_inSpan_pfl)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledStep
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23LpGrowSpMeta
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowPrims
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowInv
open Percolator.Verify.TypedOp23LpGrowStep Percolator.Verify.TypedOp23LpGrowMid
open Percolator.Verify.TypedOp23LpGrowRun

private theorem hoPostLegBuy_basics (kind : LpStartKind) (M : Market) (HS HB : PortfolioHeader)
    (LS LB : Leg) (mk : Pubkey) (mode : UInt8) (qty px curSlot : UInt64)
    (hHit : kind ≠ .unalloc → LB.active = 1)
    (hSame : kind = .sameSide → LB.side = hoTargetSide mode) :
    let Lpost := hoPostLegBuy kind M HS HB LS LB mk mode qty px curSlot
    let LBuy0 := lpAfterAlloc kind LB M.marketId mk
    Lpost.active = 1 ∧ Lpost.side = hoTargetSide mode ∧
    Lpost.rawBasis = LBuy0.rawBasis + hoRawXfer M LS mode qty := by
  cases kind with
  | unalloc => exact ⟨rfl, rfl, rfl⟩
  | flat => exact ⟨hHit (by decide), rfl, rfl⟩
  | sameSide => exact ⟨hHit (by decide), hSame rfl, rfl⟩

/-- **Deliverable 1a (`tradeCore` `mode = 2` Long->Long and `mode = 3` Short->Short)**:
    Post-ADL, multi-leg, arbitrary unsettled PnL (`entryK ≠ kSide`, `posPnl ≥ 0`), covering Case A
    (LP open from flat/unallocated) and Case B (LP grow same-side), returning exact
    `LpGrowTradeOutcome`, `SpMeta`, and sibling-leg preservation. -/
theorem tradeCore_mode23_lpGrow_exists {kind : LpStartKind} {reqMode : UInt8}
    {d m pSell pBuy args : Ptr} (qf : QuadFrame d m pSell pBuy) {s : SvmState}
    (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s) :
    ∃ sPost, tradeCore d m pSell pBuy args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSell pBuy) ∧
      Below s sPost (QuadWall d m pSell pBuy) ∧
      StackStep s sPost 960 ∧
      SpMeta s sPost ∧
      LpGrowTradeOutcome kind d m pSell pBuy (readPubkey s H.mktKey) reqMode H.qty H.execPrice
        s.slot H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt pSell j) = Leg.read s (legPtrAt pSell j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
        Leg.read sPost (legPtrAt pBuy j) = Leg.read s (legPtrAt pBuy j)) := by
  let mk := readPubkey s H.mktKey
  let rawXfer := hoRawXfer H.M H.LSell reqMode H.qty
  let M3 := hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty
  have hInv6 := hoPostMkt_oi_inv kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice
  obtain ⟨P⟩ := ho_prefix_exists qf H
  obtain ⟨Q⟩ := ho_mid_exists qf H P
  have hW06 : MemStackOr s Q.s6 (QuadWall d m pSell pBuy) := P.hW04.trans_same Q.hW46
  have hB06 : Below s Q.s6 (QuadWall d m pSell pBuy) := P.hB04.trans Q.hB46
  have hOthS6 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
      Leg.read Q.s6 (legPtrAt pSell j) = Leg.read s (legPtrAt pSell j) :=
    fun j hj hne => (Q.hOthS6 j hj hne).trans (P.hOthS4 j hj hne)
  have hOthB6 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
      Leg.read Q.s6 (legPtrAt pBuy j) = Leg.read s (legPtrAt pBuy j) :=
    fun j hj hne => (Q.hOthB6 j hj hne).trans (P.hOthB4 j hj hne)
  obtain ⟨fitB, covB, liveB⟩ := H.multiGateBuy Q.s6 hB06 Q.c6B.rh Q.c6B.rl Q.c6B.rm hOthB6
  obtain ⟨s7, hImB, hB67, hSp67, hM67⟩ := requirePortfolioIm_multi_below pBuy H.freshCtx s.slot Q.s6
    qf.pfS.vp H.freshNz (Q.room6.mono (by omega)) liveB (Q.c6B.rh.symm ▸ fitB) (Q.c6B.rh.symm ▸ covB)
  have room7 : StackRoom s7 336 := hSp67.room_after Q.room6
  have hB07 : Below s s7 (QuadWall d m pSell pBuy) := hB06.trans (Below.weaken (fun _ h => h.elim) hB67)
  have hQ7 := stackOnly_quad qf H.hiSell H.hiBuy Q.c6S Q.c6B hM67
  have hOthS7 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
      Leg.read s7 (legPtrAt pSell j) = Leg.read s (legPtrAt pSell j) :=
    fun j hj hne => (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hM67 fun _ _ h => h).trans
      (hOthS6 j hj hne)
  obtain ⟨s8, hImS, hB78, hSp78, hM78⟩ : ∃ s8,
      (if (H.execPrice != 0 && H.execPrice != H.M.markPrice) = true then
        if hoSellerPaid reqMode H.execPrice H.M.markPrice = true then
          requirePortfolioIm pSell H.freshCtx s.slot else pure ()
      else pure ()) s7 = .ok () s8 ∧
      Below s7 s8 (fun _ => False) ∧ StackStep s7 s8 320 ∧ MemStackOr s7 s8 (fun _ => False) := by
    by_cases hOff : (H.execPrice != 0 && H.execPrice != H.M.markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      simp only [hOff, ↓reduceIte]
      by_cases hPd : hoSellerPaid reqMode H.execPrice H.M.markPrice = true
      · simp only [hPd, ↓reduceIte]
        obtain ⟨fitS, covS, liveS⟩ := H.multiGateSell (bne_iff_ne.mp h0b) (bne_iff_ne.mp hmb) hPd
          s7 hB07 hQ7.2.2.1 hQ7.2.2.2.2.1 hQ7.2.1 hOthS7
        obtain ⟨s8, hReq, hB, hSp, hM⟩ := requirePortfolioIm_multi_below pSell H.freshCtx s.slot s7
          qf.pfL.vp H.freshNz (room7.mono (by omega)) liveS
          (hQ7.2.2.1.symm ▸ fitS) (hQ7.2.2.1.symm ▸ covS)
        exact ⟨s8, hReq, hB, hSp, hM⟩
      · rw [ite_eq_right hPd]
        exact ⟨s7, rfl, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, StackStep.refl _ _, MemStackOr.refl _ _⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s7, rfl, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, StackStep.refl _ _, MemStackOr.refl _ _⟩
  have hQ8 := stackOnly_quad qf H.hiSell H.hiBuy Q.c6S Q.c6B (hM67.trans_same hM78)
  obtain ⟨sPost, hFree⟩ := op17_freeLeg_total pSell H.slotSell s8
  have rel := release_effect (qf.pfL.leg H.hiSell).vl hFree
  obtain ⟨hB89, hW89⟩ := below_release (W := QuadWall d m pSell pBuy)
    (fun _ hx => Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL H.hiSell hx)))) rel
  obtain ⟨_, _, _, hOthFree, hHS9, hD9, hM9⟩ :=
    freeLegIfEmpty_spec qf.pfL H.slotSell H.hiSell s8 sPost hFree
  obtain ⟨_, hRedLe, _, _⟩ := sideRedVal_props H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
  have hSell9 : Leg.read sPost (legPtrAt pSell H.slotSell) =
      hoPostLegSell kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty s.slot :=
    freeLeg_settled_eq qf.pfL H.hiSell hRedLe hQ8.2.2.2.2.1 hFree
  have hBuyUnch : AccMemUnchanged s8 sPost pBuy PflOff.size :=
    fun x hx => (rel.memory x fun hw =>
      not_inSpan_of_spansDisjoint qf.disjLS hx (legPtrAt_inSpan_pfl qf.pfL H.hiSell hw)).symm
  have hHB9 : PortfolioHeader.read sPost pBuy = PortfolioHeader.read s8 pBuy :=
    (TypedKernelInvPfl.portfolioReads qf.pfS.vp hBuyUnch).1
  have hLB9 : Leg.read sPost (legPtrAt pBuy H.slotBuy) = Leg.read s8 (legPtrAt pBuy H.slotBuy) :=
    (TypedKernelInvPfl.portfolioReads qf.pfS.vp hBuyUnch).2 H.slotBuy H.hiBuy
  have hRunCore : tradeCore d m pSell pBuy args s = .ok () sPost :=
    ho_runCore_ok H P Q hImB hImS hFree
  have hSp09 : StackStep s sPost 960 := by
    have hSp06 : StackStep s Q.s6 304 := (P.hSp04.trans Q.hSp46).mono (by omega)
    have hSp68 : StackStep Q.s6 s8 640 := (hSp67.trans hSp78).mono (by omega)
    exact (StackStep.of_sp (hSp06.trans hSp68) rel.stack).mono (by omega)
  have hMeta : SpMeta s sPost := tradeCore_mode23_spMeta
    (H.modeValid.elim (fun h => Or.inl ((H.modeRead rfl).trans h)) (fun h => Or.inr ((H.modeRead rfl).trans h)))
    hRunCore
  have hBuyBas := hoPostLegBuy_basics kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty
    H.execPrice s.slot (fun hne => (H.lpHit hne).2.2) (fun h => by
      subst h
      exact H.lpSide.1)
  have hSellBas := postCloseLeg_basis (settleFullH H.M H.HSell H.LSell)
    (settleFullL H.M H.HSell H.LSell s.slot) M3 rawXfer s.slot
  refine ⟨sPost, hRunCore,
    ((hW06.trans_same (MemStackOr.weaken (fun _ h => h.elim) (hM67.trans_same hM78))).trans_same hW89),
    ((hB07.trans (Below.weaken (fun _ h => h.elim) hB78)).trans hB89),
    hSp09, hMeta,
    ⟨hD9.trans hQ8.1, hM9.trans hQ8.2.1, hHS9.trans hQ8.2.2.1, hHB9.trans hQ8.2.2.2.1,
      hSell9, hLB9.trans hQ8.2.2.2.2.2,
      (hM9.trans hQ8.2.1) ▸ hInv6.1, (hM9.trans hQ8.2.1) ▸ hInv6.2.1,
      (hM9.trans hQ8.2.1) ▸ hInv6.2.2.1, (hM9.trans hQ8.2.1) ▸ hInv6.2.2.2.1,
      (hM9.trans hQ8.2.1) ▸ hInv6.2.2.2.2.1, (hM9.trans hQ8.2.1) ▸ hInv6.2.2.2.2.2.1,
      fun hEq => hSell9 ▸ hSellBas.1 hEq,
      fun hLt => ⟨hSell9 ▸ hSellBas.2 hLt, by
        rw [hSell9]
        unfold hoPostLegSell postCloseLeg
        have hNe : rawXfer ≠ H.LSell.rawBasis := UInt64.ne_of_lt hLt
        have hN1 : ¬ ((settleFullL H.M H.HSell H.LSell s.slot).active ≠ 0 ∧
            rawXfer = (settleFullL H.M H.HSell H.LSell s.slot).rawBasis ∧
            (settleFullL H.M H.HSell H.LSell s.slot).posPnl = 0) := fun h => hNe h.2.1
        rw [ite_eq_right hN1]
        unfold reducedLegAdl debitedLeg
        have hN2 : ¬ ((settleFullL H.M H.HSell H.LSell s.slot).rawBasis = rawXfer) :=
          fun h => hNe h.symm
        rw [ite_eq_right hN2]
        exact H.sideSell⟩,
      (hLB9.trans hQ8.2.2.2.2.2) ▸ hBuyBas.1,
      (hLB9.trans hQ8.2.2.2.2.2) ▸ hBuyBas.2.1,
      (hLB9.trans hQ8.2.2.2.2.2) ▸ hBuyBas.2.2⟩,
    fun j hj hne => (hOthFree j hj hne).trans
      ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl (hM67.trans_same hM78) fun _ _ h => h).trans
        (hOthS6 j hj hne)),
    fun j hj hne => ((TypedKernelInvPfl.portfolioReads qf.pfS.vp hBuyUnch).2 j hj).trans
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl (hM67.trans_same hM78) fun _ _ h => h).trans
        (hOthB6 j hj hne))⟩

end Percolator.Verify.TypedOp23LpGrowTradeCore

#print axioms Percolator.Verify.TypedOp23LpGrowTradeCore.tradeCore_mode23_lpGrow_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowTradeCore."
