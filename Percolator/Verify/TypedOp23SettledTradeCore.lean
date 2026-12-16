import Percolator.Verify.TypedOp23SettledStep

/-!
Post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg constructive forward existence for
`Core.Kernels.tradeCore` (`mode = 1`) WITHOUT `entryK = kSide` or `posPnl = 0` restrictions,
returning exact `SettledTradeOutcome` (Dex, Market, BOTH PortfolioHeaders, BOTH Legs, exact
capital/lockedMm/posPnl/spread/total-equity deltas) and sibling-leg preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledTradeCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall legPtrAt_inSpan_pfl)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledDeltas
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledStep

/-- Post-ADL multi-leg `tradeCore` (`mode = 1`) forward existence WITHOUT `entryK = kSide` or
    `posPnl = 0`, returning exact `SettledTradeOutcome` and sibling-leg preservation. -/
theorem tradeCore_mode1_settled_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : SettledMultiMode1Hyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Below s sPost (QuadWall d m pL pS) ∧
      StackStep s sPost 688 ∧
      SettledTradeOutcome d m pL pS H.qty H.execPrice s.slot H.D H.M H.HL H.HS H.LL H.LS
        H.slotL H.slotS sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL → Leg.read sPost (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS → Leg.read sPost (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  let M1 := settleFullM H.M H.HL H.LL
  let M2 := settleFullM M1 H.HS H.LS
  let M3 := postTradeMkt H.M H.HL H.HS H.LL H.LS H.qty
  have hInv1 := settleFullM_inv H.M H.HL H.LL
  have hInv2 := (settleFullM_inv M1 H.HS H.LS).trans hInv1
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead rfl
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    · simp [h]
    · simp [h]
  obtain ⟨P⟩ := settled_spread_prefix_exists qf H
  have hRedLEq : P.redL = redL := P.hRedL
  have hRedSEq : P.redS = redS := P.hRedS
  have hM3Eq : P.M3 = M3 := P.hM3
  have hM3F := reducedMktAdl_fields M2 H.LL H.LS H.qty redL redS
  have hMarkEq : M3.markPrice = H.M.markPrice := hM3F.2.2.2.2.2.2.1.trans hInv2.mark
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != M3.markPrice) = true then
        if H.execPrice > M3.markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) P.s5 = .ok () s6 ∧
      Below P.s5 s6 (fun _ => False) ∧ StackStep P.s5 s6 320 ∧ MemStackOr P.s5 s6 (fun _ => False) ∧
      Dex.read s6 d = postTradeDex H.D H.M H.HL H.HS H.LL H.LS ∧ Market.read s6 m = M3 ∧
      PortfolioHeader.read s6 pL = postTradeHdrL H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot ∧
      PortfolioHeader.read s6 pS = postTradeHdrS H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLegAdl (settleFullH H.M H.HL H.LL) (settleFullL H.M H.HL H.LL s.slot) M3 redL s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLegAdl (settleFullH M1 H.HS H.LS) (settleFullL M1 H.HS H.LS s.slot) M3 redS s.slot := by
    have c5S_M := P.c5S
    have c5L_M := P.c5L
    rw [hM3Eq, hRedSEq] at c5S_M
    rw [hM3Eq, hRedLEq] at c5L_M
    by_cases hOff : (H.execPrice != 0 && H.execPrice != M3.markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hMarkEq ▸ bne_iff_ne.mp hmb
      have hNz : H.freshCtx ≠ 0 := H.freshNz h0 hne
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > M3.markPrice
      · simp only [hGt, ↓reduceIte]
        obtain ⟨fit, cover, live⟩ :=
          H.multiGateS h0 (hMarkEq ▸ hGt) P.s5 P.hB05 c5S_M.rh c5S_M.rl c5S_M.rm P.hOtherS5
        obtain ⟨s6, hReq, hB6, hSp6, hM6⟩ := requirePortfolioIm_multi_below pS H.freshCtx s.slot P.s5
          qf.pfS.vp hNz (P.room5.mono (by omega)) live (c5S_M.rh.symm ▸ fit) (c5S_M.rh.symm ▸ cover)
        exact ⟨s6, hReq, hB6, hSp6, hM6, stackOnly_quad qf H.hiL H.hiS c5L_M c5S_M hM6⟩
      · simp only [hGt, ↓reduceIte]
        have hLt' : H.execPrice < H.M.markPrice := UInt64.lt_iff_toNat_lt.mpr (by
          have := UInt64.le_iff_toNat_le.mp (hMarkEq ▸ UInt64.not_lt.mp hGt)
          have : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          omega)
        obtain ⟨fit, cover, live⟩ :=
          H.multiGateL h0 hLt' P.s5 P.hB05 c5L_M.rh c5L_M.rl c5L_M.rm P.hOtherL5
        obtain ⟨s6, hReq, hB6, hSp6, hM6⟩ := requirePortfolioIm_multi_below pL H.freshCtx s.slot P.s5
          qf.pfL.vp hNz (P.room5.mono (by omega)) live (c5L_M.rh.symm ▸ fit) (c5L_M.rh.symm ▸ cover)
        exact ⟨s6, hReq, hB6, hSp6, hM6, stackOnly_quad qf H.hiL H.hiS c5L_M c5S_M hM6⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨P.s5, rfl, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, ⟨Nat.sub_le _ _, Nat.le_refl _⟩,
        MemStackOr.refl _ _, c5L_M.rd, c5S_M.rm, c5L_M.rh, c5S_M.rh, c5L_M.rl, c5S_M.rl⟩
  obtain ⟨s6, hImRun, hB56, hSp56, hM56, hD6, hM6, hHL6, hHS6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  have relL := release_effect fL.vl hFreeL
  obtain ⟨hB67, hW67⟩ := below_release (W := QuadWall d m pL pS)
    (fun _ hx => Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL H.hiL hx)))) relL
  obtain ⟨_, _, _, hOthL7, hHL7, hD7, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  have relS := release_effect fS.vl hFreeS
  obtain ⟨hB78, hW78⟩ := below_release (W := QuadWall d m pL pS)
    (fun _ hx => Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS H.hiS hx)))) relS
  obtain ⟨_, _, _, hOthS8, hHS8, hD8, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hPflS_7 (x : Ptr) (hx : inSpan pS PflOff.size x) : s7.mem x = s6.mem x :=
    relL.memory x fun h => not_inSpan_of_spansDisjoint qf.disjLS hx (legPtrAt_inSpan_pfl qf.pfL H.hiL h)
  have hPflL_8 (x : Ptr) (hx : inSpan pL PflOff.size x) : s8.mem x = s7.mem x :=
    relS.memory x fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx
      (legPtrAt_inSpan_pfl qf.pfS H.hiS h)
  have hHS7 : PortfolioHeader.read s7 pS = PortfolioHeader.read s6 pS :=
    PortfolioHeader.read_eq_of_mem_agree fS.vp fun x hx =>
      (hPflS_7 x (AbstractLiqMode1ExistsA.hdr_pfl hx)).symm
  have hHL8 : PortfolioHeader.read s8 pL = PortfolioHeader.read s7 pL :=
    PortfolioHeader.read_eq_of_mem_agree fL.vp fun x hx =>
      (hPflL_8 x (AbstractLiqMode1ExistsA.hdr_pfl hx)).symm
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_mem_agree fS.vl fun x hx => (hPflS_7 x (legPtrAt_inSpan_pfl qf.pfS H.hiS hx)).symm
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_mem_agree fL.vl fun x hx => (hPflL_8 x (legPtrAt_inSpan_pfl qf.pfL H.hiL hx)).symm
  have hSp08 : StackStep s s8 688 := stackStep_combine P.hSp05 hSp56 relL.stack relS.stack (by decide)
  have hKeyCk : readPubkey P.sCk H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using
      P.hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hReqMktL : Leg.require_market (legPtrAt pL H.slotL) H.mktKey PErr.marketMismatch P.sCk = .ok () P.sCk :=
    (Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market P.cLCk.rl).trans (H.mktKeyL.trans hKeyCk.symm), rfl⟩
  have hReqMktS : Leg.require_market (legPtrAt pS H.slotS) H.mktKey PErr.marketMismatch P.sCk = .ok () P.sCk :=
    (Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market P.cSCk.rl).trans (H.mktKeyS.trans hKeyCk.symm), rfl⟩
  have hSidesOk : (H.LL.side == SIDE_LONG && H.LS.side == SIDE_SHORT) = true := by
    rw [H.sideL, H.sideS]
    rfl
  have hMark5 : Market.get_markPrice m P.s5 = .ok M3.markPrice P.s5 := by
    rw [← hM3Eq]
    exact fieldRun Market.markPrice P.c5S.rm
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      simp [TradeArgs.get_mktKey, loadU64, rawLoadU64, hMk])
      (bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
        simp [TradeArgs.get_mode, loadU8, rawLoadU8, hMd])
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
        simp [TradeArgs.get_allowWideClose, loadU8, rawLoadU8, hAw])
      (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
        simp [TradeArgs.get_qty, loadU64, rawLoadU64, hQy])
      (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
        simp [TradeArgs.get_execPrice, loadU64, rawLoadU64, hPx])
      (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
        simp [TradeArgs.get_freshCtx, loadU64, rawLoadU64, hFc])
      (bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm)
      (bind_step P.hClk (bind_step (fieldRun Market.marketId P.cLCk.rm) ?_)))))))))
    simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ((1 : UInt8) == 1) = true from rfl]
    refine bind_step (guard hStOk) (bind_step P.hFindL (bind_step P.hFindS
      (bind_step (guard (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, TypedAdlTradeStep.c_max]
        exact ⟨H.hiL, H.hiS⟩))
      (bind_step hReqMktL (bind_step hReqMktS (bind_step (fieldRun Leg.side P.cLCk.rl)
      (bind_step (fieldRun Leg.side P.cSCk.rl) (bind_step (guard hSidesOk)
      (bind_step P.hSetL (bind_step P.hSetS (bind_step (fieldRun Market.oiLong P.c3L.rm)
      (bind_step (fieldRun Market.oiShort P.c3L.rm) (bind_step (fieldRun Leg.rawBasis P.c3L.rl)
      (bind_step (fieldRun Leg.rawBasis P.c3S.rl) (bind_step (fieldRun Market.rawBasisLong P.c3L.rm)
      (bind_step (fieldRun Market.rawBasisShort P.c3L.rm) (bind_step P.hCapL (bind_step P.hCapS
      (bind_step P.hBilat (bind_step P.hSpr (bind_step hMark5 ?_)))))))))))))))))))))
    by_cases hOff : (H.execPrice != 0 && H.execPrice != M3.markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > M3.markPrice
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  have hLeL := (sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL).2.1
  have hLeS := (sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS).2.1
  have hPostL : Leg.read s8 (legPtrAt pL H.slotL) = postTradeLegL H.M H.HL H.HS H.LL H.LS H.qty s.slot :=
    hL8_eq.trans (freeLeg_settled_eq qf.pfL H.hiL hLeL hL6 hFreeL)
  have hPostS : Leg.read s8 (legPtrAt pS H.slotS) = postTradeLegS H.M H.HL H.HS H.LL H.LS H.qty s.slot :=
    freeLeg_settled_eq qf.pfS H.hiS hLeS (hS7_eq.trans hS6) hFreeS
  have hD8' : Dex.read s8 d = postTradeDex H.D H.M H.HL H.HS H.LL H.LS := hD8.trans (hD7.trans hD6)
  have hM8' : Market.read s8 m = M3 := hM8.trans (hM7.trans hM6)
  have hHL8' : PortfolioHeader.read s8 pL = postTradeHdrL H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot :=
    hHL8.trans (hHL7.trans hHL6)
  have hHS8' : PortfolioHeader.read s8 pS = postTradeHdrS H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot :=
    hHS8.trans (hHS7.trans hHS6)
  have hFitsRedLM3 : SyncFits (debitedLeg (settleFullL H.M H.HL H.LL s.slot) redL) M3
      (settleFullH H.M H.HL H.LL) := syncFits_debitedMkt H.fitsRedL
  obtain ⟨hDL1, hDL2, hDL3⟩ := postSide_exact_deltas H.D H.M M3 H.HL H.LL redL H.qty H.execPrice s.slot
    true H.settleL hFitsRedLM3 H.sprBound H.recvL H.payL
  obtain ⟨hDS1, hDS2, hDS3⟩ := postSide_exact_deltas (settleFullD H.D H.M H.HL H.LL) M1 M3 H.HS H.LS
    redS H.qty H.execPrice s.slot false H.settleS H.fitsRedS (hInv1.mark.symm ▸ H.sprBound)
    (fun h0 hlt => hInv1.mark.symm ▸ H.recvS h0 (hInv1.mark ▸ hlt))
    (fun h0 hgt => hInv1.mark.symm ▸ H.payS h0 (hInv1.mark ▸ hgt))
  rw [hInv1.mark] at hDS2 hDS3
  obtain ⟨hBL0, hBL1⟩ :=
    postCloseLeg_basis (settleFullH H.M H.HL H.LL) (settleFullL H.M H.HL H.LL s.slot) M3 redL s.slot
  obtain ⟨hBS0, hBS1⟩ := postCloseLeg_basis (settleFullH M1 H.HS H.LS) (settleFullL M1 H.HS H.LS s.slot) M3 redS s.slot
  refine ⟨s8, hRunCore,
    ((P.hW05.trans_same (MemStackOr.weaken (fun _ h => h.elim) hM56)).trans_same hW67).trans_same hW78,
    ((P.hB05.trans (Below.weaken (fun _ h => h.elim) hB56)).trans hB67).trans hB78, hSp08,
    ⟨hD8', hM8', hHL8', hHS8', hPostL, hPostS,
      hPostL ▸ hDL1, hHL8' ▸ hPostL ▸ hDL2, hHL8' ▸ hPostL ▸ hDL3,
      hPostS ▸ hDS1, hHS8' ▸ hPostS ▸ hDS2, hHS8' ▸ hPostS ▸ hDS3,
      fun h => hPostL ▸ hBL0 h, fun h => hPostL ▸ hBL1 h,
      fun h => hPostS ▸ hBS0 h, fun h => hPostS ▸ hBS1 h⟩,
    fun j hj hne => (Leg.read_eq_of_mem_agree (qf.pfL.leg hj).vl fun x hx =>
      (hPflL_8 x (legPtrAt_inSpan_pfl qf.pfL hj hx)).symm).trans
      ((hOthL7 j hj hne).trans ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hM56 fun _ _ h => h).trans
        (P.hOtherL5 j hj hne))),
    fun j hj hne => (hOthS8 j hj hne).trans ((Leg.read_eq_of_mem_agree (qf.pfS.leg hj).vl fun x hx =>
      (hPflS_7 x (legPtrAt_inSpan_pfl qf.pfS hj hx)).symm).trans
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hM56 fun _ _ h => h).trans
        (P.hOtherS5 j hj hne)))⟩

end Percolator.Verify.TypedOp23SettledTradeCore

#print axioms Percolator.Verify.TypedOp23SettledTradeCore.tradeCore_mode1_settled_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledTradeCore."
