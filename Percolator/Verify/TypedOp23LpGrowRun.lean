import Percolator.Verify.TypedOp23LpGrowMid

/-!
`tradeCore` `mode = 2/3` execution-trace assembly helper (`ho_runCore_ok`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowPrims Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowInv Percolator.Verify.TypedOp23LpGrowStep
open Percolator.Verify.TypedOp23LpGrowMid

theorem ho_runCore_ok {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    {s s7 s8 sPost : SvmState} (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s)
    (P : HoPrefixState H) (Q : HoMidState H P)
    (hImB : requirePortfolioIm pBuy H.freshCtx s.slot Q.s6 = .ok () s7)
    (hImS : (if (H.execPrice != 0 && H.execPrice != H.M.markPrice) = true then
        if hoSellerPaid reqMode H.execPrice H.M.markPrice = true then
          requirePortfolioIm pSell H.freshCtx s.slot else pure ()
      else pure ()) s7 = .ok () s8)
    (hFree : freeLegIfEmpty pSell H.slotSell s8 = .ok () sPost) :
    tradeCore d m pSell pBuy args s = .ok () sPost := by
  let mk := readPubkey s H.mktKey
  let rawXfer := hoRawXfer H.M H.LSell reqMode H.qty
  have hInv1 := settleFullM_inv H.M H.HSell H.LSell
  have hInv2 := (lpSettleM_inv kind (settleFullM H.M H.HSell H.LSell) H.HBuy
    (lpAfterAlloc kind H.LBuy H.M.marketId mk)).trans hInv1
  have hD3 := debitedMkt_inv (lpSettleM kind (settleFullM H.M H.HSell H.LSell) H.HBuy
    (lpAfterAlloc kind H.LBuy H.M.marketId mk)) (settleFullL H.M H.HSell H.LSell 0) rawXfer
  have hMark3 : (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty).markPrice =
      H.M.markPrice := hD3.2.2.2.2.2.2.1.trans hInv2.mark
  have hFee3 : (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty).tradeFeeBps =
      H.M.tradeFeeBps := hD3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    ((lpSettleM_tradeFee kind _ _ _).trans (settleFullM_tradeFee H.M H.HSell H.LSell))
  obtain ⟨hMk, hQy, hPx, hFc⟩ := H.argsRead
  have hB : (reqMode == 0) = false ∧ (reqMode == 1) = false ∧
      ((reqMode == 2) || (reqMode == 3)) = true := by
    rcases H.modeValid with rfl | rfl
    · decide
    · decide
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    · simp [h]
    · simp [h]
  have hOrac : (if H.M.status == STATUS_ACTIVE then checkOracleFresh m s.slot else pure ()) P.sCk =
      .ok () P.sCk := by
    by_cases hA : H.M.status = STATUS_ACTIVE
    · simp only [hA, beq_self_eq_true, ↓reduceIte]
      exact checkOracleFresh_exists P.rmCk s.slot (H.oracleFresh hA)
    · simp only [beq_eq_false_iff_ne.mpr hA, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hMkCk : readPubkey P.sCk H.mktKey = mk := by
    simpa only [u64_add_0] using
      P.hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hReqMk : Leg.require_market (legPtrAt pSell H.slotSell) H.mktKey PErr.marketMismatch P.sCk =
      .ok () P.sCk :=
    (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market P.rlCkS).trans (H.mktKeySell.trans hMkCk.symm), rfl⟩
  have hCapLeOi : sideCapVal (hoOiSide H.M reqMode) (hoRawSide H.M reqMode) H.LSell.rawBasis ≤
      hoOiSide H.M reqMode := by
    unfold sideCapVal
    split
    · split
      · exact UInt64.le_of_lt ‹_›
      · exact UInt64.le_refl _
    · dsimp only
      split
      · exact UInt64.le_of_lt ‹_›
      · exact UInt64.le_refl _
  have hOiLe : (hoOiSide H.M reqMode > 0 && H.qty ≤ hoOiSide H.M reqMode) = true := by
    have h1 : hoOiSide H.M reqMode > 0 := UInt64.lt_iff_toNat_lt.mpr H.oiPos
    have h2 : H.qty ≤ hoOiSide H.M reqMode := UInt64.le_trans H.qtyLeCap hCapLeOi
    simp [h1, h2]
  have hLoadOi : loadU64 m (if reqMode == 2 then Market.oiLongOff else Market.oiShortOff) P.sCk =
      .ok (hoOiSide H.M reqMode) P.sCk := by
    rcases H.modeValid with rfl | rfl
    · exact fieldRun Market.oiLong P.rmCk
    · exact fieldRun Market.oiShort P.rmCk
  have hLoadRaw : loadU64 m (if reqMode == 2 then Market.rawBasisLongOff else Market.rawBasisShortOff)
      P.sCk = .ok (hoRawSide H.M reqMode) P.sCk := by
    rcases H.modeValid with rfl | rfl
    · exact fieldRun Market.rawBasisLong P.rmCk
    · exact fieldRun Market.rawBasisShort P.rmCk
  have hBuySideOk : ((lpAfterAlloc kind H.LBuy H.M.marketId mk).side == SIDE_FLAT ||
      (lpAfterAlloc kind H.LBuy H.M.marketId mk).side == hoTargetSide reqMode) = true := by
    cases kind with
    | unalloc => rfl
    | flat => simp [lpAfterAlloc, H.lpSide]
    | sameSide => simp [lpAfterAlloc, H.lpSide.1]
  have hMark5 : Market.get_markPrice m Q.s5 = .ok H.M.markPrice Q.s5 := by
    have h : Market.get_markPrice m Q.s5 =
        .ok (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty).markPrice Q.s5 :=
      fieldRun Market.markPrice Q.rm5
    rwa [hMark3] at h
  have hFeeBps5 : Market.get_tradeFeeBps m Q.s5 = .ok H.M.tradeFeeBps Q.s5 := by
    have h : Market.get_tradeFeeBps m Q.s5 =
        .ok (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty).tradeFeeBps Q.s5 :=
      fieldRun Market.tradeFeeBps Q.rm5
    rwa [hFee3] at h
  unfold tradeCore
  rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
  refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
    simp [TradeArgs.get_mktKey, loadU64, rawLoadU64, hMk])
    (bind_step (show TradeArgs.get_mode args s = .ok reqMode s from by
      simp [TradeArgs.get_mode, loadU8, rawLoadU8, H.modeRead rfl])
    (bind_step (show TradeArgs.get_allowWideClose args s =
        .ok (s.readU8 (args + TradeArgs.allowWideCloseOff)) s from rfl)
    (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      simp [TradeArgs.get_qty, loadU64, rawLoadU64, hQy])
    (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      simp [TradeArgs.get_execPrice, loadU64, rawLoadU64, hPx])
    (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      simp [TradeArgs.get_freshCtx, loadU64, rawLoadU64, hFc])
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)))
    (bind_step (fieldRun Market.status H.cSell.rm) (bind_step P.hClk
    (bind_step (fieldRun Market.marketId P.rmCk) ?_)))))))))
  simp only [hB.1, hB.2.1, hB.2.2, Bool.false_eq_true, ↓reduceIte]
  refine bind_step (guard hStOk) ?_
  have hBody : ∀ k : SolanaM Unit, (k P.sCk = .ok () sPost) →
      (if (H.M.status == STATUS_ACTIVE) = true then checkOracleFresh m s.slot >>= fun _ => k else k)
        P.sCk = .ok () sPost := fun k hk => by
    by_cases hA : H.M.status = STATUS_ACTIVE
    · simp only [hA, beq_self_eq_true, ↓reduceIte] at hOrac ⊢
      exact bind_step hOrac hk
    · simp only [beq_eq_false_iff_ne.mpr hA, Bool.false_eq_true, ↓reduceIte]
      exact hk
  apply hBody
  refine bind_step hLoadOi (bind_step hLoadRaw (bind_step (guard hOiLe) (bind_step P.hFindS
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.hiSell)))
    (bind_step hReqMk (bind_step (fieldRun Leg.side P.rlCkS)
    (bind_step (guard (beq_iff_eq.mpr H.sideSell))
    (bind_step P.hAlloc (bind_step (fieldRun Leg.side P.rlAlB) (bind_step (guard hBuySideOk)
    (bind_step P.hSetS (bind_step P.hSetB
    (bind_step (fieldRun Leg.rawBasis P.rl3S) (bind_step P.hCap ?_))))))))))))))
  have hAfterR : ∀ k : SolanaM Unit, (k P.s3b = .ok () sPost) →
      (if H.LSell.rawBasis - rawXfer > 0 then
        legCloseCap (H.LSell.rawBasis - rawXfer) (hoOiSide H.M reqMode) (hoRawSide H.M reqMode) >>=
          fun v => SolanaM.require (v > 0) PErr.invalidParams >>= fun _ => k
       else k) P.s3a = .ok () sPost := fun k hk => by
    by_cases hR : H.LSell.rawBasis - hoRawXfer H.M H.LSell reqMode H.qty > 0
    · have hRc := P.hRemChk
      simp only [rawXfer, hR, ↓reduceIte] at hRc ⊢
      obtain ⟨v, s1, h1, h2⟩ := (bind_ok_iff ..).mp hRc
      exact bind_step h1 (bind_step h2 hk)
    · have hRc := P.hRemChk
      simp only [rawXfer, hR, ↓reduceIte] at hRc ⊢
      obtain ⟨-, hEq⟩ := (pure_ok_iff ..).mp hRc
      exact hEq ▸ hk
  apply hAfterR
  refine bind_step P.hDeb ?_
  have hAfterSp : ∀ k : SolanaM Unit, (k Q.s5 = .ok () sPost) →
      (if (reqMode == 2) = true then applyExecSpread m pBuy pSell H.qty H.execPrice >>= fun _ => k
       else applyExecSpread m pSell pBuy H.qty H.execPrice >>= fun _ => k) P.s4 = .ok () sPost :=
    fun k hk => by
      have hSp := Q.hSpr
      rcases H.modeValid with rfl | rfl
      · exact bind_step hSp hk
      · exact bind_step hSp hk
  apply hAfterSp
  refine bind_step hMark5 (bind_step hFeeBps5 (bind_step Q.hFeeComp ?_))
  have hAfterF : ∀ k : SolanaM Unit, (k Q.s5b = .ok () sPost) →
      (if hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0 then
        PortfolioHeader.get_capital pBuy >>= fun cBuy =>
        SolanaM.require (cBuy ≥ hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) PErr.insufficientFunds >>=
        fun _ => PortfolioHeader.set_capital pBuy (cBuy - hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) >>=
        fun _ => creditTradeFee d m (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) >>=
        fun _ => updatePremiumEwma m H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode) >>=
        fun _ => k
       else k) Q.s5a = .ok () sPost := fun k hk => by
    by_cases hF : hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0
    · have hFs := Q.hFeeStep
      simp only [hF, ↓reduceIte] at hFs ⊢
      obtain ⟨c1, s1, h1, hFs⟩ := (bind_ok_iff ..).mp hFs
      obtain ⟨_, s2, h2, hFs⟩ := (bind_ok_iff ..).mp hFs
      obtain ⟨_, s3, h3, hFs⟩ := (bind_ok_iff ..).mp hFs
      obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff ..).mp hFs
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 hk))))
    · have hFs := Q.hFeeStep
      simp only [hF, ↓reduceIte] at hFs ⊢
      obtain ⟨-, hEq⟩ := (pure_ok_iff ..).mp hFs
      exact hEq ▸ hk
  apply hAfterF
  refine bind_step Q.hCred (bind_step hImB ?_)
  by_cases hOff : (H.execPrice != 0 && H.execPrice != H.M.markPrice) = true
  · simp only [hOff, ↓reduceIte] at hImS ⊢
    unfold hoSellerPaid at hImS
    by_cases hPd : (reqMode == 2 && decide (H.execPrice < H.M.markPrice) ||
        reqMode == 3 && decide (H.execPrice > H.M.markPrice)) = true
    · simp only [hPd, ↓reduceIte] at hImS ⊢
      exact bind_step hImS hFree
    · rw [ite_eq_right hPd] at hImS ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImS
      exact hFree
  · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImS ⊢
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImS
    exact hFree

end Percolator.Verify.TypedOp23LpGrowRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowRun."
