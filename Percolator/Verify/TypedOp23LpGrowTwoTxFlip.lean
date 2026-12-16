import Percolator.Verify.TypedOp23LpGrowTwoTxLink

/-!
**Issue #157 Headline B3 (Genuinely Linked Two-Transaction Compiled Oracle AMM LP Flip)**:
Because compiled `OracleAmmMatcher` caps reducing fills at inventory and rejects reducing
`mode = 4` during active ADL, a taker closing `qtyTotal > closeCapLp` executes in two linked
Op 23 transactions against FULL compiled `OracleAmmMatcher.entrypoint`:
1. **Tx 1 (`mode = 1`, `takerIsLong = 1`)**: closes LP's `SIDE_SHORT` leg completely to
   inactive (`active = 0`) on `sMid` while reducing Taker's `SIDE_LONG` leg by `fq1`.
2. **Inter-tx link (`SameAccounts sMid s2Pre`)**: `sMid`'s live account state (Dex, Market,
   Taker, LP, all 8 legs) feeds directly into Tx 2 with the exact same LP & market identity.
3. **Tx 2 (`mode = 4`, `takerIsLong = 0`)**: opens LP's flipped `SIDE_LONG` leg (`active = 1`,
   `side = SIDE_LONG ≠ SIDE_SHORT`, same `marketId`) for exact residual `fq2 = qtyTotal - fq1`,
   preserving sibling taker legs untouched across `s1 → sMid → s2`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowTwoTxFlip

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedEntrypointDispatch Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowDispatch Percolator.Verify.TypedOp23LpGrowTwoTxLink

private theorem settleMidM_marketId (M : Market) (H : PortfolioHeader) (L : Leg) :
    (settleMidM M H L).marketId = M.marketId := by
  unfold settleMidM
  split
  · rfl
  · split
    · unfold AbstractWindDownLosingLeg.waterfallM
      rfl
    · rfl

private theorem settleFullM_marketId (M : Market) (H : PortfolioHeader) (L : Leg) :
    (settleFullM M H L).marketId = M.marketId := by
  unfold settleFullM realizeM
  split
  · exact settleMidM_marketId M H L
  · split
    · exact settleMidM_marketId M H L
    · exact settleMidM_marketId M H L

private theorem debitedMkt_marketId (M : Market) (L : Leg) (rawSub : UInt64) :
    (AbstractReduceOnlyCoreHelpers.debitedMkt M L rawSub).marketId = M.marketId := by
  unfold AbstractReduceOnlyCoreHelpers.debitedMkt
  split
  · rfl
  · rfl

/-- Genuinely linked two-transaction compiled Oracle AMM LP flip:
    Tx 1 (`mode = 1`, with explicit `MatcherCpiInputMarshaled`) closes LP's `SIDE_SHORT` to
    `active = 0` on `sMid`, `SameAccounts sMid (s2Of sMid)` propagates all Core accounts AND
    all `AmmOff.size` bytes of the live matcher context `f1.mcData` into Tx 2, and Tx 2
    (`mode = 4`, with explicit `MatcherCpiInputMarshaled`) opens LP's flipped `SIDE_LONG` while
    deriving `H1.qty = fq1`, `H2.qty = fq2`, and the combined/residual executed fill equations. -/
theorem dispatch_oracleAmm_twoStep_lpFlip_exists
    {input1 ammInput1 ammCtx1 ammLp1 ammReq1 input2 ammInput2 ammCtx2 ammLp2 ammReq2 : Ptr}
    {s1 sM1 sC1 sAmm1 tAmm1 : SvmState} {f1 : MatcherFront}
    {mCore : Ptr} {px1 fq1 px2 fq2 : UInt64}
    (front1 : matcherFront input1 s1 = .ok f1 sM1)
    (hMarshal1 : MatcherCpiInputMarshaled sM1 sAmm1 f1 ammCtx1 ammLp1 ammReq1)
    (ammEntry1 : OracleAmmMatcher.entrypoint ammInput1 sAmm1 = (0, tAmm1))
    (syscall1 : sysInvokeSignedC f1.wire.1 f1.wire.2.1 f1.wire.2.2 0 0 sM1 = .ok 0 sC1)
    (retAgree1 : sC1.readU32 (f1.mcData + AmmOff.magic) = tAmm1.readU32 (ammCtx1 + AmmOff.magic) ∧
      sC1.readU32 (f1.mcData + AmmOff.status) = tAmm1.readU32 (ammCtx1 + AmmOff.status) ∧
      sC1.readU64 (f1.mcData + AmmOff.seq) = tAmm1.readU64 (ammCtx1 + AmmOff.seq) ∧
      sC1.readU64 (f1.mcData + AmmOff.quotesBase) = px1 ∧
      sC1.readU64 (f1.mcData + (AmmOff.quotesBase + 8)) = fq1)
    (ammHdr1 : tAmm1.readU32 (ammCtx1 + AmmOff.magic) = MAGIC_MRET ∧
      tAmm1.readU32 (ammCtx1 + AmmOff.status) = 0 ∧
      tAmm1.readU64 (ammCtx1 + AmmOff.seq) = f1.reqSeq ∧
      tAmm1.readU64 (ammCtx1 + AmmOff.quotesBase) = px1 ∧
      tAmm1.readU64 (ammCtx1 + (AmmOff.quotesBase + 8)) = fq1)
    (tail1 : SettledMatcherTailReady f1 sC1 px1 fq1)
    (hCtxSpan1 : SpanValid f1.mcData AmmOff.size)
    (hMcDisj1 : ∀ x, inSpan f1.mcData AmmOff.size x →
      ¬ TypedTradeWire3.QuadWall f1.dData mCore
        (offerLongPfl f1.takerData f1.lpData 1 1) (offerShortPfl f1.takerData f1.lpData 1 1) x)
    (hMode1 : tail1.offer.mode = 1) (hSide1 : tail1.offer.takerIsLong = 1)
    (hMkt1 : AccountView.dataPtr tail1.offer.mkt = mCore)
    (hQuoteOk1 : 0 < px1.toNat ∧ px1.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq1.toNat ∧
      fq1.toNat ≤ tail1.offer.maxQty.toNat ∧ offerLimitOk px1 tail1.offer.limitPrice 1 1)
    (H1 : SettledMultiHyps 752 1 f1.dData mCore
      (offerLongPfl f1.takerData f1.lpData 1 1) (offerShortPfl f1.takerData f1.lpData 1 1)
      tail1.offer.argsBuf tail1.sCore)
    (hLpFullClose : H1.LS.rawBasis = sideRedVal H1.M.oiShort H1.M.rawBasisShort H1.LS.rawBasis H1.qty)
    (hLpPnl0 : (settleFullL (settleFullM H1.M H1.HL H1.LL) H1.HS H1.LS tail1.sCore.slot).posPnl = 0)
    {n1 : UInt64} {acc1 : AccountView} {ix1 : LeanSVM.ByteSlice} {pid1 : Ptr}
    (parse1 : parseIxOnly input1 s1 = .ok (n1, acc1, ix1, pid1) s1)
    (len1 : 1 ≤ ix1.len.toNat) (opcode1 : s1.readU8 ix1.ptr = 23)
    (s2Of : SvmState → SvmState)
    (hLink : ∀ sMid, Core.dispatch input1 s1 = .ok () sMid →
      SameAccounts sMid (s2Of sMid) f1.dData mCore f1.takerData f1.lpData f1.mcData)
    (tx2Step : ∀ sMid,
      Core.dispatch input1 s1 = .ok () sMid →
      SettledTradeOutcome f1.dData mCore f1.takerData f1.lpData H1.qty H1.execPrice
        tail1.sCore.slot H1.D H1.M H1.HL H1.HS H1.LL H1.LS H1.slotL H1.slotS sMid →
      (Leg.read (s2Of sMid) (legPtrAt f1.lpData H1.slotS)).active = 0 →
      (Market.read (s2Of sMid) mCore).marketId = H1.M.marketId →
      SameAccounts sMid (s2Of sMid) f1.dData mCore f1.takerData f1.lpData f1.mcData →
      ∃ (sM2 sC2 sAmm2 tAmm2 : SvmState) (f2 : MatcherFront)
        (tail2 : LpGrowTailReady 1040 f2 sC2 px2 fq2)
        (H2 : LpGrowCoreHyps 1040 .unalloc (lpGrowHoMode 0) f2.dData mCore f2.takerData f2.lpData
          tail2.offer.argsBuf tail2.sCore),
        f2.dData = f1.dData ∧ f2.takerData = f1.takerData ∧ f2.lpData = f1.lpData ∧
        f2.mcData = f1.mcData ∧ H2.M.marketId = H1.M.marketId ∧ H2.slotSell = H1.slotL ∧
        (∀ j : UInt64, j.toNat < 8 →
          Leg.read tail2.sCore (legPtrAt f1.takerData j) = Leg.read (s2Of sMid) (legPtrAt f1.takerData j)) ∧
        matcherFront input2 (s2Of sMid) = .ok f2 sM2 ∧
        MatcherCpiInputMarshaled sM2 sAmm2 f2 ammCtx2 ammLp2 ammReq2 ∧
        OracleAmmMatcher.entrypoint ammInput2 sAmm2 = (0, tAmm2) ∧
        sysInvokeSignedC f2.wire.1 f2.wire.2.1 f2.wire.2.2 0 0 sM2 = .ok 0 sC2 ∧
        (sC2.readU32 (f2.mcData + AmmOff.magic) = tAmm2.readU32 (ammCtx2 + AmmOff.magic) ∧
          sC2.readU32 (f2.mcData + AmmOff.status) = tAmm2.readU32 (ammCtx2 + AmmOff.status) ∧
          sC2.readU64 (f2.mcData + AmmOff.seq) = tAmm2.readU64 (ammCtx2 + AmmOff.seq) ∧
          sC2.readU64 (f2.mcData + AmmOff.quotesBase) = px2 ∧
          sC2.readU64 (f2.mcData + (AmmOff.quotesBase + 8)) = fq2) ∧
        (tAmm2.readU32 (ammCtx2 + AmmOff.magic) = MAGIC_MRET ∧
          tAmm2.readU32 (ammCtx2 + AmmOff.status) = 0 ∧
          tAmm2.readU64 (ammCtx2 + AmmOff.seq) = f2.reqSeq ∧
          tAmm2.readU64 (ammCtx2 + AmmOff.quotesBase) = px2 ∧
          tAmm2.readU64 (ammCtx2 + (AmmOff.quotesBase + 8)) = fq2) ∧
        SpanValid f2.mcData AmmOff.size ∧
        tail2.offer.takerIsLong = 0 ∧ AccountView.dataPtr tail2.offer.mkt = mCore ∧
        (0 < px2.toNat ∧ px2.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq2.toNat ∧
          fq2.toNat ≤ tail2.offer.maxQty.toNat ∧ offerLimitOk px2 tail2.offer.limitPrice 4 0) ∧
        (∃ (n2 : UInt64) (acc2 : AccountView) (ix2 : LeanSVM.ByteSlice) (pid2 : Ptr),
          parseIxOnly input2 (s2Of sMid) = .ok (n2, acc2, ix2, pid2) (s2Of sMid) ∧
          1 ≤ ix2.len.toNat ∧ (s2Of sMid).readU8 ix2.ptr = 23)) :
    ∃ sMid s2 : SvmState,
      MatcherCpiInputMarshaled sM1 sAmm1 f1 ammCtx1 ammLp1 ammReq1 ∧
      OracleAmmMatcher.entrypoint ammInput1 sAmm1 = (0, tAmm1) ∧
      Core.dispatch input1 s1 = .ok () sMid ∧
      Core.entrypoint input1 s1 = (0, sMid) ∧
      SettledTradeOutcome f1.dData mCore f1.takerData f1.lpData H1.qty H1.execPrice
        tail1.sCore.slot H1.D H1.M H1.HL H1.HS H1.LL H1.LS H1.slotL H1.slotS sMid ∧
      (Leg.read sMid (legPtrAt f1.lpData H1.slotS)).active = 0 ∧
      (Market.read sMid mCore).marketId = H1.M.marketId ∧
      SameAccounts sMid (s2Of sMid) f1.dData mCore f1.takerData f1.lpData f1.mcData ∧
      Core.dispatch input2 (s2Of sMid) = .ok () s2 ∧
      Core.entrypoint input2 (s2Of sMid) = (0, s2) ∧
      H1.qty = fq1 ∧
      (∃ qty2 : UInt64,
        qty2 = fq2 ∧
        H1.qty.toNat + qty2.toNat = fq1.toNat + fq2.toNat ∧
        qty2.toNat = (H1.qty.toNat + qty2.toNat) - H1.qty.toNat) ∧
      (∃ sLp2 : UInt64,
        (Leg.read s2 (legPtrAt f1.lpData sLp2)).active = 1 ∧
        (Leg.read s2 (legPtrAt f1.lpData sLp2)).side = SIDE_LONG ∧
        (Leg.read s2 (legPtrAt f1.lpData sLp2)).side ≠ H1.LS.side ∧
        (Leg.read s2 (legPtrAt f1.lpData sLp2)).marketId = H1.M.marketId) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H1.slotL →
        Leg.read s2 (legPtrAt f1.takerData j) = Leg.read tail1.sCore (legPtrAt f1.takerData j)) := by
  obtain ⟨sMid, _, _, _, hDisp1, hEnt1, _, hOut1, hSibL1, _, _⟩ :=
    dispatch_oracleAmm_reducing_mode1_entry_exists front1 ammEntry1 syscall1 retAgree1 ammHdr1
      tail1 hCtxSpan1 hMcDisj1 hMode1 hSide1 hMkt1 hQuoteOk1 H1 parse1 len1 opcode1
  have hWr1 := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail1.argsBound (Nat.le_trans tail1.ctxAbove (by
      have := tail1.ctxHi
      omega))) (Nat.le_refl _) tail1.write
  have hQty1 : H1.qty = fq1 := H1.argsRead.2.2.1.symm.trans hWr1.2.2.2.2.2.2.1
  change SettledTradeOutcome f1.dData mCore f1.takerData f1.lpData H1.qty H1.execPrice
    tail1.sCore.slot H1.D H1.M H1.HL H1.HS H1.LL H1.LS H1.slotL H1.slotS sMid at hOut1
  change ∀ j : UInt64, j.toNat < 8 → j ≠ H1.slotL →
    Leg.read sMid (legPtrAt f1.takerData j) =
      Leg.read tail1.sCore (legPtrAt f1.takerData j) at hSibL1
  have hMidLpAct : (Leg.read sMid (legPtrAt f1.lpData H1.slotS)).active = 0 := by
    rw [hOut1.2.2.2.2.2.1]
    unfold postTradeLegS postCloseLeg
    dsimp only
    have hRedEq : sideRedVal H1.M.oiShort H1.M.rawBasisShort H1.LS.rawBasis H1.qty =
        (settleFullL (settleFullM H1.M H1.HL H1.LL) H1.HS H1.LS tail1.sCore.slot).rawBasis :=
      hLpFullClose.symm
    split
    · rfl
    · next hNot => exact False.elim (hNot ⟨H1.actS, hRedEq, hLpPnl0⟩)
  have hMidId : (Market.read sMid mCore).marketId = H1.M.marketId := by
    rw [hOut1.2.1]
    unfold postTradeMkt reducedMktAdl
    rw [debitedMkt_marketId, debitedMkt_marketId]
    change (settleFullM (settleFullM H1.M H1.HL H1.LL) H1.HS H1.LS).marketId = H1.M.marketId
    exact (settleFullM_marketId (settleFullM H1.M H1.HL H1.LL) H1.HS H1.LS).trans
      (settleFullM_marketId H1.M H1.HL H1.LL)
  have hSame := hLink sMid hDisp1
  have hPre2LpAct : (Leg.read (s2Of sMid) (legPtrAt f1.lpData H1.slotS)).active = 0 :=
    (congrArg Leg.active (hSame.2.2.2.2.1 H1.slotS H1.hiS).2).trans hMidLpAct
  have hPre2Id : (Market.read (s2Of sMid) mCore).marketId = H1.M.marketId :=
    (congrArg Market.marketId hSame.2.1).trans hMidId
  obtain ⟨sM2, sC2, sAmm2, tAmm2, f2, tail2, H2, _, hfT, hfL, _, hM2Id, hSl2, hCore2Tk,
    front2, _, ammEntry2, syscall2, retAgree2, ammHdr2, hCtx2, hSide2, hMkt2, hQ2,
    n2, acc2, ix2, pid2, parse2, len2, op2⟩ :=
    tx2Step sMid hDisp1 hOut1 hPre2LpAct hPre2Id hSame
  have hWr2 := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail2.argsBound (Nat.le_trans tail2.ctxAbove (by
      have := tail2.ctxHi
      omega))) (Nat.le_refl _) tail2.write
  have hQty2 : H2.qty = fq2 := H2.argsRead.2.1.symm.trans hWr2.2.2.2.2.2.2.1
  obtain ⟨s2, _, _, _, hDisp2, hEnt2, _, hOut2, hSibTk2, _⟩ :=
    dispatch_oracleAmm_lpGrow_mode4_entry_exists front2 ammEntry2 syscall2 retAgree2 ammHdr2
      tail2 hCtx2 hSide2 hMkt2 hQ2 H2 parse2 len2 op2
  have hLp2 : Leg.read s2 (legPtrAt f1.lpData H2.slotBuy) =
      hoPostLegBuy .unalloc H2.M H2.HSell H2.HBuy H2.LSell H2.LBuy
        (readPubkey tail2.sCore H2.mktKey) (lpGrowHoMode 0) H2.qty H2.execPrice tail2.sCore.slot := by
    rw [← hfL]
    exact hOut2.2.2.2.2.2.1
  have hLp2Act : (Leg.read s2 (legPtrAt f1.lpData H2.slotBuy)).active = 1 := by
    rw [hLp2]
    rfl
  have hLp2Side : (Leg.read s2 (legPtrAt f1.lpData H2.slotBuy)).side = SIDE_LONG := by
    rw [hLp2]
    rfl
  have hLp2Mid : (Leg.read s2 (legPtrAt f1.lpData H2.slotBuy)).marketId = H1.M.marketId := by
    rw [hLp2, ← hM2Id]
    rfl
  have hFlipNe : (Leg.read s2 (legPtrAt f1.lpData H2.slotBuy)).side ≠ H1.LS.side := by
    rw [hLp2Side, H1.sideS]
    decide
  have hSibAll : ∀ j : UInt64, j.toNat < 8 → j ≠ H1.slotL →
      Leg.read s2 (legPtrAt f1.takerData j) = Leg.read tail1.sCore (legPtrAt f1.takerData j) := by
    intro j hj hNe
    have h1 := hSibTk2 j hj (hSl2.symm ▸ hNe)
    rw [hfT] at h1
    exact (h1.trans (hCore2Tk j hj)).trans ((hSame.2.2.2.2.1 j hj).1.trans (hSibL1 j hj hNe))
  have hResDerived : H1.qty.toNat + H2.qty.toNat = fq1.toNat + fq2.toNat := by
    rw [hQty1, hQty2]
  have hResSub : H2.qty.toNat = (H1.qty.toNat + H2.qty.toNat) - H1.qty.toNat := by
    omega
  exact ⟨sMid, s2, hMarshal1, ammEntry1, hDisp1, hEnt1, hOut1, hMidLpAct, hMidId, hSame,
    hDisp2, hEnt2, hQty1, ⟨H2.qty, hQty2, hResDerived, hResSub⟩,
    ⟨H2.slotBuy, hLp2Act, hLp2Side, hFlipNe, hLp2Mid⟩, hSibAll⟩

end Percolator.Verify.TypedOp23LpGrowTwoTxFlip

#print axioms Percolator.Verify.TypedOp23LpGrowTwoTxFlip.dispatch_oracleAmm_twoStep_lpFlip_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowTwoTxFlip."
