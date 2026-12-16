import Percolator.Verify.TypedOp23SettledBatchFrame

/-!
Constructive step derivation (`batchLoopInv_step`) for multi-offer (`1 ≤ k ≤ 8`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchDerive

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchHyps
open Percolator.Verify.TypedOp23SettledBatchInv Percolator.Verify.TypedOp23SettledBatchMktPres
open Percolator.Verify.TypedOp23SettledBatchFresh Percolator.Verify.TypedOp23SettledBatchFrame

/-- Constructive derivation of iteration `n < f.k.toNat`: runs `matcherOfferRead`,
    `validateMatcherLeg`, `matcherOfferWrite`, and `dispatchOfferCore`, yielding exact
    `SettledTradeOutcome` and `BatchLoopInv B (n + 1)`. -/
theorem batchLoopInv_step {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) :
    let idx : Fin f.k.toNat := ⟨n, hn⟩
    let O := B.off idx
    let st := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)
    let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    ∃ u sNext,
      matcherOfferRead f.ctxBuf (UInt64.ofNat n) sN = .ok O.o sN ∧
      validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat n * 16) O.o.maxQty O.o.limitPrice
        (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sN = .ok (O.px0, O.fq0) sN ∧
      matcherOfferWrite O.o O.px0 O.fq0 sN = .ok () u ∧
      dispatchOfferCore f.dData (AccountView.dataPtr O.o.mkt) f.takerData f.lpData
        O.o.argsBuf O.o.mode O.o.takerIsLong u = .ok () sNext ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
        st.1 O.M0 (batchHdrL st.2.1 st.2.2 O.o.mode O.o.takerIsLong)
        (batchHdrS st.2.1 st.2.2 O.o.mode O.o.takerIsLong) O.LL0 O.LS0 O.slotL O.slotS sNext ∧
      BatchLoopInv B (n + 1) hn sNext := by
  dsimp only
  let idx : Fin f.k.toNat := ⟨n, hn⟩
  let O := B.off idx
  let st := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)
  let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
  let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
  let HL := batchHdrL st.2.1 st.2.2 O.o.mode O.o.takerIsLong
  let HS := batchHdrS st.2.1 st.2.2 O.o.mode O.o.takerIsLong
  let BW := BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt)
  let S := batch_step_buildHyps B hn I
  have hSlU0 : S.u.slot = sLoop.slot := S.hSlU.trans I.hMeta.1
  obtain ⟨sNext, hCore, hWallCore, hBelCore, hSpCore, hMetaCore, hOut, hSibL, hSibS⟩ :=
    dispatchOfferCore_settled_exists O.modeOk O.quad S.H
  rw [S.hD, S.hM, S.hHL, S.hHS, S.hLL, S.hLS, S.hSlotL, S.hSlotS, S.hQty, S.hPx] at hOut
  rw [S.hSlotL] at hSibL
  rw [S.hSlotS] at hSibS
  have hOut0 : SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
      st.1 O.M0 HL HS O.LL0 O.LS0 O.slotL O.slotS sNext := hSlU0 ▸ hOut
  have hMemUNext : MemBelowBoundOr f.ctxBuf.toNat S.u sNext BW := fun x hx =>
    hBelCore.1 x fun h => hx (h.elim
      (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_trans (S.hSpU ▸ I.hSp) B.ctxAbove)))
      (fun hw => Or.inr (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw)))
  have hRoomNext : StackRoom sNext (752 * (f.k.toNat - (n + 1))) := by
    have hDiff : 752 * (f.k.toNat - n) = 752 * (f.k.toNat - (n + 1)) + 752 := by
      have : f.k.toNat - n = (f.k.toNat - (n + 1)) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    exact hSpCore.room_after (k := 752) (need := 752 * (f.k.toNat - (n + 1)))
      (by
        have h1 := I.hRoom.of_sp_eq S.hSpU
        rw [hDiff] at h1
        exact h1)
  have hFreshNext : ∀ i : Fin f.k.toNat,
      sNext.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) = (B.off i).freshCtx := by
    intro i
    have hEqA := batch_argsBuf_eq B i idx
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hCtxHi := B.ctxHi
    have h32 : TradeArgs.freshCtxOff.toNat = 32 := rfl
    have hAdd : ((B.off i).o.argsBuf + TradeArgs.freshCtxOff).toNat = (B.off i).o.argsBuf.toNat + 32 :=
      u64_add_toNat_noWrap (by
        have := (B.off i).argsBound
        omega)
    have hAfterCore : sNext.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) =
        S.u.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) :=
      readU64_of_below_above hBelCore (by
          rw [S.hSpU, hAdd]
          exact Nat.le_trans I.hSp (Nat.le_trans (B.off i).argsAbove (Nat.le_add_right _ 32)))
        (by have := (B.off i).argsBound
            omega)
        (fun x hx hw => batch_ctx_not_wall B (by
          have := hx.2
          have := (B.off i).argsBound
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega) (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw))
    have hAfterWr : S.u.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) =
        sN.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) := hEqA ▸ S.hRdFc
    exact hAfterCore.trans (hAfterWr.trans (I.hFresh i))
  have hHtNext : PortfolioHeader.read sNext f.takerData =
      (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) (n + 1) hn).2.1 := by
    rw [batchFold_succ]
    change PortfolioHeader.read sNext f.takerData =
      (if offerTakerBuys O.o.mode O.o.takerIsLong = true
        then postTradeHdrS O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot
        else postTradeHdrL O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot)
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · simp only [hb, ↓reduceIte]
      have hEq := hOut0.2.2.2.1
      simp only [pS, offerShortPfl, hb, ↓reduceIte] at hEq
      exact hEq
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hEq := hOut0.2.2.1
      simp only [pL, offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hEq
      exact hEq
  have hHlpNext : PortfolioHeader.read sNext f.lpData =
      (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) (n + 1) hn).2.2 := by
    rw [batchFold_succ]
    change PortfolioHeader.read sNext f.lpData =
      (if offerTakerBuys O.o.mode O.o.takerIsLong = true
        then postTradeHdrL O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot
        else postTradeHdrS O.M0 HL HS O.LL0 O.LS0 O.fq0 O.px0 sLoop.slot)
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · simp only [hb, ↓reduceIte]
      have hEq := hOut0.2.2.1
      simp only [pL, offerLongPfl, hb, ↓reduceIte] at hEq
      exact hEq
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hEq := hOut0.2.2.2.1
      simp only [pS, offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hEq
      exact hEq
  have hMktNext : ∀ i : Fin f.k.toNat, n + 1 ≤ i.val →
      Market.read sNext (AccountView.dataPtr (B.off i).o.mkt) = (B.off i).M0 := by
    intro i hi
    have hNe : idx ≠ i := fun e => by
      have := congrArg Fin.val e
      dsimp only [idx] at this
      omega
    have hWrM := Market.read_eq_of_memStackOr (B.off i).quad.pfL.vm S.hWrMem fun _ _ h => h
    have hCoreM := Market.read_eq_of_memStackOr (B.off i).quad.pfL.vm hWallCore
      fun x hx hw => mkt_not_in_other_quad B hNe hx hw
    exact (hCoreM.trans hWrM).trans (I.hMkt i (Nat.le_of_succ_le hi))
  have hSibTaker : ∀ j : UInt64, j.toNat < 8 → j ≠ O.takerSlot →
      Leg.read sNext (legPtrAt f.takerData j) = Leg.read sN (legPtrAt f.takerData j) := by
    intro j hj hNe
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · have hEq := hSibS j hj (by simpa only [BatchStep0Offer.takerSlot, hb, ↓reduceIte] using hNe)
      simp only [offerShortPfl, hb, ↓reduceIte] at hEq
      have hPf := O.quad.pfS
      simp only [offerShortPfl, hb, ↓reduceIte] at hPf
      exact hEq.trans (Leg.read_eq_of_memStackOr (hPf.leg hj).vl S.hWrMem fun _ _ h => h)
    · have hEq := hSibL j hj
        (by simpa only [BatchStep0Offer.takerSlot, hb, Bool.false_eq_true, ↓reduceIte] using hNe)
      simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hEq
      have hPf := O.quad.pfL
      simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hPf
      exact hEq.trans (Leg.read_eq_of_memStackOr (hPf.leg hj).vl S.hWrMem fun _ _ h => h)
  have hSibLp : ∀ j : UInt64, j.toNat < 8 → j ≠ O.lpSlot →
      Leg.read sNext (legPtrAt f.lpData j) = Leg.read sN (legPtrAt f.lpData j) := by
    intro j hj hNe
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · have hEq := hSibL j hj (by simpa only [BatchStep0Offer.lpSlot, hb, ↓reduceIte] using hNe)
      simp only [offerLongPfl, hb, ↓reduceIte] at hEq
      have hPf := O.quad.pfL
      simp only [offerLongPfl, hb, ↓reduceIte] at hPf
      exact hEq.trans (Leg.read_eq_of_memStackOr (hPf.leg hj).vl S.hWrMem fun _ _ h => h)
    · have hEq := hSibS j hj
        (by simpa only [BatchStep0Offer.lpSlot, hb, Bool.false_eq_true, ↓reduceIte] using hNe)
      simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hEq
      have hPf := O.quad.pfS
      simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hPf
      exact hEq.trans (Leg.read_eq_of_memStackOr (hPf.leg hj).vl S.hWrMem fun _ _ h => h)
  have hMidL : O.LL0.marketId = O.M0.marketId :=
    (congrArg Leg.marketId (I.hLegL idx (Nat.le_refl _))).symm.trans
      (findLeg_found_mid (I.hFindL idx (Nat.le_refl _)) O.hiL)
  have hMidS : O.LS0.marketId = O.M0.marketId :=
    (congrArg Leg.marketId (I.hLegS idx (Nat.le_refl _))).symm.trans
      (findLeg_found_mid (I.hFindS idx (Nat.le_refl _)) O.hiS)
  have hModL : (Leg.read sNext (legPtrAt pL O.slotL)).active = 0 ∨
      (Leg.read sNext (legPtrAt pL O.slotL)).marketId = O.M0.marketId := by
    rw [hOut0.2.2.2.2.1]
    simpa only [postTradeLegL, settleFullL_fields, hMidL] using
      postCloseLeg_active_or_mid (settleFullH O.M0 HL O.LL0) (settleFullL O.M0 HL O.LL0 sLoop.slot)
        (postTradeMkt O.M0 HL HS O.LL0 O.LS0 O.fq0)
        (sideRedVal O.M0.oiLong O.M0.rawBasisLong O.LL0.rawBasis O.fq0) sLoop.slot
  have hModS : (Leg.read sNext (legPtrAt pS O.slotS)).active = 0 ∨
      (Leg.read sNext (legPtrAt pS O.slotS)).marketId = O.M0.marketId := by
    rw [hOut0.2.2.2.2.2.1]
    simpa only [postTradeLegS, settleFullL_fields, hMidS] using
      postCloseLeg_active_or_mid (settleFullH (settleFullM O.M0 HL O.LL0) HS O.LS0)
        (settleFullL (settleFullM O.M0 HL O.LL0) HS O.LS0 sLoop.slot)
        (postTradeMkt O.M0 HL HS O.LL0 O.LS0 O.fq0)
        (sideRedVal O.M0.oiShort O.M0.rawBasisShort O.LS0.rawBasis O.fq0) sLoop.slot
  have hModTaker : (Leg.read sNext (legPtrAt f.takerData O.takerSlot)).active = 0 ∨
      (Leg.read sNext (legPtrAt f.takerData O.takerSlot)).marketId = O.M0.marketId := by
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · simpa only [BatchStep0Offer.takerSlot, pS, offerShortPfl, hb, ↓reduceIte] using hModS
    · simpa only [BatchStep0Offer.takerSlot, pL, offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] using hModL
  have hModLp : (Leg.read sNext (legPtrAt f.lpData O.lpSlot)).active = 0 ∨
      (Leg.read sNext (legPtrAt f.lpData O.lpSlot)).marketId = O.M0.marketId := by
    by_cases hb : offerTakerBuys O.o.mode O.o.takerIsLong = true
    · simpa only [BatchStep0Offer.lpSlot, pL, offerLongPfl, hb, ↓reduceIte] using hModL
    · simpa only [BatchStep0Offer.lpSlot, pS, offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] using hModS
  have hNeOf : ∀ i : Fin f.k.toNat, n + 1 ≤ i.val → idx ≠ i := fun i hi e => by
    have := congrArg Fin.val e
    dsimp only [idx] at this
    omega
  refine ⟨S.u, sNext, S.hReadN, S.hLeg, S.hWr, hCore, hOut0,
    ⟨Nat.le_trans hSpCore.2 (S.hSpU ▸ I.hSp), hRoomNext,
      SpMeta.trans I.hMeta (SpMeta.trans ⟨S.hSlU, congrArg (fun x => x.toNat % 8) S.hSpU⟩ hMetaCore),
      S.hMem0U.trans_same hMemUNext, hFreshNext,
      fun i c hc => batch_freshMem_preserved B hn I i S.hWr S.hSpU hBelCore c hc,
      by
        rw [batchFold_succ]
        exact hOut0.1, hHtNext, hHlpNext, hMktNext,
      batch_doneMkt_step B hn I S.hWrMem hWallCore hOut0.2.1, ?_, ?_, ?_, ?_,
      batch_doneTaker_step B hn I hSibTaker hOut0,
      batch_doneLp_step B hn I hSibLp hOut0,
      fun j hj hUnt => (hSibTaker j hj (Ne.symm (hUnt idx (Nat.lt_succ_self _)))).trans
        (I.hUntTaker j hj fun r hr => hUnt r (Nat.lt_succ_of_lt hr)),
      fun j hj hUnt => (hSibLp j hj (Ne.symm (hUnt idx (Nat.lt_succ_self _)))).trans
        (I.hUntLp j hj fun r hr => hUnt r (Nat.lt_succ_of_lt hr))⟩⟩
  · intro i hi
    have hNe := hNeOf i hi
    by_cases hbi : offerTakerBuys (B.off i).o.mode (B.off i).o.takerIsLong = true
    · simp only [offerLongPfl, hbi, ↓reduceIte]
      have hNeSl : (B.off i).slotL ≠ O.lpSlot :=
        fun e => B.slotDisjLp idx i hNe (by simpa only [BatchStep0Offer.lpSlot, hbi, ↓reduceIte] using e.symm)
      exact (hSibLp _ (B.off i).hiL hNeSl).trans (by
        simpa only [offerLongPfl, hbi, ↓reduceIte] using I.hLegL i (Nat.le_of_succ_le hi))
    · simp only [offerLongPfl, hbi, Bool.false_eq_true, ↓reduceIte]
      have hNeSl : (B.off i).slotL ≠ O.takerSlot :=
        fun e => B.slotDisjTaker idx i hNe (by
          simpa only [BatchStep0Offer.takerSlot, hbi, Bool.false_eq_true, ↓reduceIte] using e.symm)
      exact (hSibTaker _ (B.off i).hiL hNeSl).trans (by
        simpa only [offerLongPfl, hbi, Bool.false_eq_true, ↓reduceIte] using I.hLegL i (Nat.le_of_succ_le hi))
  · intro i hi
    have hNe := hNeOf i hi
    by_cases hbi : offerTakerBuys (B.off i).o.mode (B.off i).o.takerIsLong = true
    · simp only [offerShortPfl, hbi, ↓reduceIte]
      have hNeSl : (B.off i).slotS ≠ O.takerSlot :=
        fun e => B.slotDisjTaker idx i hNe
          (by simpa only [BatchStep0Offer.takerSlot, hbi, ↓reduceIte] using e.symm)
      exact (hSibTaker _ (B.off i).hiS hNeSl).trans (by
        simpa only [offerShortPfl, hbi, ↓reduceIte] using I.hLegS i (Nat.le_of_succ_le hi))
    · simp only [offerShortPfl, hbi, Bool.false_eq_true, ↓reduceIte]
      have hNeSl : (B.off i).slotS ≠ O.lpSlot :=
        fun e => B.slotDisjLp idx i hNe (by
          simpa only [BatchStep0Offer.lpSlot, hbi, Bool.false_eq_true, ↓reduceIte] using e.symm)
      exact (hSibLp _ (B.off i).hiS hNeSl).trans (by
        simpa only [offerShortPfl, hbi, Bool.false_eq_true, ↓reduceIte] using I.hLegS i (Nat.le_of_succ_le hi))
  · intro i hi
    have hNe := hNeOf i hi
    have hMidNe := B.midDisj idx i hNe
    by_cases hbi : offerTakerBuys (B.off i).o.mode (B.off i).o.takerIsLong = true
    · simp only [offerLongPfl, hbi, ↓reduceIte]
      exact findLegLoop_preserved_other_slot
        (by simpa only [offerLongPfl, hbi, ↓reduceIte] using I.hFindL i (Nat.le_of_succ_le hi))
        (B.off i).hiL
        (by simpa only [BatchStep0Offer.lpSlot, hbi, ↓reduceIte] using B.slotDisjLp idx i hNe)
        hSibLp (hModLp.elim Or.inl fun h => Or.inr (h.symm ▸ hMidNe))
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    · simp only [offerLongPfl, hbi, Bool.false_eq_true, ↓reduceIte]
      exact findLegLoop_preserved_other_slot
        (by simpa only [offerLongPfl, hbi, Bool.false_eq_true, ↓reduceIte] using I.hFindL i (Nat.le_of_succ_le hi))
        (B.off i).hiL
        (by simpa only [BatchStep0Offer.takerSlot, hbi, Bool.false_eq_true, ↓reduceIte] using
          B.slotDisjTaker idx i hNe)
        hSibTaker (hModTaker.elim Or.inl fun h => Or.inr (h.symm ▸ hMidNe))
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  · intro i hi
    have hNe := hNeOf i hi
    have hMidNe := B.midDisj idx i hNe
    by_cases hbi : offerTakerBuys (B.off i).o.mode (B.off i).o.takerIsLong = true
    · simp only [offerShortPfl, hbi, ↓reduceIte]
      exact findLegLoop_preserved_other_slot
        (by simpa only [offerShortPfl, hbi, ↓reduceIte] using I.hFindS i (Nat.le_of_succ_le hi))
        (B.off i).hiS
        (by simpa only [BatchStep0Offer.takerSlot, hbi, ↓reduceIte] using B.slotDisjTaker idx i hNe)
        hSibTaker (hModTaker.elim Or.inl fun h => Or.inr (h.symm ▸ hMidNe))
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    · simp only [offerShortPfl, hbi, Bool.false_eq_true, ↓reduceIte]
      exact findLegLoop_preserved_other_slot
        (by simpa only [offerShortPfl, hbi, Bool.false_eq_true, ↓reduceIte] using I.hFindS i (Nat.le_of_succ_le hi))
        (B.off i).hiS
        (by simpa only [BatchStep0Offer.lpSlot, hbi, Bool.false_eq_true, ↓reduceIte] using
          B.slotDisjLp idx i hNe)
        hSibLp (hModLp.elim Or.inl fun h => Or.inr (h.symm ▸ hMidNe))
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)

end Percolator.Verify.TypedOp23SettledBatchDerive

#print axioms Percolator.Verify.TypedOp23SettledBatchDerive.batchLoopInv_step
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchDerive."
