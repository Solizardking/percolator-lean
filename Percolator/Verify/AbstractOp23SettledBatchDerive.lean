import Percolator.Verify.AbstractOp23SettledBatchFrame

/-!
Constructive step derivation (`batchLoopInv_step`) for multi-offer (`1 ≤ k ≤ 8`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchDerive

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledSpMeta
open Percolator.Verify.AbstractOp23SettledDispatchOffer Percolator.Verify.AbstractOp23SettledBatchModel
open Percolator.Verify.AbstractOp23SettledBatchHyps Percolator.Verify.AbstractOp23SettledBatchInv
open Percolator.Verify.AbstractOp23SettledBatchMktPres Percolator.Verify.AbstractOp23SettledBatchFresh
open Percolator.Verify.AbstractOp23SettledBatchFrame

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
  have hOut0 : SettledTradeOutcome f.dData (AccountView.dataPtr O.o.mkt) pL pS O.fq0 O.px0 sLoop.slot
      st.1 O.M0 HL HS O.LL0 O.LS0 O.slotL O.slotS sNext := hSlU0 ▸ hOut
  have hMemUNext : MemBelowBoundOr f.ctxBuf.toNat S.u sNext BW := fun x hx =>
    hBelCore.1 x fun h => hx (h.elim
      (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_trans (S.hSpU ▸ I.hSp) B.ctxAbove)))
      (fun hw => Or.inr (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw)))
  have hRoomNext : StackRoom sNext (752 * (f.k.toNat - (n + 1))) :=
    hSpCore.room_after (k := 752) ((I.hRoom.of_sp_eq S.hSpU).mono (by omega))
  have hFreshNext : ∀ i : Fin f.k.toNat,
      sNext.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) = (B.off i).freshCtx := by
    intro i
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hCtxHi := B.ctxHi
    have hBnd := (B.off i).argsBound
    have h32 : TradeArgs.freshCtxOff.toNat = 32 := rfl
    have hAdd : ((B.off i).o.argsBuf + TradeArgs.freshCtxOff).toNat = (B.off i).o.argsBuf.toNat + 32 :=
      u64_add_toNat_noWrap (by omega)
    have hAfterCore : sNext.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) =
        S.u.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) :=
      readU64_of_below_above hBelCore (by
          rw [S.hSpU, hAdd]
          exact Nat.le_trans I.hSp (Nat.le_trans (B.off i).argsAbove (Nat.le_add_right _ 32)))
        (by omega)
        (fun x hx hw => batch_ctx_not_wall B (by
          have := hx.2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega) (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw))
    exact hAfterCore.trans (((batch_argsBuf_eq B i idx) ▸ S.hRdFc).trans (I.hFresh i))
  have hOM := batch_otherMkts_preserved B hn I S.hSpU S.hWrMem hBelCore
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
  have hNeOf : ∀ i : Fin f.k.toNat, n + 1 ≤ i.val → idx ≠ i := fun i hi => Fin.ne_of_val_ne (Nat.ne_of_lt hi)
  obtain ⟨⟨hHtNext, hNowT, hSibTaker, hModTaker⟩, hHlpNext, hNowLp, hSibLp, hModLp⟩ :=
    (offer_roles O (fun p sl (H : PortfolioHeader) (L : Leg) => PortfolioHeader.read sNext p = H ∧
      Leg.read sNext (legPtrAt p sl) = L ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ sl → Leg.read sNext (legPtrAt p j) = Leg.read sN (legPtrAt p j)) ∧
      ((Leg.read sNext (legPtrAt p sl)).active = 0 ∨
        (Leg.read sNext (legPtrAt p sl)).marketId = O.M0.marketId)) _ _ _ _).mp
      ⟨⟨hOut0.2.2.1, hOut0.2.2.2.2.1, fun j hj hNe => (hSibL j hj hNe).trans
          (Leg.read_eq_of_memStackOr (O.quad.pfL.leg hj).vl S.hWrMem fun _ _ h => h), hModL⟩,
        hOut0.2.2.2.1, hOut0.2.2.2.2.2.1, fun j hj hNe => (hSibS j hj hNe).trans
          (Leg.read_eq_of_memStackOr (O.quad.pfS.leg hj).vl S.hWrMem fun _ _ h => h), hModS⟩
  have hKeep : ∀ (p : Ptr) (slotOf : Fin f.k.toNat → UInt64),
      (∀ a b : Fin f.k.toNat, a ≠ b → slotOf a ≠ slotOf b) → (∀ r, (slotOf r).toNat < 8) →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotOf idx →
        Leg.read sNext (legPtrAt p j) = Leg.read sN (legPtrAt p j)) →
      ((Leg.read sNext (legPtrAt p (slotOf idx))).active = 0 ∨
        (Leg.read sNext (legPtrAt p (slotOf idx))).marketId = O.M0.marketId) →
      ∀ i : Fin f.k.toNat, n + 1 ≤ i.val →
        Leg.read sNext (legPtrAt p (slotOf i)) = Leg.read sN (legPtrAt p (slotOf i)) ∧
        (findLegLoop p (B.off i).M0.marketId 0 sN = .ok (slotOf i) sN →
          findLegLoop p (B.off i).M0.marketId 0 sNext = .ok (slotOf i) sNext) :=
    fun p slotOf hDisj hHi hSib hMod i hi =>
      ⟨hSib _ (hHi i) (hDisj i idx (hNeOf i hi).symm), fun hF =>
        findLegLoop_preserved_other_slot hF (hHi i) (hDisj idx i (hNeOf i hi)) hSib
          (hMod.elim Or.inl fun h => Or.inr (h.symm ▸ B.midDisj idx i (hNeOf i hi)))⟩
  have hLS := fun (i : Fin f.k.toNat) (hi : n + 1 ≤ i.val) =>
    (offer_roles (B.off i) (fun p sl (_ : Unit) (_ : Unit) =>
      Leg.read sNext (legPtrAt p sl) = Leg.read sN (legPtrAt p sl) ∧
      (findLegLoop p (B.off i).M0.marketId 0 sN = .ok sl sN →
        findLegLoop p (B.off i).M0.marketId 0 sNext = .ok sl sNext)) () () () ()).mpr
      ⟨hKeep f.takerData (fun r => (B.off r).takerSlot) B.slotDisjTaker (fun r => (batch_slot_hi B r).1)
          hSibTaker hModTaker i hi,
        hKeep f.lpData (fun r => (B.off r).lpSlot) B.slotDisjLp (fun r => (batch_slot_hi B r).2)
          hSibLp hModLp i hi⟩
  exact ⟨S.u, sNext, S.hReadN, S.hLeg, S.hWr, hCore, hOut0,
    ⟨Nat.le_trans hSpCore.2 (S.hSpU ▸ I.hSp), hRoomNext,
      SpMeta.trans I.hMeta (SpMeta.trans ⟨S.hSlU, congrArg (fun x => x.toNat % 8) S.hSpU⟩ hMetaCore),
      S.hMem0U.trans_same hMemUNext, hFreshNext,
      fun i c hc => batch_freshMem_preserved B hn I i S.hWr S.hSpU hBelCore c hc,
      hOut0.1, hHtNext, hHlpNext, fun i hi => hOM.2 i hi,
      fun r hr => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hOM.1 r) fun h => by
        obtain rfl : r = idx := Fin.ext h
        exact hOut0.2.1,
      fun i hi => (hLS i hi).1.1.trans (I.hLegL i (Nat.le_of_succ_le hi)),
      fun i hi => (hLS i hi).2.1.trans (I.hLegS i (Nat.le_of_succ_le hi)),
      fun i hi => (hLS i hi).1.2 (I.hFindL i (Nat.le_of_succ_le hi)),
      fun i hi => (hLS i hi).2.2 (I.hFindS i (Nat.le_of_succ_le hi)),
      batch_done_step B hn B.slotDisjTaker (fun r => (batch_slot_hi B r).1) I.hDoneTaker hSibTaker hNowT,
      batch_done_step B hn B.slotDisjLp (fun r => (batch_slot_hi B r).2) I.hDoneLp hSibLp hNowLp,
      fun j hj hUnt => (hSibTaker j hj (Ne.symm (hUnt idx (Nat.lt_succ_self _)))).trans
        (I.hUntTaker j hj fun r hr => hUnt r (Nat.lt_succ_of_lt hr)),
      fun j hj hUnt => (hSibLp j hj (Ne.symm (hUnt idx (Nat.lt_succ_self _)))).trans
        (I.hUntLp j hj fun r hr => hUnt r (Nat.lt_succ_of_lt hr))⟩⟩

end Percolator.Verify.AbstractOp23SettledBatchDerive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchDerive."
