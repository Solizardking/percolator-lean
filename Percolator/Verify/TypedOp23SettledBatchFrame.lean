import Percolator.Verify.TypedOp23SettledBatchFresh

/-!
Frame and readiness-construction helpers for derived-readiness Op 23 reducing batches:
`findLeg_found_mid` and `batch_step_buildHyps` (derives `SettledMultiHyps 752` at `writeOfferState`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchFrame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23SettledBatchModel
open Percolator.Verify.TypedOp23SettledBatchHyps Percolator.Verify.TypedOp23SettledBatchInv
open Percolator.Verify.TypedOp23SettledBatchMktPres Percolator.Verify.TypedOp23SettledBatchFresh

theorem findLeg_found_mid {p : Ptr} {mid slot : UInt64} {s : SvmState}
    (hFind : findLegLoop p mid 0 s = .ok slot s) (hSlot : slot.toNat < 8) :
    (Leg.read s (legPtrAt p slot)).marketId = mid := by
  suffices ∀ idx : UInt64, findLegLoop p mid idx s = .ok slot s →
      (Leg.read s (legPtrAt p slot)).marketId = mid from this 0 hFind
  intro idx
  induction hn : (MAX_LEGS - idx).toNat generalizing idx with
  | zero =>
    intro hF
    unfold findLegLoop at hF
    by_cases hge : idx ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at hF
      obtain ⟨hEq, _⟩ := (pure_ok_iff ..).mp hF
      exfalso
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have := congrArg UInt64.toNat hEq
      omega
    · exfalso
      have hlt : idx.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hg => hge (UInt64.le_iff_toNat_le.mpr hg))
      have hsub := UInt64.toNat_sub_of_le MAX_LEGS idx
        (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      omega
  | succ k ih =>
    intro hF
    unfold findLegLoop at hF
    by_cases hge : idx ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte] at hF
      obtain ⟨hEq, _⟩ := (pure_ok_iff ..).mp hF
      exfalso
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have := congrArg UInt64.toNat hEq
      omega
    · simp only [hge, ↓reduceDIte] at hF
      have hlt : idx.toNat < 8 :=
        Nat.lt_of_not_ge (fun hg => hge (UInt64.le_iff_toNat_le.mpr hg))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hRec : (MAX_LEGS - (idx + 1)).toNat = k := by
        have hs1 := UInt64.toNat_sub_of_le MAX_LEGS idx (UInt64.le_iff_toNat_le.mpr (by omega))
        have hs2 := UInt64.toNat_sub_of_le MAX_LEGS (idx + 1) (UInt64.le_iff_toNat_le.mpr (by omega))
        omega
      obtain ⟨aS, s1, haS, hF⟩ := (bind_ok_iff ..).mp hF
      cases haS
      by_cases hsa : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
      · simp only [hsa, ↓reduceIte] at hF
        obtain ⟨mS, s2, hmS, hF⟩ := (bind_ok_iff ..).mp hF
        cases hmS
        by_cases hsm : (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true
        · simp only [hsm, ↓reduceIte] at hF
          obtain ⟨hEq, _⟩ := (pure_ok_iff ..).mp hF
          rw [hEq]
          exact beq_iff_eq.mp hsm
        · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hF
          exact ih (idx + 1) hRec hF
      · simp only [hsa, Bool.false_eq_true, ↓reduceIte] at hF
        exact ih (idx + 1) hRec hF

private theorem batch_untouched_leg {f : MatcherFront} {sLoop sN u t : SvmState}
    {B : BatchStep0Hyps f sLoop} {n : Nat} (hn : n < f.k.toNat)
    (hWrMem : MemStackOr sN u (fun _ => False))
    {p : Ptr} {sl : UInt64} {slotOf : Fin f.k.toNat → UInt64}
    (hPf : PFrame f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt) p)
    (hSl : slotOf ⟨n, hn⟩ = sl)
    (hUntInv : ∀ j : UInt64, j.toNat < 8 → (∀ r : Fin f.k.toNat, r.val < n → slotOf r ≠ j) →
      Leg.read sN (legPtrAt p j) = Leg.read sLoop (legPtrAt p j))
    (hSib : ∀ k : UInt64, k.toNat < 8 → k ≠ sl → Leg.read t (legPtrAt p k) = Leg.read u (legPtrAt p k))
    {j : UInt64} (hj : j.toNat < 8)
    (hUnt : ∀ r : Fin f.k.toNat, r.val ≤ n → slotOf r ≠ j) :
    Leg.read t (legPtrAt p j) = Leg.read sLoop (legPtrAt p j) :=
  (hSib j hj (Ne.symm (hSl ▸ hUnt ⟨n, hn⟩ (Nat.le_refl _)))).trans
    ((Leg.read_eq_of_memStackOr (hPf.leg hj).vl hWrMem fun _ _ h => h).trans
      (hUntInv j hj fun r hr => hUnt r (Nat.le_of_lt hr)))

/-- Derived step-`n` offer-read, leg-validation, offer-write, and `SettledMultiHyps 752`. -/
structure BatchStepSetup {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat) (sN : SvmState) where
  u : SvmState
  hReadN : matcherOfferRead f.ctxBuf (UInt64.ofNat n) sN = .ok (B.off ⟨n, hn⟩).o sN
  hLeg : validateMatcherLeg ((B.off ⟨n, hn⟩).o.mcData + 16 + UInt64.ofNat n * 16)
    (B.off ⟨n, hn⟩).o.maxQty (B.off ⟨n, hn⟩).o.limitPrice
    (if offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong then 1 else 0) sN =
    .ok ((B.off ⟨n, hn⟩).px0, (B.off ⟨n, hn⟩).fq0) sN
  hWr : matcherOfferWrite (B.off ⟨n, hn⟩).o (B.off ⟨n, hn⟩).px0 (B.off ⟨n, hn⟩).fq0 sN = .ok () u
  hSpU : u.stackSp = sN.stackSp
  hSlU : u.slot = sN.slot
  hRdFc : u.readU64 ((B.off ⟨n, hn⟩).o.argsBuf + TradeArgs.freshCtxOff) =
    sN.readU64 ((B.off ⟨n, hn⟩).o.argsBuf + TradeArgs.freshCtxOff)
  hWrMem : MemStackOr sN u (fun _ => False)
  hMem0U : MemBelowBoundOr f.ctxBuf.toNat sLoop u
    (BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt))
  H : SettledMultiHyps 752 (B.off ⟨n, hn⟩).o.mode f.dData
    (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
    (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
    (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
    (B.off ⟨n, hn⟩).o.argsBuf u
  hD : H.D = (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).1
  hM : H.M = (B.off ⟨n, hn⟩).M0
  hHL : H.HL = batchHdrL
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
    (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
  hHS : H.HS = batchHdrS
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
    (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
  hLL : H.LL = (B.off ⟨n, hn⟩).LL0
  hLS : H.LS = (B.off ⟨n, hn⟩).LS0
  hSlotL : H.slotL = (B.off ⟨n, hn⟩).slotL
  hSlotS : H.slotS = (B.off ⟨n, hn⟩).slotS
  hQty : H.qty = (B.off ⟨n, hn⟩).fq0
  hPx : H.execPrice = (B.off ⟨n, hn⟩).px0

def batch_step_buildHyps {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) : BatchStepSetup B hn sN := by
  let idx : Fin f.k.toNat := ⟨n, hn⟩
  let O := B.off idx
  let st := batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)
  let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
  let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
  let HL := batchHdrL st.2.1 st.2.2 O.o.mode O.o.takerIsLong
  let HS := batchHdrS st.2.1 st.2.2 O.o.mode O.o.takerIsLong
  let BW := BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt)
  have hPres := batch_read_preserved B I idx
  have hPxEq : sN.readU64 (f.mcData + 16 + UInt64.ofNat n * 16) = O.px0 := hPres.2.1
  have hFqEq : sN.readU64 (f.mcData + 16 + UInt64.ofNat n * 16 + 8) = O.fq0 := hPres.2.2.1
  have hLeg : validateMatcherLeg (O.o.mcData + 16 + UInt64.ofNat n * 16) O.o.maxQty O.o.limitPrice
      (if offerTakerBuys O.o.mode O.o.takerIsLong then 1 else 0) sN = .ok (O.px0, O.fq0) sN := by
    rw [O.ctx0]
    have hV := validateMatcherLeg_general (mcData := f.mcData) (i := UInt64.ofNat n)
      (maxQty := O.o.maxQty) (limitPrice := O.o.limitPrice) (mode := O.o.mode)
      (takerIsLong := O.o.takerIsLong) (s := sN) (hPxEq.symm ▸ O.pxRange0)
      (hFqEq.symm ▸ O.fqRange0) (hPxEq.symm ▸ O.limitOk0)
    rw [hPxEq, hFqEq] at hV
    exact hV
  let u := writeOfferState O.o O.px0 O.fq0 sN
  have hWr : matcherOfferWrite O.o O.px0 O.fq0 sN = .ok () u := rfl
  have hCtxLe : f.ctxBuf.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans (Nat.le_add_right _ 40) B.ctxHi
  have hWrF := matcherOfferWrite_facts_general O.argsBound hCtxLe hWr
  have hWrMem : MemStackOr sN u (fun _ => False) := fun x hx =>
    hWrF.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hCtxLe)) Or.inr)
  have hSlU0 : u.slot = sLoop.slot := hWrF.2.2.1.trans I.hMeta.1
  have hHdrL : PortfolioHeader.read sN pL = HL := by
    unfold pL HL offerLongPfl batchHdrL
    split
    · exact I.hHlp
    · exact I.hHt
  have hHdrS : PortfolioHeader.read sN pS = HS := by
    unfold pS HS offerShortPfl batchHdrS
    split
    · exact I.hHt
    · exact I.hHlp
  have hMkWr : readPubkey u (AccountView.keyPtr O.o.mkt) = readPubkey sN (AccountView.keyPtr O.o.mkt) := by
    simpa only [u64_add_0] using
      hWrMem.readPubkey_outside O.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hMkU : readPubkey u (AccountView.keyPtr O.o.mkt) = readPubkey sLoop (AccountView.keyPtr O.o.mkt) :=
    hMkWr.trans hPres.2.2.2
  have hLim0 : (if O.o.limitPrice != 0 then (1 : UInt8) else 0) = 0 → O.o.limitPrice = 0 := by
    intro h0
    by_cases hnz : O.o.limitPrice = 0
    · exact hnz
    · exfalso
      have ht : (O.o.limitPrice != 0) = true := bne_iff_ne.mpr hnz
      rw [ht] at h0
      exact absurd h0 (by decide)
  have hMem0U : MemBelowBoundOr f.ctxBuf.toNat sLoop u BW :=
    I.hMem.trans_same (hWrF.1.weaken fun _ h => h.elim)
  have hRoomU : StackRoom u 752 := by
    have h752 : 752 ≤ 752 * (f.k.toNat - n) := Nat.le_mul_of_pos_right 752 (by omega)
    exact (I.hRoom.mono h752).of_sp_eq hWrF.2.1
  exact
    { u := u, hReadN := hPres.1, hLeg := hLeg, hWr := hWr, hSpU := hWrF.2.1, hSlU := hWrF.2.2.1,
      hRdFc := hWrF.2.2.2.2.2.2.2.2, hWrMem := hWrMem, hMem0U := hMem0U,
      H :=
        { D := st.1, M := O.M0, HL := HL, HS := HS, LL := O.LL0, LS := O.LS0,
          slotL := O.slotL, slotS := O.slotS, mktKey := AccountView.keyPtr O.o.mkt,
          qty := O.fq0, execPrice := O.px0, freshCtx := O.freshCtx,
          allowWide := if O.o.limitPrice != 0 then 1 else 0,
          hiL := O.hiL, hiS := O.hiS, room := hRoomU,
          align := by
            rw [hWrF.2.1]
            exact I.hMeta.2.trans B.align0,
          modeRead := fun hm => hWrF.2.2.2.2.1.trans hm,
          argsRead := ⟨hWrF.2.2.2.1, hWrF.2.2.2.2.2.1, hWrF.2.2.2.2.2.2.1,
            hWrF.2.2.2.2.2.2.2.1, hWrF.2.2.2.2.2.2.2.2.trans (I.hFresh idx)⟩,
          cL := ⟨(Dex.read_eq_of_memStackOr O.quad.pfL.vd hWrMem fun _ _ h => h).trans I.hDex,
            (Market.read_eq_of_memStackOr O.quad.pfL.vm hWrMem fun _ _ h => h).trans
              (I.hMkt idx (Nat.le_refl _)),
            (PortfolioHeader.read_eq_of_memStackOr (O.quad.pfL.leg O.hiL).vp hWrMem
              fun _ _ h => h).trans hHdrL,
            (Leg.read_eq_of_memStackOr (O.quad.pfL.leg O.hiL).vl hWrMem
              fun _ _ h => h).trans (I.hLegL idx (Nat.le_refl _)),
            MemStackOr.refl _ _⟩,
          cS := ⟨(Dex.read_eq_of_memStackOr O.quad.pfS.vd hWrMem fun _ _ h => h).trans I.hDex,
            (Market.read_eq_of_memStackOr O.quad.pfS.vm hWrMem fun _ _ h => h).trans
              (I.hMkt idx (Nat.le_refl _)),
            (PortfolioHeader.read_eq_of_memStackOr (O.quad.pfS.leg O.hiS).vp hWrMem
              fun _ _ h => h).trans hHdrS,
            (Leg.read_eq_of_memStackOr (O.quad.pfS.leg O.hiS).vl hWrMem
              fun _ _ h => h).trans (I.hLegS idx (Nat.le_refl _)),
            MemStackOr.refl _ _⟩,
          statusOk := O.statusOk,
          findL := findLegLoop_of_mem_agree O.quad.pfL O.M0.marketId 0 (fun x hx =>
            hWrMem x fun hF => hF.elim
              (fun hlt => absurd (Nat.le_trans O.quad.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)
            (I.hFindL idx (Nat.le_refl _)),
          findS := findLegLoop_of_mem_agree O.quad.pfS O.M0.marketId 0 (fun x hx =>
            hWrMem x fun hF => hF.elim
              (fun hlt => absurd (Nat.le_trans O.quad.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)
            (I.hFindS idx (Nat.le_refl _)),
          mktKeyL := O.mktKeyL0.trans hMkU.symm, mktKeyS := O.mktKeyS0.trans hMkU.symm,
          mktKeyValid := O.mktKeyValid, mktKeyNotStack := O.mktKeyNotStack,
          actL := O.actL, actS := O.actS, sideL := O.sideL, sideS := O.sideS,
          oiLPos := O.oiLPos, oiSPos := O.oiSPos, adlL := O.adlL, adlS := O.adlS,
          mktL := O.mktL, mktS := O.mktS, qtyPos := O.fqRange0.1, leL := O.leL, leS := O.leS,
          remPosL := O.remPosL, remPosS := O.remPosS, cntL := O.cntL, cntS := O.cntS,
          settleL := B.settleL idx, settleS := B.settleS idx,
          fullMmL := hSlU0 ▸ B.fullMmL idx, fullImL := hSlU0 ▸ B.fullImL idx,
          fullMmS := hSlU0 ▸ B.fullMmS idx, fullImS := hSlU0 ▸ B.fullImS idx,
          fitsRedL := hSlU0 ▸ B.fitsRedL idx, fitsRedS := hSlU0 ▸ B.fitsRedS idx,
          clampOk := fun hAw => O.clampOk (hLim0 hAw), sprBound := O.sprBound,
          payS := hSlU0 ▸ B.payS idx, recvL := hSlU0 ▸ B.recvL idx,
          payL := hSlU0 ▸ B.payL idx, recvS := hSlU0 ▸ B.recvS idx,
          freshNz := fun _ _ => O.freshNz,
          multiGateL := fun h0 hLt t hBt hPt hLt' hMt hSib => by
            have hMemT : MemBelowBoundOr f.ctxBuf.toNat sLoop t BW :=
              hMem0U.trans_same (fun x hx => hBt.1 x fun h => hx (h.elim
                (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_trans (hWrF.2.1 ▸ I.hSp) B.ctxAbove)))
                (fun hw => Or.inr (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw))))
            rw [hSlU0] at hPt hLt' ⊢
            refine B.multiGateL idx h0 hLt t (batch_sp_le_fresh B I idx hWrF.2.1 hBt)
              (batch_freshMem_preserved B hn I idx hWr hWrF.2.1 hBt) hMemT hPt hLt' hMt
              (batch_otherMkts_preserved B hn I hWrF.2.1 hWrMem hBt)
              (batch_done_leg_L B hn I hWrMem hSib) fun j hj hUnt =>
              batch_untouched_leg hn hWrMem O.quad.pfL (by
                unfold BatchStep0Offer.lpSlot BatchStep0Offer.takerSlot
                cases offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
                all_goals rfl) (by
                intro k hk hU
                dsimp only [O, idx] at hU ⊢
                cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
                · simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hU ⊢
                  exact I.hUntTaker k hk hU
                · simp only [offerLongPfl, hb, ↓reduceIte] at hU ⊢
                  exact I.hUntLp k hk hU) hSib hj hUnt,
          multiGateS := fun h0 hGt t hBt hPt hLt' hMt hSib => by
            have hMemT : MemBelowBoundOr f.ctxBuf.toNat sLoop t BW :=
              hMem0U.trans_same (fun x hx => hBt.1 x fun h => hx (h.elim
                (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_trans (hWrF.2.1 ▸ I.hSp) B.ctxAbove)))
                (fun hw => Or.inr (quadWall_sub_batchWall idx O.o.mode O.o.takerIsLong hw))))
            rw [hSlU0] at hPt hLt' ⊢
            refine B.multiGateS idx h0 hGt t (batch_sp_le_fresh B I idx hWrF.2.1 hBt)
              (batch_freshMem_preserved B hn I idx hWr hWrF.2.1 hBt) hMemT hPt hLt' hMt
              (batch_otherMkts_preserved B hn I hWrF.2.1 hWrMem hBt)
              (batch_done_leg_S B hn I hWrMem hSib) fun j hj hUnt =>
              batch_untouched_leg hn hWrMem O.quad.pfS (by
                unfold BatchStep0Offer.lpSlot BatchStep0Offer.takerSlot
                cases offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
                all_goals rfl) (by
                intro k hk hU
                dsimp only [O, idx] at hU ⊢
                cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
                · simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hU ⊢
                  exact I.hUntLp k hk hU
                · simp only [offerShortPfl, hb, ↓reduceIte] at hU ⊢
                  exact I.hUntTaker k hk hU) hSib hj hUnt },
      hD := rfl, hM := rfl, hHL := rfl, hHS := rfl, hLL := rfl, hLS := rfl,
      hSlotL := rfl, hSlotS := rfl, hQty := rfl, hPx := rfl }

end Percolator.Verify.TypedOp23SettledBatchFrame

#print axioms Percolator.Verify.TypedOp23SettledBatchFrame.batch_step_buildHyps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchFrame."
