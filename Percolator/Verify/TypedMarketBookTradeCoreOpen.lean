import Percolator.Verify.TypedMarketBookTradeCore1

/-!
# `tradeCore` Mode 0 (`open_book`) Preserves `TwoPflBookRel` (Issue #146)

Proves `findOrAlloc_book_quad`, `settle_book_quad`, and `open_book` (`tradeCore`, `mode = 0`).
-/

namespace Percolator.Verify.TypedMarketBookTradeCoreOpen

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedMarketSumsTransport TypedMarketSumsT1
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules TypedKernelInvPfl
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookTwoPfl TypedMarketBookT2Aux TypedMarketBookTradeRules
open TypedMarketBookTradeCore1

theorem findOrAlloc_book_quad {d m p1 p2 key mid i : Ptr} {mk : Pubkey} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : MktKeyOk d m p1 p2 key mk s) (h : findOrAllocLegSlot p1 key mid s = .ok i t) :
    i.toNat < 8 ∧ StackStep s t 0 ∧ MktKeyOk d m p1 p2 key mk t ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (Leg.read t (legPtrAt p1 i)).active ≠ 0 ∧ (Leg.read t (legPtrAt p1 i)).marketId = mid ∧
    (Leg.read t (legPtrAt p1 i)).market = mk ∧
    (∀ mk', svmPflLong t p1 mk' = svmPflLong s p1 mk' ∧ svmPflShort t p1 mk' = svmPflShort s p1 mk' ∧
      svmPflActive t p1 mk' = svmPflActive s p1 mk' ∧ svmPflPosPnl t p1 mk' = svmPflPosPnl s p1 mk') ∧
    (SvmPflWf s p1 →
      ((Leg.read t (legPtrAt p1 i)).side = SIDE_FLAT → (Leg.read t (legPtrAt p1 i)).rawBasis = 0) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → LegWf (Leg.read t (legPtrAt p1 j))) ∧
      (∀ a b : UInt64, a.toNat < 8 → b.toNat < 8 →
        (Leg.read t (legPtrAt p1 a)).active ≠ 0 → (Leg.read t (legPtrAt p1 b)).active ≠ 0 →
        (Leg.read t (legPtrAt p1 a)).marketId = (Leg.read t (legPtrAt p1 b)).marketId → a = b)) := by
  obtain ⟨hi, hd, hm, hoth, hact, hmid, hmkt, hcase⟩ :=
    findOrAllocLegSlot_book qf.pfL hK.disj1 (Nat.le_of_lt hK.valid.2) h
  obtain ⟨_, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres qf.pfL key mid h
  have hMem := mem.to_memStackOr hHi
  refine ⟨hi, PeelFrameAuto.StackStep.of_sp_eq 0 hsp, hK.of_pfl1 hMem, hd, hm,
    quad_pfl1_other qf hMem, hoth, hact, hmid, hmkt.trans hK.val, ?_, ?_⟩
  · intro mk'
    rcases hcase with ⟨rfl, _⟩ | ⟨_, h0, hfl, hr0, hp0, _⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have hS := svmPfl_single_slot (mk := mk') hi hoth
      have hneL : SIDE_FLAT ≠ SIDE_LONG := by decide
      have hneS : SIDE_FLAT ≠ SIDE_SHORT := by decide
      simp only [slotLong, slotShort, slotActive, slotPosPnl, h0, hfl, hp0, hneL, hneS,
        UInt64.toNat_zero, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, ite_self,
        Nat.add_zero] at hS
      exact hS
  · intro wp
    refine ⟨fun hfl => ?_, fun j hj hne => (hoth j hj hne).symm ▸ wp.1 j hj, fun a b ha hb ha1 hb1 heq => ?_⟩
    · rcases hcase with ⟨rfl, hact0⟩ | ⟨_, _, _, hr0, _, _⟩
      · rcases wp.1 i hi hact0 with ⟨hO | hO, _⟩ | ⟨_, hr0, _⟩
        · exact absurd (hfl.symm.trans hO) (by decide)
        · exact absurd (hfl.symm.trans hO) (by decide)
        · exact hr0
      · exact hr0
    rcases hcase with ⟨rfl, _⟩ | ⟨hNone, _, _, _, _, _⟩
    · exact wp.2 a b ha hb ha1 hb1 heq
    · by_cases ea : a = i
      · subst a
        by_cases eb : b = i
        · exact eb.symm
        · rw [hoth b hb eb] at hb1 heq
          rcases hNone b hb with h0 | hne
          · exact absurd h0 hb1
          · exact absurd (heq.symm.trans hmid) hne
      · by_cases eb : b = i
        · subst b
          rw [hoth a ha ea] at ha1 heq
          rcases hNone a ha with h0 | hne
          · exact absurd h0 ha1
          · exact absurd (heq.trans hmid) hne
        · rw [hoth a ha ea] at ha1 heq
          rw [hoth b hb eb] at hb1 heq
          exact wp.2 a b ha hb ha1 hb1 heq

theorem settle_book_quad {d m p1 p2 i cur rr : Ptr} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (hi : i.toNat < 8) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p1 i cur false s = .ok rr t) :
    StackStep s t 56 ∧ SettleBookRel d m p1 i s t ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) := by
  have sf := settleAndRefreshLeg_frame qf.pfL hi room h
  exact ⟨sf.stack, settleAndRefreshLeg_book qf.pfL hi room h,
    quad_triWall_other qf (sf.toSymFrame.to_memStackOr room.2)⟩

theorem checkedAdd64_toNat {a b r : UInt64} {s t : SvmState}
    (h : checkedAdd64 a b s = .ok r t) :
    t = s ∧ r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd64 at h
  obtain ⟨hLe, h⟩ := bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe)
  have ha := UInt64.toNat_lt_size a
  have hb := UInt64.toNat_lt_size b
  have hSz : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_add] at h1 ⊢
  by_cases hlt : a.toNat + b.toNat < UInt64.size
  · exact ⟨rfl, Nat.mod_eq_of_lt hlt⟩
  · have hge : UInt64.size ≤ a.toNat + b.toNat := Nat.le_of_not_lt hlt
    have hlt2 : a.toNat + b.toNat - UInt64.size < UInt64.size := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h1
    omega

theorem peel_ca64 {α : Type} {a b : UInt64} {k : UInt64 → SolanaM α} {r : α} {s t : SvmState}
    (h : (checkedAdd64 a b >>= k) s = .ok r t) :
    ∃ v, v.toNat = a.toNat + b.toNat ∧ k v s = .ok r t := by
  obtain ⟨v, s', h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hn⟩ := checkedAdd64_toNat h1
  exact ⟨v, hn, h2⟩

theorem open_fee_cont {d m pL pS qty execPrice markP maxOi' fee : Ptr} {k : SolanaM Unit} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if fee > 0 then do
        let cL ← PortfolioHeader.get_capital pL
        let cS ← PortfolioHeader.get_capital pS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pL (cL - fee)
        PortfolioHeader.set_capital pS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty execPrice markP maxOi'
        k
      else k) s = .ok () s') :
    ∃ u, StackStep s u 0 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () s' := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · obtain ⟨cL, _, h2⟩ := SvmPeel.bind_pureM_ok h1
    obtain ⟨cS, _, h3⟩ := SvmPeel.bind_pureM_ok h2
    obtain ⟨_, h4⟩ := SvmPeel.bind_require_ok h3
    obtain ⟨_, s1, hc1, h5⟩ := (bind_ok_iff ..).mp h4
    obtain ⟨st1, br1⟩ := BookReadPres.of_setCap qf hHi hc1
    obtain ⟨_, s2, hc2, h6⟩ := (bind_ok_iff ..).mp h5
    have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans st1.2 hHi
    obtain ⟨st2, br2⟩ := BookReadPres.of_setCap qf.swap hHi1 hc2
    obtain ⟨w, _, h7⟩ := peel_ca64 h6
    obtain ⟨_, s3, hc3, h8⟩ := (bind_ok_iff ..).mp h7
    have hHi2 : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans st2.2 hHi1
    obtain ⟨st3, br3⟩ := BookReadPres.of_creditFee qf hHi2 hc3
    obtain ⟨_, s4, hc4, h9⟩ := (bind_ok_iff ..).mp h8
    have hHi3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans st3.2 hHi2
    obtain ⟨st4, br4⟩ := BookReadPres.of_premium qf hHi3 hc4
    exact ⟨s4, ((st1.trans st2).trans (st3.trans st4)).mono (by decide),
      ((br1.trans br2.swap).trans br3).trans br4, h9⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, h1⟩

theorem open_tail_book {d m pL pS iL iS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS cur freshCtx : Ptr}
    {mk : Pubkey} {s s' : SvmState} (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (room : StackRoom s 720)
    (hRL : rL'.toNat = (Market.read s m).rawBasisLong.toNat + rawAddL.toNat)
    (hRS : rS'.toNat = (Market.read s m).rawBasisShort.toNat + rawAddS.toNat)
    (hMktL : (Leg.read s (legPtrAt pL iL)).market = mk)
    (hSideL : (Leg.read s (legPtrAt pL iL)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt pL iL)).side = SIDE_LONG)
    (hMktS : (Leg.read s (legPtrAt pS iS)).market = mk)
    (hSideS : (Leg.read s (legPtrAt pS iS)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt pS iS)).side = SIDE_SHORT)
    (h : (do
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m pL iL SIDE_LONG rawAddL cur
      creditLegRaw m pS iS SIDE_SHORT rawAddS cur
      requirePortfolioIm pL freshCtx cur
      requirePortfolioIm pS freshCtx cur : SolanaM Unit) s = .ok () s') :
    StackStep s s' 720 ∧ Dex.read s' d = Dex.read s d ∧
    (Market.read s' m).marketId = (Market.read s m).marketId ∧
    (Market.read s' m).status = (Market.read s m).status ∧
    (Market.read s' m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read s' m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read s' m).rawBasisLong.toNat = (Market.read s m).rawBasisLong.toNat + rawAddL.toNat ∧
    (Market.read s' m).rawBasisShort.toNat = (Market.read s m).rawBasisShort.toNat + rawAddS.toNat ∧
    (Market.read s' m).activeLegs.toNat = (Market.read s m).activeLegs.toNat +
      (if (Leg.read s (legPtrAt pL iL)).side = SIDE_FLAT then 1 else 0) +
      (if (Leg.read s (legPtrAt pS iS)).side = SIDE_FLAT then 1 else 0) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    (Leg.read s' (legPtrAt pL iL)).active = (Leg.read s (legPtrAt pL iL)).active ∧
    (Leg.read s' (legPtrAt pL iL)).market = mk ∧
    (Leg.read s' (legPtrAt pL iL)).marketId = (Leg.read s (legPtrAt pL iL)).marketId ∧
    (Leg.read s' (legPtrAt pL iL)).side = SIDE_LONG ∧
    (Leg.read s' (legPtrAt pL iL)).rawBasis.toNat = (Leg.read s (legPtrAt pL iL)).rawBasis.toNat + rawAddL.toNat ∧
    (Leg.read s' (legPtrAt pL iL)).posPnl = (Leg.read s (legPtrAt pL iL)).posPnl ∧
    (Leg.read s' (legPtrAt pS iS)).active = (Leg.read s (legPtrAt pS iS)).active ∧
    (Leg.read s' (legPtrAt pS iS)).market = mk ∧
    (Leg.read s' (legPtrAt pS iS)).marketId = (Leg.read s (legPtrAt pS iS)).marketId ∧
    (Leg.read s' (legPtrAt pS iS)).side = SIDE_SHORT ∧
    (Leg.read s' (legPtrAt pS iS)).rawBasis.toNat = (Leg.read s (legPtrAt pS iS)).rawBasis.toNat + rawAddS.toNat ∧
    (Leg.read s' (legPtrAt pS iS)).posPnl = (Leg.read s (legPtrAt pS iS)).posPnl := by
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  have hMw : (do
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS' : SolanaM Unit) s = .ok () s6 := by
    simp only [bind_ok_iff]
    exact ⟨(), s1, h1, (), s2, h2, (), s3, h3, (), s4, h4, (), s5, h5, h6⟩
  obtain ⟨stM, hdM, hmM, hlM1, hlM2⟩ := mktWrite_book qf room.2 hMw
  obtain ⟨_, s7, hCL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, hCS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s9, hIL, hIS⟩ := (bind_ok_iff ..).mp h
  have r6 := stM.room_after (need := 720) room
  obtain ⟨cLd, cLmid, cLst, cLpool, cLrl, cLrs, cLpnl, cLact, cLlact, cLlmkt, cLlmid, cLlpnl, cLlside, cLlraw, cLoth⟩ :=
    creditLegRaw_book qf.pfL hiL (r6.mono (by decide)) hCL
  obtain ⟨stCL, hCLo⟩ := quad_rawLeg_other (side := some SIDE_LONG) qf hiL (r6.mono (by decide)) hCL
  have r7 := stCL.room_after (need := 680) r6
  obtain ⟨cSd, cSmid, cSst, cSpool, cSrl, cSrs, cSpnl, cSact, cSlact, cSlmkt, cSlmid, cSlpnl, cSlside, cSlraw, cSoth⟩ :=
    creditLegRaw_book qf.pfS hiS (r7.mono (by decide)) hCS
  obtain ⟨stCS, hCSo⟩ := quad_rawLeg_other (side := some SIDE_SHORT) qf.swap hiS (r7.mono (by decide)) hCS
  have r8 := stCS.room_after (need := 640) r7
  have hr81 := r8.1
  obtain ⟨fIL, stIL⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf (by omega) r8.2 hIL
  have bIL := BookReadPres.of_stack qf (fIL.to_memStackOr r8.2)
  have r9 := stIL.room_after (need := 320) r8
  have hr91 := r9.1
  obtain ⟨fIS, stIS⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf (by omega) r9.2 hIS
  have bIS := BookReadPres.of_stack qf (fIS.to_memStackOr r9.2)
  have hD9 : Dex.read s' d = Dex.read s8 d :=
    (Dex.read_eq_of_memStackOr qf.pfL.vd (fIS.to_memStackOr r9.2) fun _ _ => id).trans
      (Dex.read_eq_of_memStackOr qf.pfL.vd (fIL.to_memStackOr r8.2) fun _ _ => id)
  have bIm := bIL.trans bIS
  have hSL : (Leg.read s7 (legPtrAt pL iL)).side = SIDE_LONG := by
    rw [cLlside, hlM1 iL hiL]
    rcases hSideL with hF | hL
    · simp [hF]
    · simp [hL]
  have hSS : (Leg.read s8 (legPtrAt pS iS)).side = SIDE_SHORT := by
    rw [cSlside, hCLo iS hiS, hlM2 iS hiS]
    rcases hSideS with hF | hS
    · simp [hF]
    · simp [hS]
  refine ⟨(((stM.trans stCL).trans stCS).trans (stIL.trans stIS)).mono (by decide),
    hD9.trans (cSd.trans (cLd.trans hdM)),
    bIm.mid.trans (cSmid.trans (cLmid.trans (by rw [hmM]))),
    bIm.status.trans (cSst.trans (cLst.trans (by rw [hmM]))),
    bIm.pool.trans (cSpool.trans (cLpool.trans (by rw [hmM]))),
    bIm.pnl.trans (cSpnl.trans (cLpnl.trans (by rw [hmM]))),
    by
      rw [bIm.rawL, cSrl, cLrl, hmM]
      exact hRL,
    by
      rw [bIm.rawS, cSrs, cLrs, hmM]
      exact hRS,
    by
      rw [bIm.actL, cSact, cLact, hCLo iS hiS, hlM2 iS hiS, hlM1 iL hiL, hmM],
    fun j hj hne => (bIm.legs1 j hj).trans ((hCSo j hj).trans ((cLoth j hj hne).trans (hlM1 j hj))),
    fun j hj hne => (bIm.legs2 j hj).trans ((cSoth j hj hne).trans ((hCLo j hj).trans (hlM2 j hj))),
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, cLlact, hlM1 iL hiL],
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, cLlmkt, hlM1 iL hiL, hMktL],
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, cLlmid, hlM1 iL hiL],
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, hSL],
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, cLlraw, hlM1 iL hiL],
    by rw [bIm.legs1 iL hiL, hCSo iL hiL, cLlpnl, hlM1 iL hiL],
    by rw [bIm.legs2 iS hiS, cSlact, hCLo iS hiS, hlM2 iS hiS],
    by rw [bIm.legs2 iS hiS, cSlmkt, hCLo iS hiS, hlM2 iS hiS, hMktS],
    by rw [bIm.legs2 iS hiS, cSlmid, hCLo iS hiS, hlM2 iS hiS],
    by rw [bIm.legs2 iS hiS, hSS],
    by rw [bIm.legs2 iS hiS, cSlraw, hCLo iS hiS, hlM2 iS hiS],
    by rw [bIm.legs2 iS hiS, cSlpnl, hCLo iS hiS, hlM2 iS hiS]⟩

#print axioms findOrAlloc_book_quad
#print axioms settle_book_quad
#print axioms open_tail_book

end Percolator.Verify.TypedMarketBookTradeCoreOpen

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCoreOpen."
