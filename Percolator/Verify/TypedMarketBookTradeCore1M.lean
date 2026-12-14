import Percolator.Verify.TypedMarketBookTradeCoreOpen

/-!
# `tradeCore` Mode 1 (`bilateralReduceCore_book` & `close_book`) (Issue #146)

Proves `bilateralReduceCore_book` and `close_book` (`tradeCore`, `mode = 1`) preserving `TwoPflBookRel`.
-/

namespace Percolator.Verify.TypedMarketBookTradeCore1M

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedMarketSumsTransport TypedMarketSumsT1
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules TypedKernelInvPfl
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookTwoPfl TypedMarketBookT2Aux TypedMarketBookTradeRules
open TypedMarketBookTradeCore1 TypedMarketBookTradeCoreOpen

theorem optCloseCap_cont {d m pL pS r oi rm : Ptr} {k : SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 8)
    (h : (if r > 0 then do
        SolanaM.require ((← legCloseCap r oi rm) > 0) PErr.invalidParams
        k
      else k) s = .ok () t) :
    ∃ u, StackStep s u 8 ∧ BookReadPres d m pL pS s u ∧ Dex.read u d = Dex.read s d ∧ k u = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · obtain ⟨_, s1, hc, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨fc, stc⟩ := closeCap_frame room.1 room.2 hc
    obtain ⟨_, h3⟩ := SvmPeel.bind_require_ok h2
    have hMem := fc.to_memStackOr room.2
    exact ⟨s1, stc, BookReadPres.of_stack qf hMem, Dex.read_eq_of_memStackOr qf.pfL.vd hMem fun _ _ => id, h3⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, rfl, h1⟩

theorem optIm_cont {d m pL pS freshCtx cur execPrice markP : Ptr} {k : SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 320)
    (h : (if execPrice != 0 && execPrice != markP then do
        if execPrice > markP then requirePortfolioIm pS freshCtx cur
        else requirePortfolioIm pL freshCtx cur
        k
      else k) s = .ok () t) :
    ∃ u, StackStep s u 320 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · obtain ⟨_, u, hI, hk⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨fI, stI⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf room.1 room.2 hI
      exact ⟨u, stI, BookReadPres.of_stack qf (fI.to_memStackOr room.2), hk⟩
    · obtain ⟨_, u, hI, hk⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨fI, stI⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf room.1 room.2 hI
      exact ⟨u, stI, BookReadPres.of_stack qf (fI.to_memStackOr room.2), hk⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, h1⟩

/-- `bilateralReduceCore` decrements `rawBasisLong/Short`, `activeLegs` (per flattened leg),
    and both legs' `rawBasis`, leaving `Dex`, `totalPosPnl`, `realizedPool`, and other legs unchanged. -/
theorem bilateralReduceCore_book {d m pL pS iL iS qty redL redS cur : Ptr} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (room : StackRoom s 112)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cur true s = .ok () s') :
    StackStep s s' 112 ∧ Dex.read s' d = Dex.read s d ∧
    (Market.read s' m).marketId = (Market.read s m).marketId ∧
    (Market.read s' m).status = (Market.read s m).status ∧
    (Market.read s' m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read s' m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read s' m).rawBasisLong.toNat + redL.toNat = (Market.read s m).rawBasisLong.toNat ∧
    (Market.read s' m).rawBasisShort.toNat + redS.toNat = (Market.read s m).rawBasisShort.toNat ∧
    (Market.read s' m).activeLegs.toNat +
      (if (Leg.read s (legPtrAt pL iL)).rawBasis = redL then 1 else 0) +
      (if (Leg.read s (legPtrAt pS iS)).rawBasis = redS then 1 else 0) =
      (Market.read s m).activeLegs.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    (Leg.read s' (legPtrAt pL iL)).active = (Leg.read s (legPtrAt pL iL)).active ∧
    (Leg.read s' (legPtrAt pL iL)).market = (Leg.read s (legPtrAt pL iL)).market ∧
    (Leg.read s' (legPtrAt pL iL)).marketId = (Leg.read s (legPtrAt pL iL)).marketId ∧
    (Leg.read s' (legPtrAt pL iL)).posPnl = (Leg.read s (legPtrAt pL iL)).posPnl ∧
    (Leg.read s' (legPtrAt pL iL)).side =
      (if (Leg.read s (legPtrAt pL iL)).rawBasis = redL then SIDE_FLAT else (Leg.read s (legPtrAt pL iL)).side) ∧
    (Leg.read s' (legPtrAt pL iL)).rawBasis.toNat + redL.toNat = (Leg.read s (legPtrAt pL iL)).rawBasis.toNat ∧
    ((Leg.read s (legPtrAt pL iL)).rawBasis = redL → (Leg.read s' (legPtrAt pL iL)).lockedMm = 0) ∧
    (Leg.read s' (legPtrAt pS iS)).active = (Leg.read s (legPtrAt pS iS)).active ∧
    (Leg.read s' (legPtrAt pS iS)).market = (Leg.read s (legPtrAt pS iS)).market ∧
    (Leg.read s' (legPtrAt pS iS)).marketId = (Leg.read s (legPtrAt pS iS)).marketId ∧
    (Leg.read s' (legPtrAt pS iS)).posPnl = (Leg.read s (legPtrAt pS iS)).posPnl ∧
    (Leg.read s' (legPtrAt pS iS)).side =
      (if (Leg.read s (legPtrAt pS iS)).rawBasis = redS then SIDE_FLAT else (Leg.read s (legPtrAt pS iS)).side) ∧
    (Leg.read s' (legPtrAt pS iS)).rawBasis.toNat + redS.toNat = (Leg.read s (legPtrAt pS iS)).rawBasis.toNat ∧
    ((Leg.read s (legPtrAt pS iS)).rawBasis = redS → (Leg.read s' (legPtrAt pS iS)).lockedMm = 0) := by
  unfold bilateralReduceCore at h
  obtain ⟨oiL, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨oiS, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rMktL, hRML, h⟩ := SvmPeel.bind_pureM_ok h
  have hRMLEq : (Market.read s m).rawBasisLong = rMktL := ((loadU64_ok_iff ..).mp hRML).1.symm
  obtain ⟨rMktS, hRMS, h⟩ := SvmPeel.bind_pureM_ok h
  have hRMSEq : (Market.read s m).rawBasisShort = rMktS := ((loadU64_ok_iff ..).mp hRMS).1.symm
  obtain ⟨hReq1, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rLegL, hRLL, h⟩ := SvmPeel.bind_pureM_ok h
  have hRLLEq : (Leg.read s (legPtrAt pL iL)).rawBasis = rLegL := ((loadU64_ok_iff ..).mp hRLL).1.symm
  obtain ⟨rLegS, hRLS, h⟩ := SvmPeel.bind_pureM_ok h
  have hRLSEq : (Leg.read s (legPtrAt pS iS)).rawBasis = rLegS := ((loadU64_ok_iff ..).mp hRLS).1.symm
  obtain ⟨hReq2, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hReq1 hReq2
  have hLeML : redL.toNat ≤ rMktL.toNat := hReq1.1.2
  have hLeMS : redS.toNat ≤ rMktS.toNat := hReq1.2
  have hLeLL : redL.toNat ≤ rLegL.toNat := hReq2.1
  have hLeLS : redS.toNat ≤ rLegS.toNat := hReq2.2
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨adlL', s1, hA1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fA1, stA1, _⟩ := deriveAdl_frame (Nat.le_trans (by decide) room.1) room.2 hA1
  have bA1 := BookReadPres.of_stack qf (fA1.to_memStackOr room.2)
  have r1 := stA1.room_after (need := 104) room
  obtain ⟨adlS', s2, hA2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fA2, stA2, _⟩ := deriveAdl_frame (Nat.le_trans (by decide) r1.1) r1.2 hA2
  have bA2 := BookReadPres.of_stack qf (fA2.to_memStackOr r1.2)
  have r2 := stA2.room_after (need := 96) r1
  simp only [↓reduceIte] at h
  obtain ⟨s3, stC1, bC1, hdC1, h⟩ := optCloseCap_cont qf (r2.mono (by decide)) h
  have r3 := stC1.room_after (need := 88) r2
  obtain ⟨s4, stC2, bC2, hdC2, h⟩ := optCloseCap_cont qf (r3.mono (by decide)) h
  have r4 := stC2.room_after (need := 80) r3
  have bPre := ((bA1.trans bA2).trans bC1).trans bC2
  have hdPre : Dex.read s4 d = Dex.read s d :=
    hdC2.trans (hdC1.trans ((Dex.read_eq_of_memStackOr qf.pfL.vd (fA2.to_memStackOr r1.2) fun _ _ => id).trans
      (Dex.read_eq_of_memStackOr qf.pfL.vd (fA1.to_memStackOr room.2) fun _ _ => id)))
  obtain ⟨_, s5a, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5b, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5c, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5d, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5e, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h6, h⟩ := (bind_ok_iff ..).mp h
  have hMw : (do
      Market.set_oiLong m (oiL - qty)
      Market.set_oiShort m (oiS - qty)
      Market.set_rawBasisLong m (rMktL - redL)
      Market.set_rawBasisShort m (rMktS - redS)
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS' : SolanaM Unit) s4 = .ok () s5 := by
    simp only [bind_ok_iff]
    exact ⟨(), s5a, h1, (), s5b, h2, (), s5c, h3, (), s5d, h4, (), s5e, h5, h6⟩
  obtain ⟨stM, hdM, hmM, hlM1, hlM2⟩ := mktWrite_book qf r4.2 hMw
  have r5 := stM.room_after (need := 80) r4
  obtain ⟨_, s6, hDL, hDS⟩ := (bind_ok_iff ..).mp h
  have hLeLL5 : redL.toNat ≤ (Leg.read s5 (legPtrAt pL iL)).rawBasis.toNat := by
    rw [hlM1 iL hiL, bPre.legs1 iL hiL, hRLLEq]
    exact hLeLL
  obtain ⟨dLd, dLmid, dLst, dLpool, dLrl, dLrs, dLpnl, dLact, dLlact, dLlmkt, dLlmid, dLlpnl, dLlside,
      dLlraw, dLllock, dLoth⟩ := debitLegRaw_book qf.pfL hiL (r5.mono (by decide)) hLeLL5 hDL
  obtain ⟨stDL, hDLo⟩ := quad_rawLeg_other (side := none) qf hiL (r5.mono (by decide)) hDL
  have r6 := stDL.room_after (need := 40) r5
  have hLeLS6 : redS.toNat ≤ (Leg.read s6 (legPtrAt pS iS)).rawBasis.toNat := by
    rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS, hRLSEq]
    exact hLeLS
  obtain ⟨dSd, dSmid, dSst, dSpool, dSrl, dSrs, dSpnl, dSact, dSlact, dSlmkt, dSlmid, dSlpnl, dSlside,
      dSlraw, dSllock, dSoth⟩ := debitLegRaw_book qf.pfS hiS r6 hLeLS6 hDS
  obtain ⟨stDS, hDSo⟩ := quad_rawLeg_other (side := none) qf.swap hiS r6 hDS
  refine ⟨((((((stA1.trans stA2).trans stC1).trans stC2).trans stM).trans stDL).trans stDS).mono (by decide),
    dSd.trans (dLd.trans (hdM.trans hdPre)),
    dSmid.trans (dLmid.trans ((congrArg Market.marketId hmM).trans bPre.mid)),
    dSst.trans (dLst.trans ((congrArg Market.status hmM).trans bPre.status)),
    dSpool.trans (dLpool.trans ((congrArg Market.realizedPool hmM).trans bPre.pool)),
    dSpnl.trans (dLpnl.trans ((congrArg Market.totalPosPnl hmM).trans bPre.pnl)),
    by
      rw [dSrl, dLrl, hmM, hRMLEq]
      dsimp only
      rw [u64_sub_toNat hLeML]
      omega,
    by
      rw [dSrs, dLrs, hmM, hRMSEq]
      dsimp only
      rw [u64_sub_toNat hLeMS]
      omega,
    by
      rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS] at dSact
      rw [hlM1 iL hiL, bPre.legs1 iL hiL, hmM] at dLact
      dsimp only at dLact
      rw [bPre.actL] at dLact
      omega,
    fun j hj hne => (hDSo j hj).trans ((dLoth j hj hne).trans ((hlM1 j hj).trans (bPre.legs1 j hj))),
    fun j hj hne => (dSoth j hj hne).trans ((hDLo j hj).trans ((hlM2 j hj).trans (bPre.legs2 j hj))),
    by rw [hDSo iL hiL, dLlact, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlmkt, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlmid, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlpnl, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlside, hlM1 iL hiL, bPre.legs1 iL hiL],
    by
      rw [hDSo iL hiL, dLlraw, hlM1 iL hiL, bPre.legs1 iL hiL, hRLLEq]
      omega,
    fun he => by
      rw [hDSo iL hiL]
      exact dLllock (by
        rw [hlM1 iL hiL, bPre.legs1 iL hiL]
        exact he),
    by rw [dSlact, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlmkt, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlmid, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlpnl, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlside, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by
      rw [dSlraw, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS, hRLSEq]
      omega,
    fun he => dSllock (by
      rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS]
      exact he)⟩

#print axioms bilateralReduceCore_book

end Percolator.Verify.TypedMarketBookTradeCore1M

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore1M."
