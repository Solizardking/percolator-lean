import Percolator.Verify.AbstractLiqMode1ExistsB
namespace Percolator.Verify.AbstractLiqMode1ExistsC
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1HelpersB
  Percolator.Verify.AbstractLiqMode1StackFrame LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
  LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto
  Percolator.Verify.AbstractLiqMode1ExistsA Percolator.Verify.AbstractLiqMode1ExistsB
theorem handleLiquidate_mode1_exists {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧ Mode1Post h sPost := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pfT h.idx h.slot false h.reads
    (h.room.mono (by omega)) h.activeMarket h.openLeg h.risk h.entry h.noPnl h.fits
  simp only [h.noLock, h.noCapital, lockRebal_noCap] at ct0
  have ct : Ctx h.sIn t _ _ _ (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M
      (PortfolioHeader.read t (AccountView.dataPtr h.victim))
      (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)) := ⟨ct0.rd, ct0.rm, rfl, rfl, ct0.w⟩
  have eL := ct0.rl
  have eH := ct0.rh
  generalize Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i) = L1 at ct eL
  generalize PortfolioHeader.read t (AccountView.dataPtr h.victim) = H1 at ct eH
  have st1 : StackStep h.sIn t 56 :=
    ((AbstractTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  obtain ⟨-, nz, ast, amem⟩ := freshSetup_exists h.mkt h.pid 0 0 t (roomT.mono (by omega))
  have setup := mode1_setup (mkt := h.mkt) (pid := h.pid) (tp := h.tokProg) (kp := h.kp) (ko := h.ko)
    (roomT.mono (by omega)) fun X hX =>
      have g := h.guards X ((op17_wall_of_ctx fT ct).trans_same (hX.weaken fun _ => False.elim))
      ⟨g.1, g.2.1⟩
  have ca := ct.stackOnly fT amem
  have aroom : StackRoom (freshSetupState h.mkt h.pid 0 0 t) 1944 := (st1.trans ast).room_after (h.room.mono (by omega))
  obtain ⟨r0, r1, r2, r3⟩ := freshSetup_reads h.mkt h.pid t (roomT.mono (by omega))
  obtain ⟨owner, size, mkey⟩ := h.pubkeys _ (quadL qf h.idx (op17_wall_of_ctx fT ca))
  have capT : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    rw [eH]
    simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2
  have factsT := liveFacts ca fT.vl (pid := (freshSetupState h.mkt h.pid 0 0 t).readU64
      (freshSetupState h.mkt h.pid 0 0 t).stackSp) (slot := h.slot) (owner.trans (congrArg _ r0.symm)) size h.magic
    (eL ▸ sideNe) (eL ▸ h.risk) (by rw [eL]) (eL ▸ h.entry) (by rw [eL]) h.fresh (eL ▸ vM)
    (syncFits_after h.fits (by rw [eL]) (by rw [eL]) vM vI (by rw [eL]) (by rw [eL]) (by rw [eH]) (by rw [eH])
      (eL ▸ Nat.zero_le _) capT)
  obtain ⟨b, fresh, cb, broom⟩ := checkAllLegsFreshLoop_single_live_exists pfT h.idx ca _ h.slot nz
    (aroom.mono (by omega)) (by rw [eL]) h.other
    (suppliedOf h.mkt h.nonzero factsT r2 r1 r3 (mkey.trans (congrArg Leg.market (ca.rl.trans eL)).symm))
  have bstep := AbstractTradeWire3.checkAllLegsFreshLoop_stepB pfT _ h.slot 0 false
    (aroom.mono (by decide)) fresh
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm h.L sideNe h.risk (broom.mono (by omega))
  have eroom : StackRoom e 72 := effStep.1.room_after (broom.mono (by omega))
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff h.M.markPrice POS_SCALE e (by decide)
      (show (eff.toNat * h.M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 from
        (show eff.toNat = effNat h.L h.M by simpa only [effNat] using effVal) ▸ h.fits.1) (eroom.mono (by omega))
  have cv := ((cb.stackOnly fT effStep.2.1).stackOnly fT (memStackOr_false_of_stack notMem))
  have b192 : StackStep (freshSetupState h.mkt h.pid 0 0 t) b 192 := bstep.1.1
  have vroom : StackRoom v 1000 := (b192.trans (effStep.1.trans notStep)).room_after (aroom.mono (by omega))
  have belowAV := ((show Below (freshSetupState h.mkt h.pid 0 0 t) b (AbstractTradeWire3.QuadWall
      (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
      (AccountView.dataPtr h.kp)) from ⟨AbstractTradeWire3.StepOKB.weaken bstep.1, bstep.1.1.2⟩).trans
    (sideEffQty_belowSp (broom.mono (by omega)) effRun)).trans (mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun)
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read v (legPtrAt h.pK j) = Leg.read h.sIn (legPtrAt h.pK j) :=
    foreign_leg qf h.idx hj (op17_wall_of_ctx fT cv)
  have wV := quadL qf h.idx (op17_wall_of_ctx fT cv)
  obtain ⟨u1, u2, u3, u4, nK, nIK, alloc, c1rl, settleK, credit, imRun, hK, hIK, c4, cT, roomU4⟩ :=
    mode1_keeper_takeover_exists qf h.idx h.kidx cv h.kreads roomT vroom nz r0 r1 r2 r3 belowAV
      h.pubkeys h.nonzero h.keyValid h.keyDisj h.magic h.fresh sideNe h.risk h.kfree h.kocc
      h.kmiss h.kother h.kmm h.kim h.kcap h.kcnt h.kfits h.kback h.kcover
  have bm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    rw [eH, eL]
    exact tot_back _ nM (vM ▸ h.fits.2.2.2.2.2.1)
  have bmI : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    rw [eH, eL]
    exact tot_back _ nI (vI ▸ h.fits.2.2.2.2.2.2.1)
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ := debitFreeK_settled_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) (eL ▸ h.activeLeg) (eL ▸ h.noPnl) (by rw [eL])
    (by
      simp only [bumped, UInt64.toNat_add]
      have := h.kcnt
      simp
      omega) (bm ▸ h.mm) (bmI ▸ h.im) capT
  have fLr1 : L1.rawBasis = h.L.rawBasis := by rw [eL]
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId (freshSetupState h.mkt h.pid 0 0 t).stackSp h.i oi v = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun (fLr1 ▸ debitRun)))))))
  obtain ⟨cu1, cu2, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards v (op17_wall_of_ctx fT cv)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid 9 0 1 h.L.side h.L.rawBasis h.slot
      h.M.marketId (freshSetupState h.mkt h.pid 0 0 t).stackSp h.i v = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard (by decide)) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cv.rm) (rest _ (by simpa [hs] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cv.rm) (rest _ (by simpa [hs] using h.liveOi))
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using vM ▸ h.unhealthy)
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true, ↓reduceIte,
      SolanaM.require]
    rfl
  have run : mode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.L.rawBasis nM h.L.side
      h.slot h.M.marketId h.i t = .ok () f := by
    unfold mode1Next
    refine bind_step setup (bind_step fresh ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide)) (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero]
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm)
      (bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_)))))
    rw [h.noFee]
    refine bind_step feeZero ?_
    simp only [TypedLiqPhases.liqFeeThen, ↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    exact tail
  have hdr3 : PortfolioHeader.read f h.pT = { h.H with
      totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
      totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } := by
    rw [hdrF, bm, bmI, eH]
    simp only [h.noCapital]
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr h.dropMm.2
  have geI : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr h.dropIm.2
  refine ⟨f, mode1_wire_prefix h settle ct (by rw [eH]) (by rw [eL]) (by rw [eL]) (eL ▸ h.noPnl) run, dexF, ?_, hdr3,
    ?_, ?_, legF, fun j hj ne => ?_, ⟨nK, nIK, hK, hIK, (foreign_leg qf h.idx h.kidx wallF).trans c4.rl⟩,
    fun j hj ne => ?_, (wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same (quadL qf h.idx wallF)⟩
  · simp only [mktF, bumped, UInt64.add_sub_cancel]
  · rw [hdr3, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le h.dropMm.1 h.dropMm.2) h.dropMm.1
  · rw [hdr3, ite_eq_left geI, UInt64.toNat_sub_of_le _ _ geI]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le h.dropIm.1 h.dropIm.2) h.dropIm.1
  · rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cv]
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4, kleg j hj]
end Percolator.Verify.AbstractLiqMode1ExistsC
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ExistsC."
