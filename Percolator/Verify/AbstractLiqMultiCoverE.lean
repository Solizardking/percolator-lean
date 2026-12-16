import Percolator.Verify.AbstractLiqMultiCoverD
namespace Percolator.Verify.AbstractLiqMultiCoverE
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
  AbstractLiqForwardHelpers AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB TypedChainComposition AbstractLiqMultiExistsA AbstractLiqMultiExistsF
  AbstractLiqMultiExistsG AbstractLiqMultiExistsJ AbstractLiqMultiMode1A AbstractLiqMultiMode1B AbstractLiqMultiMode1C
  LeanSVM.Verify.HandlerAuto AbstractLiqMultiCoverA AbstractLiqMultiCoverC AbstractLiqMultiCoverD
open LeanSVM.Verify.FrameAuto (slotSize)
private theorem back_le {T c n : UInt64} {y : Nat} (hle : c.toNat + y ≤ T.toNat)
    (hfit : (if T ≥ c then T - c else 0).toNat + n.toNat < 2 ^ 64) :
    y ≤ ((if T ≥ c then T - c else 0) + n).toNat := by
  have hg : T ≥ c := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [ite_eq_left hg] at hfit ⊢
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfit, UInt64.toNat_sub_of_le _ _ hg]
  omega
theorem multiLeg_mode1_general_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1GeneralPost h sPost ∧
      MemStackOr h.sIn sPost h.Q := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat :=
    h.reads.rl ▸ h.reads.rh ▸ (coherent_single_le_totals h.coherent h.idx).2.1
  obtain ⟨t, nM, nI, settle, vM, vI, ct, st1, hlf1, hlf2⟩ := settle_general_exists pfT h.idx h.slot
    h.reads (h.room.mono (by omega)) sideNe h.risk h.activeMarket h.fits h.lossLePos h.posLeTot
    h.totWinPool h.totLossPool h.posWinFit h.posMidRes h.capFit h.dCapFit
  obtain rfl : nM = UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat vM)
  obtain rfl : nI = UInt64.ofNat (newMarginNat h.L h.M h.M.imBps) :=
    UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat vI)
  have fM := vM.symm ▸ h.fits.2.2.2.2.2.1
  have fI := vI.symm ▸ h.fits.2.2.2.2.2.2.1
  have hcap1 : (coverH1 h.H h.L h.M).capital.toNat + (coverH1 h.H h.L h.M).totalLockedMm.toNat < 2 ^ 64 := by
    have hf := h.capFit
    change (lockRebal _ _ _ _).2.1.toNat + (lockRebal _ _ _ _).2.2.toNat < 2 ^ 64
    rw [hlf1, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hlockLe1 : (coverL1 h.H h.L h.M h.slot).lockedMm.toNat ≤ (coverH1 h.H h.L h.M).totalLockedMm.toNat := by
    have h1 := h.lockLe
    unfold coverL1 coverH1
    dsimp only
    omega
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t
  have hfitT : SyncFits (coverL1 h.H h.L h.M h.slot) (coverM1 h.M h.L) (coverH1 h.H h.L h.M) :=
    syncFits_after h.fits rfl rfl vM vI rfl rfl rfl rfl hlockLe1 hcap1
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤ (coverH1 h.H h.L h.M).totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤ (coverH1 h.H h.L h.M).totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤ (coverH1 h.H h.L h.M).totalLockedMm.toNat ∧
      (coverH1 h.H h.L h.M).capital.toNat + (coverH1 h.H h.L h.M).totalLockedMm.toNat < 2 ^ 64 := by
    have ⟨h2l, h2m, h2i⟩ := coherent_leg_le_totals h.coherent h.idx hj hne
    rw [h.reads.rl, h.reads.rh] at h2l h2m h2i
    refine ⟨back_le h2m fM, back_le h2i fI, ?_, hcap1⟩
    change h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
      h.H.totalLockedMm.toNat at h2l
    unfold coverH1
    dsimp only
    omega
  obtain ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, effVal',
    notRun, notVal, cb, cv, belowAV, vroom⟩ :=
    multiLeg_mode1_fresh_notional_exists qf h.idx h.reads.rm ct roomT h.nine
      (fun X hX => ⟨(h.guards X hX).1, (h.guards X hX).2.1, (h.guards X hX).2.2.1⟩)
      h.pubkeys h.nonzero h.mktHdr h.mktHdrValid
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, vM⟩
      h.magic h.fresh sideNe h.risk h.fits.1 hfitT h1Bound h.siblings
  have hmaxFit : coverMaxFeeNat h.L h.M < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_div_right
    (Nat.mul_le_mul_left _ h.feeBpsLe)) (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)))) h.fits.1
  obtain ⟨maxFee, w, maxRun, maxVal, -, maxStep, maxMem, -⟩ :=
    mulDiv64_succeeds_full notional h.M.liqFeeBps BPS_DEN v (by decide)
      (by
        rw [notVal, effVal']
        exact hmaxFit)
      (vroom.mono (by omega))
  have maxVal' : maxFee.toNat = coverMaxFeeNat h.L h.M := by
    rw [maxVal, notVal, effVal']
    rfl
  let feeV := minU maxFee ((coverH1 h.H h.L h.M).capital + (coverL1 h.H h.L h.M h.slot).lockedMm)
  have hAvailNatEq : ((coverH1 h.H h.L h.M).capital + (coverL1 h.H h.L h.M h.slot).lockedMm).toNat =
      coverAvailNat h.H h.L h.M := u64_add_toNat_noWrap h.availFit
  have hfeeVal : feeV.toNat = coverFeeNat h.H h.L h.M := by
    rw [minU_toNat, maxVal', hAvailNatEq, coverFeeNat]
  obtain ⟨vf2, feeRun, cf2, spf, feeMem⟩ :=
    h.feeLive w feeV (cv.stackOnly fT (memStackOr_false_of_stack maxMem)) hfeeVal
  have roomVf2 : StackRoom vf2 1000 := (maxStep.room_after (vroom.mono (by omega))).of_sp_eq spf
  have belowAVf2 : Below a vf2 h.Q := (belowAV.trans (Below.weaken (fun _ => False.elim)
    (mulDiv64_belowSp (vroom.mono (by omega)) maxRun))).trans
    (Below.weaken (fun _ => False.elim) ⟨feeMem, Nat.le_of_eq (congrArg UInt64.toNat spf)⟩)
  obtain ⟨u1, u2, u3, u4, nK, nIK, alloc, c1rl, settleK, credit, imRun, hK, hIK, c4, cT, roomU4⟩ :=
    mode1_keeper_takeover_exists qf h.idx h.kidx cf2 h.kreads roomT roomVf2 nz r0 r1 r2 r3
      belowAVf2 h.pubkeys h.nonzero h.keyValid h.keyDisj h.magic h.fresh sideNe h.risk
      h.kfree h.kocc h.kmiss h.kother h.kmm h.kim h.kcap h.kcnt h.kfits h.kback h.kcover
  have bm : (if (coverFeeH h.H h.L h.M feeV).totalMm ≥ (coverFeeL h.H h.L h.M h.slot feeV).cachedMm
      then (coverFeeH h.H h.L h.M feeV).totalMm - (coverFeeL h.H h.L h.M h.slot feeV).cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) :=
    tot_back _ _ fM
  have bmI : (if (coverFeeH h.H h.L h.M feeV).totalIm ≥ (coverFeeL h.H h.L h.M h.slot feeV).cachedIm
      then (coverFeeH h.H h.L h.M feeV).totalIm - (coverFeeL h.H h.L h.M h.slot feeV).cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) :=
    tot_back _ _ fI
  obtain ⟨-, hffLeCap, hfeeLockLe, hfeeLockLeTlm⟩ := fee_split_bounds feeV
    (coverH1 h.H h.L h.M).capital (coverL1 h.H h.L h.M h.slot).lockedMm (coverH1 h.H h.L h.M).totalLockedMm
    (Nat.le_trans (Nat.le_of_eq (minU_toNat _ _)) (Nat.le_trans (Nat.min_le_right _ _)
      (Nat.le_of_eq (u64_add_toNat_noWrap h.availFit)))) hlockLe1
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ :=
    multiLeg_debitFreeK_exists pfT h.idx h.slot cT
      (roomU4.mono (by omega)) h.activeLeg rfl
      (by change ((coverL1 h.H h.L h.M h.slot).lockedMm - _).toNat ≤
            ((coverH1 h.H h.L h.M).totalLockedMm - _).toNat
          rw [UInt64.toNat_sub_of_le _ _ hfeeLockLe, UInt64.toNat_sub_of_le _ _ hfeeLockLeTlm]
          omega)
      (by have h2 := h.kcnt
          show 1 ≤ ((coverM1 h.M h.L).activeLegs + 1).toNat
          unfold coverM1
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
          omega)
      (bm ▸ h.mm) (bmI ▸ h.im)
      (by change ((coverH1 h.H h.L h.M).capital - _).toNat +
            ((coverH1 h.H h.L h.M).totalLockedMm - _).toNat < 2 ^ 64
          rw [UInt64.toNat_sub_of_le _ _ hffLeCap, UInt64.toNat_sub_of_le _ _ hfeeLockLeTlm]
          omega)
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId a.stackSp h.i oi vf2 = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    exact bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun debitRun))))))
  obtain ⟨cu1, cu2, -, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards vf2 (op17_wall_of_ctx fT cf2)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis
      h.slot h.M.marketId a.stackSp h.i vf2 = .ok () f := by
    unfold TypedLiqPhases.liqTail
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cf2.rm) (rest _ (by simpa only [hs, ↓reduceIte, coverM1] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cf2.rm) (rest _ (by simpa only [hs, ↓reduceIte, coverM1] using h.liveOi))
  have hnMu : (coverH1 h.H h.L h.M).capital + (coverL1 h.H h.L h.M h.slot).lockedMm <
      UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps) :=
    UInt64.lt_iff_toNat_lt.mpr (u64_add_toNat_noWrap h.availFit ▸ h.postBreach)
  have run : multiLegMode1GenNext h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis (coverH1 h.H h.L h.M).capital (coverL1 h.H h.L h.M h.slot).lockedMm
      (UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps)) h.L.side h.slot h.M.marketId h.i t = .ok () f := by
    unfold multiLegMode1GenNext
    refine bind_step setup (bind_step freshRun (bind_step (checkedAdd64_succeeds _ _ b h.availFit)
      (bind_step (checkedAdd64_succeeds _ _ b (by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt h.availFit, UInt64.toNat_zero, Nat.add_zero]
        exact h.availFit)) ?_)))
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm)
      (bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step maxRun ?_))))))
    rw [TypedLiqPhases.liqFeeThen_eq]
    exact bind_step feeRun tail
  have wire := multiLeg_mode1_general_wire_prefix h settle ct rfl rfl rfl rfl run
  have disp : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact wire
  have klegF := (foreign_leg qf h.idx h.kidx wallF).trans
    ((foreign_leg qf h.idx h.kidx (op17_wall_of_ctx fT cT)).symm.trans c4.rl)
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr hMmLe
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read h.sIn (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cf2]
  refine ⟨f, wire, disp, ⟨h.multiLeg, activeLegCount_le_8 h.sIn h.pT, activeLegCount_after_zero h.idx
    ((legIsOpen_iff_parts _).mpr (h.reads.rl ▸ ⟨h.activeLeg, sideNe, h.risk⟩)) legF sibs, feeV, hfeeVal, dexF,
    ?_, hdrF, ?_, legF, legF ▸ h.risk, sibs, ⟨nK, nIK, hK, hIK, klegF⟩, fun j hj ne => ?_⟩,
    ((quadL qf h.idx (op17_wall_of_ctx fT cf2)).trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same
      (quadL qf h.idx wallF)⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdrF, bm, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    have hcpos := h.cachedPos
    omega
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4,
      foreign_leg qf h.idx hj (op17_wall_of_ctx fT cf2)]
/-- Constructive generalized multi-leg Mode 1 liquidation (`handleLiquidate` +
`Core.dispatch`), with no simplifying assumptions on the target leg, header, or market fee. -/
theorem multiLeg_mode1_general_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1GeneralPost h sPost := by
  obtain ⟨sPost, hw, hd, hp, -⟩ := multiLeg_mode1_general_constructive_framed h
  exact ⟨sPost, hw, hd, hp⟩
/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Mode 1 Witness (Core `handleLiquidate` + `dispatch`) -/
def mwDexData : ByteArray :=
  witSparseBytes 136 (witU32 Dex.magicOff.toNat MAGIC_DEX ++ witPubkey Dex.quoteMintOff.toNat mwMintKey ++
    witPubkey Dex.vaultPdaOff.toNat mwVaultKey ++ witU64 Dex.vaultBalanceOff.toNat 1120 ++
    witU64 Dex.totalCapitalOff.toNat 100 ++ witU64 Dex.totalResidualOff.toNat 1000 ++
    witU64 Dex.totalBufferOff.toNat 20)
end Percolator.Verify.AbstractLiqMultiCoverE
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverE."
