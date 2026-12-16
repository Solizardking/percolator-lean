import Percolator.Verify.AbstractLiqMultiExistsH

namespace Percolator.Verify.AbstractLiqMultiExistsI
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
  AbstractLiqForwardHelpers AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB
  TypedChainComposition AbstractLiqMultiExistsA
  AbstractLiqMultiExistsB AbstractLiqMultiExistsC AbstractLiqMultiExistsD AbstractLiqMultiExistsE
  AbstractLiqMultiExistsF AbstractLiqMultiExistsG AbstractLiqMultiExistsH
open LeanSVM.Verify.FrameAuto (slotSize)

/-- Shared constructive multi-leg Mode 0 liquidation from `MultiLegMode0Core`. -/
theorem multiLeg_mode0_core_framed {input : Ptr} {s : SvmState} (h : MultiLegMode0Core input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0CorePost h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  let d := AccountView.dataPtr h.dex
  let m := AccountView.dataPtr h.mkt
  let p := AccountView.dataPtr h.victim
  let tc := if h.nAcc > 7 then h.nAcc - 7 else 0
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT :=
    h.openLeg.elim (fun e => by simp [e, SIDE_LONG, SIDE_FLAT]) fun e => by simp [e, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hLockLe : h.L.lockedMm.toNat ≤ h.H.totalLockedMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.1
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hLoss : kSideOf h.L h.M < h.L.entryK := Decidable.byContradiction fun losing => by
    have := h.shortfallPos
    rw [legLossNat, ite_eq_right losing] at this
    omega
  obtain ⟨sf, t, nM, nI, settle, posSf, valSf, ct, stepSettle, valM, valI⟩ :=
    multiLeg_settleAndRefreshLeg_loss_exists h.frame h.idx h.slot h.reads (h.room.mono (by omega)) sideNe h.risk hLoss
      h.activeMarket h.fits h.shortfallPos h.totPnl hLockLe h.capDex h.bufDex h.insMktFit h.insDexFit h.realMktFit
      h.resDexFit
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let D1 := lossDex h.D h.M chg capDeb
  let M1 := lossMkt h.M h.L.posPnl chg capDeb toWd
  let H1 : PortfolioHeader :=
    { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
               totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
               capital := 0, totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
  let L1 : Leg :=
    { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
               lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
               postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 }
  have roomT : StackRoom t 456 := stepSettle.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  obtain ⟨-, -, stepA, memA⟩ := freshSetup_exists h.mkt h.pid h.trailStart tc t (roomT.mono (by omega))
  have wT : MemStackOr h.sIn t (Op17Wall d m p (legPtrAt p h.i)) := op17_wall_of_ctx f ct
  have setupM : multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc t = .ok a.stackSp a := multiLeg_mode0_setup
    (roomT.mono (by omega)) fun X hX => h.trailRun X (wT.trans_same (hX.weaken fun _ => False.elim))
  have ca := ct.stackOnly f (memA.weaken fun _ => False.elim)
  obtain ⟨hMagic, -, -, hMark, hSlot, hStale, hImBps, hMmBps, hFeeBps, hMinMm, hOiL, hOiS, hRawL, hRawS, hKL, hKS,
      hLegs, hSt⟩ :
      M1.magic = h.M.magic ∧ M1.marketId = h.M.marketId ∧ M1.dex = h.M.dex ∧ M1.markPrice = h.M.markPrice ∧
      M1.lastOracleSlot = h.M.lastOracleSlot ∧ M1.maxStaleness = h.M.maxStaleness ∧ M1.imBps = h.M.imBps ∧
      M1.mmBps = h.M.mmBps ∧ M1.liqFeeBps = h.M.liqFeeBps ∧ M1.minMm = h.M.minMm ∧ M1.oiLong = h.M.oiLong ∧
      M1.oiShort = h.M.oiShort ∧ M1.rawBasisLong = h.M.rawBasisLong ∧ M1.rawBasisShort = h.M.rawBasisShort ∧
      M1.kLong = h.M.kLong ∧ M1.kShort = h.M.kShort ∧ M1.activeLegs = h.M.activeLegs ∧
      M1.status = (if toWd then STATUS_WINDDOWN else h.M.status) := lossMkt_margin_fields h.M h.L.posPnl chg capDeb toWd
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64 :=
    valM.symm ▸ h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64 :=
    valI.symm ▸ h.fits.2.2.2.2.2.2.1
  have hBackMm := tot_back (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) nM hfmFit
  have hBackIm := tot_back (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) nI hfiFit
  have ⟨hEffL1, hNewL1, hfitT⟩ := syncFits_transfer (L' := L1) (M' := M1) (H' := H1) h.fits rfl rfl
    hMark hMinMm hMmBps hImBps hOiL hOiS hRawL hRawS (hBackMm ▸ h.fits.2.2.2.2.2.1) (hBackIm ▸ h.fits.2.2.2.2.2.2.1)
    (Nat.zero_le _) (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    rw [h.reads.rl, h.reads.rh] at h2
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    dsimp only [H1, p]
    refine ⟨?_, ?_, ?_, by
      simpa only [UInt64.toNat_zero, Nat.zero_add] using (h.H.totalLockedMm - h.L.lockedMm).toNat_lt⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]
      omega
  have wUof {u} (wAu : MemStackOr a u fun _ => False) :=
    (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p h.i) a.stackSp h.slot u) := fun u hb => by
    obtain ⟨u0, u8, u16, -, -, uhead, wAu⟩ := freshSetup_below_reads (roomT.mono (by omega)) hb
    have cu : Ctx h.sIn u d m p (legPtrAt p h.i) D1 M1 H1 L1 := ca.stackOnly f wAu
    obtain ⟨own, sz, mkey⟩ := h.pubkeys u (wUof wAu)
    exact ⟨suppliedOf h.mkt h.nonzero (liveFacts cu f.vl (pid := u.readU64 a.stackSp) (slot := h.slot)
      (u0.symm ▸ own) sz (hMagic ▸ h.magic) sideNe h.risk rfl
      (by simp only [L1, TypedGeneralLiveness.kSideOf, hKL, hKS]) (hSlot.symm ▸ rfl)
      (hSlot.symm ▸ hStale.symm ▸ h.fresh) (by simp only [L1, hNewL1, hMmBps, valM]) hfitT)
      u16 u8 uhead (mkey.trans (congrArg Leg.market cu.rl.symm))⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists h.frame h.idx ct
    wT (roomT := roomT.mono (by omega)) (rem := 152) rfl hTargetSup h.siblings
    (fun j hj hne hsib hmEq u hbu =>
      have ⟨_, _, _, _, _, _, wAu⟩ := freshSetup_below_reads (roomT.mono (by omega)) hbu
      have ⟨b1, b2, b3, b4⟩ := h1Bound j hj hne
      multiLeg_sibFacts_of_settled h.frame h.idx hj hne (ca.stackOnly f wAu) (wUof wAu) hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        h.reads.rm h.mktHdr h.mktHdrValid b1 b2 b3 b4)
    (fun j hj hne hsib _ =>
      have ⟨b1, b2, b3, b4⟩ := h1Bound j hj hne
      multiLeg_sibTrailFit_of_settled hsib b1 b2 b3 b4) h.mktHdr h.mktHdrValid
  obtain ⟨effFee, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L1 sideNe h.risk (roomB.mono (by omega))
  have roomE : StackRoom e 144 := effStep.1.room_after (roomB.mono (by omega))
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ := mulDiv64Ceil_succeeds_full effFee M1.markPrice POS_SCALE e
    (by decide) ((hEffL1 ▸ effVal).symm ▸ hMark.symm ▸ h.fits.1) (roomE.mono (by omega))
  have cv := (cb.stackOnly f effStep.2.1).stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 136 := notStep.room_after (roomE.mono (by omega))
  have hFeeProd : notional.toNat * M1.liqFeeBps.toNat / BPS_DEN.toNat < 2 ^ 64 := by
    rw [hFeeBps]
    have := Nat.mul_le_mul_left notional.toNat h.feeLe
    rw [Nat.mul_comm notional.toNat BPS_DEN.toNat] at this
    exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul this) notional.toNat_lt
  obtain ⟨maxFee, vf, feeRun, -, -, feeStep, feeMem, -⟩ :=
    mulDiv64_succeeds_full notional M1.liqFeeBps BPS_DEN v (by decide) hFeeProd (roomV.mono (by omega))
  have cvf := cv.stackOnly f (memStackOr_false_of_stack feeMem)
  have roomVf : StackRoom vf 128 := feeStep.room_after (roomV.mono (by omega))
  have hM1Raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat := by
    simpa only [L1, hRawL, hRawS] using h.rawFits
  obtain ⟨effAdl, mClosed, sMid, phaseRun, cMid, hClosedEq, stepMid⟩ : ∃ effAdl mClosed sMid,
      (if M1.status == STATUS_WINDDOWN then
         if h.L.side == SIDE_LONG then
           closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff h.L.rawBasis true
         else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff h.L.rawBasis true
       else TypedLiqPhases.adlActive m h.L.side h.L.rawBasis) vf = .ok () sMid ∧
      Ctx h.sIn sMid d m p (legPtrAt p h.i) D1 mClosed H1 L1 ∧
      mClosed = (if toWd then closeWdM M1 h.L.side h.L.rawBasis else adlActiveM M1 h.L.side h.L.rawBasis effAdl) ∧
      StackStep vf sMid 48 := by
    by_cases hwd : toWd = true
    · obtain ⟨sMid, hClose, hStepC, cMid⟩ :=
        close_wd_run_pub f cvf h.L.side h.L.rawBasis (roomVf.mono (by omega)) hM1Raw
      refine ⟨0, closeWdM M1 h.L.side h.L.rawBasis, sMid, ?_, cMid, by simp [hwd], hStepC.mono (by omega)⟩
      rwa [show M1.status = STATUS_WINDDOWN by simp [hSt, hwd], ite_eq_left (by decide)]
    · have hwdF := Bool.eq_false_iff.mpr hwd
      obtain ⟨effAdl, sMid, hAdl, cMid, hStepA⟩ := multiLeg_adlActive_exists h.frame h.idx cvf
        (roomVf.mono (by omega)) h.L.side h.openLeg h.L.rawBasis hM1Raw (hOiL.trans (h.balOi.trans hOiS.symm))
        (hOiL.symm ▸ hRawL.symm ▸ h.oiLongLe) (hOiS.symm ▸ hRawS.symm ▸ h.oiShortLe)
      refine ⟨effAdl, adlActiveM M1 h.L.side h.L.rawBasis effAdl, sMid, ?_, cMid, by simp [hwdF], hStepA⟩
      rwa [ite_eq_right ((show M1.status = STATUS_ACTIVE by simp [hSt, hwdF, h.activeMarket]).symm ▸ by decide)]
  have roomMid : StackRoom sMid 80 := stepMid.room_after (roomVf.mono (by omega))
  have hmClosedFields : mClosed.activeLegs = M1.activeLegs ∧ mClosed.minMm = M1.minMm := by
    rw [hClosedEq]
    split
    · unfold closeWdM
      split
      all_goals exact ⟨rfl, rfl⟩
    · exact (adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).elim fun a r => ⟨a, r.1⟩
  obtain ⟨sPost, debRun, dexPost, mktPost, hdrPost, legPost, othPost, wallPost⟩ :=
    multiLeg_debitFreeK_exists h.frame h.idx h.slot cMid (roomMid.mono (by omega)) h.activeLeg rfl (Nat.zero_le _)
      (hmClosedFields.1.symm ▸ hLegs.symm ▸ h.count) (hmClosedFields.2.symm ▸ hMinMm.symm ▸ hBackMm.symm ▸ h.mm)
      (hmClosedFields.2.symm ▸ hMinMm.symm ▸ hBackIm.symm ▸ h.im)
      (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have sfPos : sf > 0 := UInt64.lt_iff_toNat_lt.mpr posSf
  have after : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop p ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt p h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot)) t = .ok () sPost := by
    refine bind_step setupM (bind_step freshRun (bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)))
    simp only [UInt64.add_zero, decide_eq_true sfPos, Bool.true_or]
    refine bind_step (guard rfl) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm)
      (bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step feeRun
        (bind_step (fieldRun Market.status cvf.rm) ?_)))))))
    rw [← TypedLiqPhases.ite_bind_solana, ← TypedLiqPhases.ite_bind_solana]
    exact bind_step phaseRun debRun
  have run := multiLeg_mode0_core_wire_prefix h sfPos settle ct after
  have hHdrEq : PortfolioHeader.read sPost p =
      { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
                 totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
                 capital := 0, totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } := by
    rw [hdrPost, hBackMm, hBackIm]
    simp only [H1, L1, UInt64.zero_add, UInt64.sub_zero]
  have hMmDropStrict : (PortfolioHeader.read sPost p).totalMm.toNat < h.H.totalMm.toNat := by
    have hge := UInt64.le_iff_toNat_le.mpr hMmLe
    rw [hHdrEq, ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
    have := h.cachedPositive
    omega
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt p h.i)) = true :=
    (legIsOpen_iff_parts _).mpr (h.reads.rl ▸ ⟨h.activeLeg, sideNe, h.risk⟩)
  have hSfEq : sf = UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat)) :=
    UInt64.toNat_inj.mp (valSf.trans (Nat.mod_eq_of_lt (valSf ▸ sf.toNat_lt)).symm)
  exact ⟨sPost, run, by rwa [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode],
    ⟨activeLegCount_pos_of_open h.idx hOpenIn, activeLegCount_le_8 h.sIn p,
     activeLegCount_after_zero h.idx hOpenIn legPost othPost, by rw [dexPost, ← hSfEq],
     ⟨effAdl, by rw [mktPost, hmClosedFields.1, hLegs, hClosedEq, ← hSfEq]⟩, hHdrEq, hMmDropStrict,
     legPost, legPost.symm ▸ h.risk, othPost⟩, wallPost⟩
/-- Constructive multi-leg Mode 0 liquidation (`mode = 0`) with explicit `Op17Wall` frame. -/
theorem multiLeg_mode0_constructive_framed {input : Ptr} {s : SvmState}
    (h : AbstractLiqMultiExistsH.MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ AbstractLiqMultiExistsH.MultiLegMode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  have hTB := target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach
  have hUnderMm : h.H.capital.toNat + h.L.lockedMm.toNat + h.L.posPnl.toNat < h.L.cachedMm.toNat :=
    h.reads.rh ▸ h.reads.rl ▸ hTB.2.2
  have := h.lossCoversMm
  exact multiLeg_mode0_core_framed
    { h.toMultiLegMode0Wire with cachedPositive := h.reads.rl ▸ hTB.2.1, shortfallPos := by omega }
/-- Multi-leg Mode 0 constructive liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode0_constructive {input : Ptr} {s : SvmState}
    (h : AbstractLiqMultiExistsH.MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ AbstractLiqMultiExistsH.MultiLegMode0Post h sPost :=
  have ⟨t, handler, disp, post, _⟩ := multiLeg_mode0_constructive_framed h
  ⟨t, handler, disp, post⟩
theorem u64_cases8 {j : UInt64} (hj : j.toNat < 8) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  simp only [← UInt64.toNat_inj]
  change j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7
  omega
/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Underwater Mode 0 Chain Witness -/
def witSlot : UInt64 := 100
def witPid : Pubkey := ⟨10, 0, 0, 0⟩
def witDexKey : Pubkey := ⟨1, 0, 0, 0⟩
def witM0Key : Pubkey := ⟨2, 0, 0, 0⟩
def witPflKey : Pubkey := ⟨3, 0, 0, 0⟩
def witLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
def witMintKey : Pubkey := ⟨5, 0, 0, 0⟩
def witVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
def witM1Key : Pubkey := ⟨8, 0, 0, 0⟩
def witOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩

end Percolator.Verify.AbstractLiqMultiExistsI

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsI."
