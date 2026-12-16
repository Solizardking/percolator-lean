import Percolator.Verify.AbstractLiqMultiFinalH

namespace Percolator.Verify.AbstractLiqMultiCompleteA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness LeanSVM.Input AbstractLiqMultiExistsA AbstractLiqMultiExistsB
  AbstractLiqMultiExistsD AbstractLiqMultiExistsF AbstractLiqMultiExistsH AbstractLiqMultiExistsI
  AbstractLiqMultiCoverA AbstractLiqMultiCoverC AbstractLiqMultiFinalA AbstractLiqMultiFinalB AbstractLiqMultiFinalD
  AbstractLiqMultiFinalE AbstractLiqMultiFinalF

/-- Selection uses portfolio coherence and sync, including portfolios with several deficient legs. -/
theorem select_target {s : SvmState} {p : Ptr} (coherent : PortfolioMarginCoherent s p) (synced : PortfolioSynced s p)
    (breach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat :=
  exists_eligible_leg_of_synced_breach coherent breach synced

/-- Multi-leg Mode 0 liquidation preconditions keyed to positive live settlement shortfall
(`0 < legShortfallNat H L M`) and positive target `cachedMm` under `PortfolioMarginCoherent`,
without requiring stored `equity < cachedMm` or stored `portfolioEquityNat < portfolioMmNat`.
Supports arbitrary active legs (`1 ≤ activeLegCount ≤ 8`), trailing markets (`nAcc ≥ 7`),
pending PnL, capital, locked margin, market buffer, and liquidation fee bps. -/
structure MultiLegMode0Conditions (input : Ptr) (s : SvmState) extends MultiLegMode0Wire input s where
  cachedPositive : 0 < L.cachedMm.toNat
  shortfall : 0 < legShortfallNat H L M

/-- Exact multi-leg Mode 0 outcome, including strict reduction of `rawBasis` and portfolio
`totalMm`, exact DEX/market/header updates, and preservation of all 7 sibling leg slots. -/
def MultiLegMode0Post {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s) (t : SvmState) : Prop :=
  MultiLegMode0WirePost h.toMultiLegMode0Wire t

/-- Constructive multi-leg Mode 0 liquidation (`mode = 0`) with explicit `Op17Wall` frame. -/
theorem multiLeg_mode0_constructive_framed {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) :=
  AbstractLiqMultiExistsI.multiLeg_mode0_core_framed
    { h.toMultiLegMode0Wire with cachedPositive := h.cachedPositive, shortfallPos := Nat.lt_of_sub_pos h.shortfall }

/-- Multi-leg Mode 0 constructive liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode0_constructive {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost :=
  let ⟨t, handler, disp, post, _⟩ := multiLeg_mode0_constructive_framed h
  ⟨t, handler, disp, post⟩

/-- Gain-adjusted eligibility against refreshed maintenance, with no sibling collateral restriction.
Positive cached maintenance is needed only for the final strict portfolio MM decrease. -/
structure TargetBreach (s : SvmState) (p : Ptr) (i : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  coherent : PortfolioMarginCoherent s p
  header : PortfolioHeader.read s p = H
  leg : Leg.read s (legPtrAt p i) = L
  cachedPositive : 0 < L.cachedMm.toNat
  target : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
    newMarginNat L M M.mmBps + legLossNat L M

/-- Settlement accounting transports target eligibility to the refreshed maintenance guard. -/
theorem target_settle_guard {s : SvmState} {p : Ptr} {i : UInt64} {L : Leg} {M : Market}
    {H : PortfolioHeader} (bundle : TargetBreach s p i M H L)
    (freeCap legLock posPnl newMm : UInt64) (fresh : newMarginNat L M M.mmBps = newMm.toNat)
    (accounting : freeCap.toNat + legLock.toNat + posPnl.toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M) (u : SvmState) :
    freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat ∧
      coreIsLiquidatableCheck freeCap legLock posPnl newMm 0 u = .ok () u := by
  have breach : freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat := by
    have target := bundle.target
    omega
  exact ⟨breach, core_isLiquidatable_check_true _ _ _ _ _ u (Nat.lt_trans breach (UInt64.toNat_lt _)) (Or.inr breach)⟩

theorem mode1_mtm_loss_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56) (side : L.side ≠ SIDE_FLAT)
    (risk : 0 < L.rawBasis.toNat) (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat) (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (bundle : TargetBreach s p i M H L) (_fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  obtain ⟨t, D', M', H', L', run, ct, accounting, mm, -, -, -, trace⟩ :=
    settle_solvent_loss_exists_mm pf hi slot c room side risk active losing solvent posLeTot lockLe debitLe
      insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have gainZero : legGainNat L M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt losing))]
    rfl
  have guard := target_settle_guard bundle H'.capital L'.lockedMm L'.posPnl L'.cachedMm mm.symm
    (by rwa [gainZero, Nat.add_zero]) t
  exact ⟨t, D', M', H', L', run, ct, guard.1, guard.2, trace⟩

theorem mode1_mtm_settle_guard {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56) (side : L.side ≠ SIDE_FLAT)
    (risk : 0 < L.rawBasis.toNat) (active : M.status = STATUS_ACTIVE)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat) (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M))
    (totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat)
    (pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat)
    (pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat)
    (capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat +
      (solventH H L M).totalLockedMm.toNat < 2 ^ 64)
    (dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64)
    (syncFits : SyncFits L M H) (totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64)
    (bundle : TargetBreach s p i M H L) (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  by_cases lossLe : legLossNat L M ≤ L.posPnl.toNat
  · obtain ⟨t, nM, nI, run, mm, -, ct, -, locks⟩ := settle_general_exists pf hi slot c room side risk active
      syncFits lossLe posLeTot totWinPool totLossPool pnlWinFit pnlMidRes gainCapFit gainDexCapFit
    have fit := syncFits.2.2.2.2.2.1
    have marginNat : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat = newMarginNat L M M.mmBps := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have check := target_settle_guard bundle (coverH1 H L M).capital (coverL1 H L M slot).lockedMm 0
      (UInt64.ofNat (newMarginNat L M M.mmBps)) marginNat.symm (by
        rw [UInt64.toNat_zero, Nat.add_zero]
        exact coverH1_equity H L M slot nM lossLe pnlWinFit gainCapFit
          (UInt64.toNat_inj.mp (mm.trans marginNat.symm)) locks) t
    exact ⟨t, _, _, _, _, run, ct, check.1, check.2, refresh_mm_exact H L _ (by rwa [← marginNat] at fit)⟩
  · have losing : kSideOf L M < L.entryK := by
      by_cases hk : kSideOf L M < L.entryK
      · exact hk
      · exact False.elim (lossLe ((by rw [legLossNat, ite_eq_right hk] : legLossNat L M = 0) ▸ Nat.zero_le _))
    exact mode1_mtm_loss_settle_guard pf hi slot c room side risk active losing solvent posLeTot lockLe
      debitLe insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit bundle fresh

structure Mode1TakeoverAt {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (u : SvmState) where
  resources : TakeoverResources u
  dex : resources.dex = h.dex
  mkt : resources.mkt = h.mkt
  victim : resources.victim = h.victim
  tokProg : resources.tokProg = h.tokProg
  pid : resources.pid = h.pid
  nAcc : resources.nAcc = h.nAcc
  index : resources.i = h.i
  slot : resources.slot = h.slot
  marketId : resources.M.marketId = h.M.marketId
  side : resources.L.side = h.L.side
  raw : resources.L.rawBasis = h.L.rawBasis
  count : activeLegCount u h.p = activeLegCount h.sIn h.p

/-- Only data-level fee and takeover resources are requested at the computed arithmetic states. -/
structure Mode1PostFreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    (b : SvmState) (ctx : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) where
  notionalFit : coverNotionalNat h.L M < 2 ^ 64
  feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  fee : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → Mode1FeeMathTrace h b M w →
    FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)
  takeover : ∀ w u, MemStackOr b w (fun _ => False) → Mode1FeeMathTrace h b M w →
    TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u →
    Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
      (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) →
    Nonempty {r : Mode1TakeoverAt h u // r.resources.freshCtx = ctx}

/-- The close removes the refreshed target margin, canceling its exact refresh addition. -/
theorem takeover_mm_drop {input : Ptr} {s : SvmState} {h : Mode1MtmWire input s}
    {u t : SvmState} {H : PortfolioHeader} {L : Leg} {fee : UInt64} (tr : Mode1TakeoverAt h u)
    (header : PortfolioHeader.read u h.p = feeHeader H fee) (target : Leg.read u (legPtrAt h.p h.i) = feeLeg H L fee)
    (refresh : H.totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat + L.cachedMm.toNat)
    (positive : 0 < h.L.cachedMm.toNat) (bounded : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat)
    (close : (PortfolioHeader.read t tr.resources.pT).totalMm.toNat =
      tr.resources.H.totalMm.toNat - tr.resources.L.cachedMm.toNat) :
    (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat := by
  have hdr : PortfolioHeader.read u h.p = tr.resources.H := by simpa only [tr.victim] using tr.resources.reads.rh
  have leg : Leg.read u (legPtrAt h.p h.i) = tr.resources.L := by
    simpa only [tr.victim, tr.index] using tr.resources.reads.rl
  simp only [TakeoverResources.pT, tr.victim] at close
  rw [hdr.symm.trans header, leg.symm.trans target] at close
  change (PortfolioHeader.read t h.p).totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat at close
  omega

end Percolator.Verify.AbstractLiqMultiCompleteA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCompleteA."
