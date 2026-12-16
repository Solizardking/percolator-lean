import Percolator.Verify.AbstractLiqMultiFinalA
namespace Percolator.Verify.AbstractLiqMultiFinalB
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiCoverA
  AbstractLiqMultiCoverB AbstractLiqMultiCoverC AbstractLiqForwardHelpers AbstractWindDownAndLiveness
  AbstractLiqMultiFinalA
/-- Pending-PnL-only settlement conserves target equity including the credited gain. -/
theorem coverPosMid_accounting (L : Leg) (M : Market) (lossLe : legLossNat L M ≤ L.posPnl.toNat)
    (fit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64) :
    (coverPosMid L M).toNat + legLossNat L M = L.posPnl.toNat + legGainNat L M := by
  have pb : (minU (coverLossU L M) L.posPnl).toNat = legLossNat L M := by
    rw [minU_toNat, coverLossU_toNat, Nat.min_eq_left lossLe]
  have sumNat := toNat_add_eq fit
  unfold coverPosMid legGainNat
  rw [toNat_sub_eq (by omega), sumNat, pb]
  omega
/-- Exact equity identity for the original pending-PnL-only settle, with no post-breach premise. -/
theorem coverH1_equity (H : PortfolioHeader) (L : Leg) (M : Market) (slot nM : UInt64)
    (lossLe : legLossNat L M ≤ L.posPnl.toNat) (pnlFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (capFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (margin : nM = UInt64.ofNat (newMarginNat L M M.mmBps))
    (locks : LockFacts L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm) :
    (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M := by
  have target := margin ▸ lockFacts_target_equity locks
  have pnl := coverPosMid_accounting L M lossLe pnlFit
  change (lockRebal _ _ _ _).2.1.toNat + (lockRebal _ _ _ _).1.toNat + legLossNat L M = _
  rw [target, toNat_add_eq (a := H.capital) (b := coverPosMid L M) (by omega)]
  omega
section
/- Shared resources of the compiled solvent settle. `losing` is omitted from the final all-tier theorem. -/
variable {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (slot : UInt64) {s0 s : SvmState}
  {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
  (room : StackRoom s 56) (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
  (active : M.status = STATUS_ACTIVE) (losing : kSideOf L M < L.entryK)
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
include pf hi c room side risk active losing solvent posLeTot lockLe debitLe insFit totalInsFit poolFit resFit fits
  totPool pnlTot pnlPool pnlRes capFit dexCapFit
/-- Full compiled losing-leg settle with exact post-refresh `totalMm`. -/
theorem settle_solvent_loss_exists_mm :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat + legLossNat L M =
        H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
      L'.cachedMm.toNat = newMarginNat L M M.mmBps ∧ L'.posPnl = 0 ∧
      L'.rawBasis = L.rawBasis ∧ L'.entryK = kSideOf L M ∧
      H'.totalMm.toNat = H.totalMm.toNat - L.cachedMm.toNat + L'.cachedMm.toNat := by
  have f := pf.leg hi
  obtain ⟨loss, a, lossRun, lossVal, lossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  obtain rfl : loss = coverLossU L M := UInt64.toNat_inj.mp (by
    rw [coverLossU_toNat, legLossNat, ite_eq_left losing]
    exact lossVal)
  obtain ⟨b, firewall, sameSp, cb⟩ := solvent_firewall_exists f (c.stackOnly f lossStep.2.1) solvent posLeTot lockLe
    debitLe insFit totalInsFit poolFit resFit
  obtain ⟨t, nM, nI, tail, mm, im, ct, step, locks⟩ := coverFinK_exists pf hi slot (kSideOf L M)
    (L.posPnl - solventBurn L M) cb ((lossStep.1.room_after (room.mono (by omega))).of_sp_eq sameSp) active side
    risk fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have run : settleAndRefreshLeg d m p i slot false s = .ok 0 t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro side risk)]
    refine bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong
      M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl,
      ite_eq_right (by simpa using UInt64.not_lt.mpr (UInt64.le_of_lt losing)), ite_eq_left (by simpa using losing)]
    exact bind_step lossRun (bind_step firewall tail)
  have equity := solvent_firewall_equity H L M solvent
  have capNat := toNat_add_eq (a := H.capital - solventFree H L M) (b := L.posPnl - solventBurn L M)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) capFit)
  refine ⟨t, _, _, _, _, run, ct, ?_, mm, rfl, rfl, rfl, refresh_mm_exact H L nM (mm ▸ fits.2.2.2.2.2.1)⟩
  rw [UInt64.toNat_zero, Nat.add_zero, lockFacts_target_equity locks]
  change ((H.capital - solventFree H L M) + (L.posPnl - solventBurn L M)).toNat +
    (L.lockedMm - solventLock H L M).toNat + legLossNat L M = _
  rw [capNat]
  omega
/-- Full compiled losing-leg settle, including capital and locked-margin losses, realized PnL,
and the margin rebalance. The returned accounting identity derives the later eligibility guard. -/
theorem settle_solvent_loss_exists :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat + legLossNat L M =
        H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
      L'.cachedMm.toNat = newMarginNat L M M.mmBps ∧ L'.posPnl = 0 ∧
      L'.rawBasis = L.rawBasis ∧ L'.entryK = kSideOf L M := by
  obtain ⟨t, D', M', H', L', run, ct, acc, mm, pnl, raw, entry, -⟩ :=
    settle_solvent_loss_exists_mm pf hi slot c room side risk active losing solvent posLeTot lockLe
      debitLe insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  exact ⟨t, D', M', H', L', run, ct, acc, mm, pnl, raw, entry⟩
/-- The maintenance guard after a complete compiled solvent losing-leg settle. -/
theorem mode1_mtm_loss_settle_guard (bundle : MultiLegBreachLiqBundle s p i M H L)
    (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t := by
  obtain ⟨t, D', M', H', L', run, ct, accounting, mm, -⟩ :=
    settle_solvent_loss_exists pf hi slot c room side risk active losing solvent posLeTot lockLe debitLe
      insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit
  have gainZero : legGainNat L M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt losing))]
    rfl
  exact ⟨t, D', M', H', L', run, ct, mode1_mtm_guard bundle.coherent hi bundle.leg bundle.sibCovered
    bundle.mtmBreach H'.capital L'.lockedMm L'.posPnl L'.cachedMm (mm ▸ fresh)
    (by rwa [bundle.header, gainZero, Nat.add_zero]) t⟩
omit losing in
/-- Every solvent tier, including gains and small losses, reaches a successful compiled settle
and passes the handler's maintenance guard without a post-settle breach assumption. -/
theorem mode1_mtm_settle_guard (syncFits : SyncFits L M H)
    (totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64)
    (bundle : MultiLegBreachLiqBundle s p i M H L) (fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i slot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat < L'.cachedMm.toNat ∧
      coreIsLiquidatableCheck H'.capital L'.lockedMm L'.posPnl L'.cachedMm 0 t = .ok () t := by
  by_cases lossLe : legLossNat L M ≤ L.posPnl.toNat
  · obtain ⟨t, nM, nI, run, mm, -, ct, -, locks⟩ := settle_general_exists pf hi slot c room side risk active
      syncFits lossLe posLeTot totWinPool totLossPool pnlWinFit pnlMidRes gainCapFit gainDexCapFit
    have marginNat : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat = newMarginNat L M M.mmBps := by
      have := syncFits.2.2.2.2.2.1
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨t, _, _, _, _, run, ct, mode1_mtm_guard bundle.coherent hi bundle.leg bundle.sibCovered
      bundle.mtmBreach (coverH1 H L M).capital (coverL1 H L M slot).lockedMm 0
      (UInt64.ofNat (newMarginNat L M M.mmBps)) (by rwa [marginNat])
      (by
        rw [bundle.header, UInt64.toNat_zero, Nat.add_zero]
        exact coverH1_equity H L M slot nM lossLe pnlWinFit gainCapFit
          (UInt64.toNat_inj.mp (mm.trans marginNat.symm)) locks) t⟩
  · exact mode1_mtm_loss_settle_guard pf hi slot c room side risk active (Decidable.by_contra fun hk => lossLe
      ((by rw [legLossNat, ite_eq_right hk] : legLossNat L M = 0) ▸ Nat.zero_le _)) solvent posLeTot lockLe
      debitLe insFit totalInsFit poolFit resFit fits totPool pnlTot pnlPool pnlRes capFit dexCapFit bundle fresh
end
/-- The fee block's account writes, including the two SPL token amount fields.
This describes a non-native, undelegated SPL transfer. -/
def LiquidationFeeFootprint (d p lp vaultTok liqTok : Ptr) (x : Ptr) : Prop :=
  inSpan (p + PflOff.capital) 8 x ∨
  inSpan (lp + LegOff.lockedMm) 8 x ∨
  inSpan (p + PflOff.totalLockedMm) 8 x ∨
  inSpan (d + DexOff.totalCapital) 8 x ∨
  inSpan (d + DexOff.vaultBalance) 8 x ∨
  LeanSVM.Verify.SplTokenSpecs.SplTransferFootprint vaultTok liqTok x
/-- The accounting prefix of the actual positive-fee branch. -/
def feeAccounting (d p lp : Ptr) (cap lock fee : UInt64) : SolanaM Unit :=
  let ff := TypedLiqPhases.feeFreeOf fee cap
  let fl := fee - ff
  (if ff > 0 then PortfolioHeader.set_capital p (cap - ff) else pure ()) >>= fun _ =>
  (if fl > 0 then do
    Leg.set_lockedMm lp (lock - fl)
    let _ ← PortfolioHeader.sub_totalLockedMm p fl
    pure ()
  else pure ()) >>= fun _ => do
    let _ ← Dex.sub_totalCapital d fee
    let _ ← Dex.sub_vaultBalance d fee
    pure ()
def feeHeader (H : PortfolioHeader) (fee : UInt64) : PortfolioHeader :=
  { H with capital := H.capital - TypedLiqPhases.feeFreeOf fee H.capital
           totalLockedMm := H.totalLockedMm - (fee - TypedLiqPhases.feeFreeOf fee H.capital) }
def feeLeg (H : PortfolioHeader) (L : Leg) (fee : UInt64) : Leg :=
  { L with lockedMm := L.lockedMm - (fee - TypedLiqPhases.feeFreeOf fee H.capital) }
/-- Accounting writes are confined to exactly five eight-byte fields. -/
def FeeAccountingFootprint (d p lp : Ptr) (x : Ptr) : Prop :=
  inSpan (p + PflOff.capital) 8 x ∨
  inSpan (lp + LegOff.lockedMm) 8 x ∨
  inSpan (p + PflOff.totalLockedMm) 8 x ∨
  inSpan (d + DexOff.totalCapital) 8 x ∨
  inSpan (d + DexOff.vaultBalance) 8 x
end Percolator.Verify.AbstractLiqMultiFinalB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalB."
