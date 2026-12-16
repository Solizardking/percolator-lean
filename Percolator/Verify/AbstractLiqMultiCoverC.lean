import Percolator.Verify.AbstractLiqMultiCoverB
namespace Percolator.Verify.AbstractLiqMultiCoverC
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1HelpersA
  AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiExistsA
  AbstractLiqMultiExistsB AbstractLiqMultiMode1A LeanSVM.Input LeanSVM.Verify.HandlerAuto AbstractLiqMultiCoverA
  AbstractLiqMultiCoverB
/-- Generalized `settleAndRefreshLeg` existence for Mode 1 (`allowBankrupt = false`) with arbitrary
capital, locked margin, pending PnL, and entry K. The mark loss is absorbed by pending PnL alone
(`legLossNat ≤ posPnl`, so the shortfall is `0`), a winning leg is credited its saturating gain, and
all cases share the exact realized-pool tail. The post-settle records are `coverD1/L/M/H`. -/
theorem settle_general_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSt : M.status = STATUS_ACTIVE) (hF : SyncFits L M H) (hLossLePos : legLossNat L M ≤ L.posPnl.toNat)
    (hPosLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hTotWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (hTotLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (hPosWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (hRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64) :
    ∃ (t : SvmState) (nM nI : UInt64), settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) (coverD1 D L M) (coverM1 M L) (coverH1 H L M) (coverL1 H L M curSlot) ∧
      StackStep s t 56 ∧ LockFacts L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm := by
  have f := pf.leg hi
  have hbPool : M.realizedPool.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hwin0 (hg : ¬L.entryK < kSideOf L M) : winGain L M = 0 := by rw [winGain, ite_eq_right (by simpa using hg)]
  have hlossN (hl : ¬kSideOf L M < L.entryK) : legLossNat L M = 0 := by rw [legLossNat, ite_eq_right hl]
  have hloss0 (hl : ¬kSideOf L M < L.entryK) : coverLossU L M = 0 := congrArg UInt64.ofNat (hlossN hl)
  by_cases hg : L.entryK < kSideOf L M
  · obtain ⟨rg, sA, hrg, stA, memA⟩ := coverMulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    obtain ⟨hrgv, -⟩ := mulDiv64Sat_spec (by decide) (room.mono (by omega)) hrg
    have cA := c.stackOnly f memA
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, Core.Kernels.creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    have hpp : L.posPnl + winGain L M = coverPosMid L M := by
      simp only [coverPosMid, hloss0 (UInt64.not_lt.mpr (UInt64.le_of_lt hg)),
        AbstractLiqMultiCoverA.minU_zero_left, UInt64.sub_zero]
    have ht1 : (M.totalPosPnl + winGain L M).toNat = M.totalPosPnl.toNat + (winGain L M).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (L.posPnl + winGain L M).toNat = L.posPnl.toNat + (winGain L M).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hPosWinFit]
    have hle : (L.posPnl + winGain L M).toNat ≤ (M.totalPosPnl + winGain L M).toNat := by omega
    have hsub : (M.totalPosPnl + winGain L M) - coverPosMid L M = M.totalPosPnl - L.posPnl := by
      apply UInt64.toNat_inj.mp
      rw [← hpp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPosLeTot), ht1, ht2]
      omega
    obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      coverSettleTail pf hi curSlot (M.totalPosPnl + winGain L M) (L.posPnl + winGain L M)
        ((cA.trans cB).cc rfl (by rw [← hwin]) rfl rfl)
        ((StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) stA).of_sp_eq spB) hs hr hSt hF hpp
        (by omega) (hpp ▸ hle) (hpp ▸ Nat.le_trans hle (by omega)) hsub hRes hCapFit hDCapFit
    refine ⟨t, nM, nI, settle_open_head c hs hr ?_, hnM, hnI, cFin,
      (stA.trans (coverStep_of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
    rw [ite_eq_left hg]
    exact bind_step hrg (bind_step (hwin ▸ hcs) hTail)
  · by_cases hl : kSideOf L M < L.entryK
    · obtain ⟨lossV, sA, hCeil, hLossVal, hLossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
        (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
      have hLossNat : lossV.toNat = legLossNat L M := by rw [hLossVal, legLossNat, ite_eq_left hl]
      have hLossLe : lossV.toNat ≤ L.posPnl.toNat := hLossNat ▸ hLossLePos
      have hLossTot : lossV.toNat ≤ M.totalPosPnl.toNat := Nat.le_trans hLossLe hPosLeTot
      obtain ⟨sB, hSfl, spB, cB⟩ :=
        settleFirewallLoss_absorbed f (c.stackOnly f hLossStep.2.1) lossV hLossLe hLossTot
      have hpb : minU (coverLossU L M) L.posPnl = lossV := UInt64.toNat_inj.mp (by
        rw [minU_toNat, coverLossU_toNat, ← hLossNat, Nat.min_eq_left hLossLe])
      have hpp : L.posPnl - lossV = coverPosMid L M := by
        simp only [coverPosMid, hwin0 hg, UInt64.add_zero, hpb]
      have ht1 : (M.totalPosPnl - lossV).toNat = M.totalPosPnl.toNat - lossV.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLossTot)
      have ht2 : (L.posPnl - lossV).toNat = L.posPnl.toNat - lossV.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLossLe)
      have hle : (L.posPnl - lossV).toNat ≤ (M.totalPosPnl - lossV).toNat :=
        ht1 ▸ ht2 ▸ Nat.sub_le_sub_right hPosLeTot lossV.toNat
      have hsub : (M.totalPosPnl - lossV) - coverPosMid L M = M.totalPosPnl - L.posPnl := by
        apply UInt64.toNat_inj.mp
        rw [← hpp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPosLeTot), ht1, ht2]
        exact sub_sub_sub_cancel _ _ _ hLossLe hPosLeTot
      have htpPool : (M.totalPosPnl - lossV).toNat ≤ M.realizedPool.toNat :=
        ht1 ▸ Nat.sub_le_of_le_add (hLossNat ▸ hTotLossPool)
      obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
        coverSettleTail pf hi curSlot (M.totalPosPnl - lossV) (L.posPnl - lossV) cB
          ((StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) hLossStep.1).of_sp_eq spB)
          hs hr hSt hF hpp htpPool (hpp ▸ hle) (hpp ▸ Nat.le_trans hle htpPool) hsub hRes hCapFit hDCapFit
      refine ⟨t, nM, nI, settle_open_head c hs hr ?_, hnM, hnI, cFin,
        (hLossStep.1.trans (coverStep_of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
      rw [ite_eq_right hg, ite_eq_left hl]
      refine bind_step hCeil (bind_step hSfl ?_)
      dsimp only
      exact bind_step hTail rfl
    · have hpp : L.posPnl = coverPosMid L M := by
        simp only [coverPosMid, hwin0 hg, hloss0 hl, AbstractLiqMultiCoverA.minU_zero_left, UInt64.add_zero,
          UInt64.sub_zero]
      have htpPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat := (hlossN hl ▸ hTotLossPool : _ ≤ _ + 0)
      obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
        coverSettleTail pf hi curSlot M.totalPosPnl L.posPnl c (room.mono (by omega)) hs hr hSt hF hpp htpPool
          (hpp ▸ hPosLeTot) (hpp ▸ Nat.le_trans hPosLeTot htpPool) (congrArg (M.totalPosPnl - ·) hpp.symm)
          hRes hCapFit hDCapFit
      refine ⟨t, nM, nI, settle_open_head c hs hr ?_, hnM, hnI, cFin, stTail.mono (by omega), hLF⟩
      rw [ite_eq_right hg, ite_eq_right hl]
      exact hTail
/-! ### 3. Fee Arithmetic For The Generalized Mode 1 -/
/-- Ceiling notional of the target leg at the mark price, as a natural number. -/
def coverNotionalNat (L : Leg) (M : Market) : Nat :=
  ceilMulDiv (effNat L M) M.markPrice.toNat POS_SCALE.toNat
/-- Maximum liquidation fee (notional times fee bps over the bps denominator), as a natural. -/
def coverMaxFeeNat (L : Leg) (M : Market) : Nat :=
  floorMulDiv (coverNotionalNat L M) M.liqFeeBps.toNat BPS_DEN.toNat
/-- Free capital plus locked margin of the target portfolio after the generalized settle. -/
def coverAvailNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  (coverH1 H L M).capital.toNat +
    (lockRebal L.lockedMm (UInt64.ofNat (newMarginNat L M M.mmBps))
      (H.capital + coverPosMid L M) H.totalLockedMm).1.toNat
/-- The liquidation fee actually charged: the maximum fee capped at the available funds. -/
def coverFeeNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  min (coverMaxFeeNat L M) (coverAvailNat H L M)
/-- Portfolio header after the generalized settle and the liquidation fee debit: the fee is taken
first from free capital, then from locked margin. -/
def coverFeeH (H : PortfolioHeader) (L : Leg) (M : Market) (fee : UInt64) : PortfolioHeader :=
  { coverH1 H L M with
    capital := (coverH1 H L M).capital - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital,
    totalLockedMm := (coverH1 H L M).totalLockedMm -
      (fee - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital) }
/-- Target leg after the generalized settle and the liquidation fee debit. -/
def coverFeeL (H : PortfolioHeader) (L : Leg) (M : Market) (slot fee : UInt64) : Leg :=
  { coverL1 H L M slot with
    lockedMm := (coverL1 H L M slot).lockedMm -
      (fee - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital) }
/-- The settled leg's locked margin is the `lockRebal` first component, independent of the slot. -/
theorem coverL1_lockedMm (H : PortfolioHeader) (L : Leg) (M : Market) (slot : UInt64) :
    (coverL1 H L M slot).lockedMm = (lockRebal L.lockedMm (UInt64.ofNat (newMarginNat L M M.mmBps))
      (H.capital + coverPosMid L M) H.totalLockedMm).1 := rfl
/-- `(lockRebal a 0 c t)` frees the whole old lock into capital and drops the total lock by `a`. -/
theorem lockRebal_zeroMm (a c t : UInt64) : lockRebal a 0 c t = (0, c + a, t - a) := by
  unfold lockRebal
  by_cases h1 : a > 0
  · simp [h1]
  · simp [u64_eq_zero_of_not_pos h1]
/-! ### 4. Generalized Multi-Leg Mode 1 Conditions And Postcondition -/
/-- Generalized multi-leg Mode 1 (keeper takeover) preconditions: Part 2's conditions with every
simplifying assumption dropped. The target leg may carry arbitrary pending PnL (only bounded by
the mark loss, the pool, and the realized payout fits), arbitrary free capital and locked margin,
arbitrary entry K, and the market may charge a general liquidation fee. The only under-maintenance
requirement after the settle is `postBreach`: post-settle free capital plus locked margin stays
below the refreshed maintenance margin, so Core's Mode 1 equity guard passes with shortfall `0`.
Keeper solvency premises are stated against the post-settle market `coverM1 M L`. -/
structure MultiLegMode1GeneralConditions (input : Ptr) (s : SvmState) extends MultiLegMode1Wire input s where
  lossLePos : legLossNat L M ≤ L.posPnl.toNat
  posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat
  totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M
  posWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64
  posMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat
  capFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64
  dCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64
  cachedPos : 0 < L.cachedMm.toNat
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  feeBpsLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  availFit : (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat < 2 ^ 64
  postBreach : (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat <
    (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat
  feeLive : ∀ (u : SvmState) (fee : UInt64),
    Ctx sIn u (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) (coverD1 D L M) (coverM1 M L) (coverH1 H L M)
      (coverL1 H L M slot) → fee.toNat = coverFeeNat H L M →
    ∃ u', TypedLiqPhases.liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) (coverH1 H L M).capital
        (coverL1 H L M slot).lockedMm fee tokProg vault mint liqTok (AccountView.keyPtr dex) u =
      .ok () u' ∧
      Ctx sIn u' (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) (TypedLiqPhases.feeDex (coverD1 D L M) fee)
        (coverM1 M L) (coverFeeH H L M fee) (coverFeeL H L M slot fee) ∧
      u'.stackSp = u.stackSp ∧ MemBelowSpOr u u' (fun _ => False)
  kfits : SyncFits (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot) (coverM1 M L)
      L.side L.rawBasis) (bumped (coverM1 M L)) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot) (coverM1 M L)
      L.side L.rawBasis) (bumped (coverM1 M L)) (coverM1 M L).mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot)
      (coverM1 M L) L.side L.rawBasis) (bumped (coverM1 M L)) (coverM1 M L).imBps ≤
    HK.capital.toNat + HK.totalLockedMm.toNat
variable {input : Ptr} {s : SvmState} (h : MultiLegMode1GeneralConditions input s)
abbrev MultiLegMode1GeneralConditions.d : Ptr := AccountView.dataPtr h.dex
abbrev MultiLegMode1GeneralConditions.m : Ptr := AccountView.dataPtr h.mkt
abbrev MultiLegMode1GeneralConditions.pK : Ptr := AccountView.dataPtr h.kp
abbrev MultiLegMode1GeneralConditions.pT : Ptr := AccountView.dataPtr h.victim
abbrev MultiLegMode1GeneralConditions.Q : Ptr → Prop :=
  AbstractTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK
end Percolator.Verify.AbstractLiqMultiCoverC
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverC."
