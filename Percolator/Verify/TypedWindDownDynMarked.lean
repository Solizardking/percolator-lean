import Percolator.Verify.TypedWindDownDynActive

/-!
# Mark-to-Market Bounds & Active/WindDown Winner Realization (Issue #146 P1 #1)

Helper lemmas `winner_or_wd_exists`, `marked_bounds`, and `marked_static` for
`op10_refreshLeg_dyn_of_gb`.
-/

namespace Percolator.Verify.TypedWindDownDynMarked

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedWindDownAndLiveness TypedWindDownTrace TypedGeneralLiveness TypedWindDownLosingLeg
open TypedLiqMultiLegCover TypedLiqMultiLegFinal TypedLiveRefresh TypedWindDownDynActive

theorem winner_or_wd_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (hSt : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN)
    (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat) (hPosTot : pp.toNat ≤ M.totalPosPnl.toNat)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat ≤ D.totalInsurance.toNat)
    (hCap : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (hCons : D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat < 2 ^ 64) :
    ∃ r t D' M' H', realizeWinnerPnl d m p pp s = .ok r t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧ Payout D M H pp D' M' H' r ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 := by
  rcases hSt with hAct | hWd
  · exact winner_exists_cond f c room pp hAct hBps hPosTot hRes hIns hCap hCons
  · by_cases zero : pp = 0
    · subst zero
      exact ⟨0, s, D, M, H, rfl, c, Payout.deferred, by omega⟩
    refine ⟨pp, s, D, M, H, ?_, c, Payout.deferred, by omega⟩
    unfold realizeWinnerPnl
    rw [ite_eq_right (by simpa using zero)]
    refine bind_step (fieldRun Market.realizedPool c.rm)
      (bind_step (fieldRun Market.totalPosPnl c.rm) (bind_step (fieldRun Market.status c.rm) ?_))
    rw [hWd, ite_eq_left (by decide)]
    rfl

private theorem minU_zero (x : UInt64) : minU 0 x = 0 :=
  UInt64.toNat_inj.mp (by rw [minU_toNat, UInt64.toNat_zero, Nat.zero_min])
private theorem creditedM_zero (M : Market) : creditedM M 0 = M := by
  cases M
  simp [creditedM, minU_zero]
private theorem creditedD_zero (D : Dex) (M : Market) : creditedD D M 0 = D := by
  cases D
  simp [creditedD, minU_zero]

private theorem satAddGain_le (g p t : UInt64) (hpt : p.toNat ≤ t.toNat) :
    (p + satAddGain g p t).toNat ≤ (t + satAddGain g p t).toNat := by
  unfold satAddGain
  dsimp only
  have hMax : (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hltP := p.toNat_lt
  have hltT := t.toNat_lt
  have hRP : (18446744073709551615 - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMax]
  have hRT : (18446744073709551615 - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMax]
  have hRoomLe : (minU (18446744073709551615 - p) (18446744073709551615 - t)).toNat ≤
      2 ^ 64 - 1 - t.toNat := by
    rw [minU_toNat]
    omega
  have hGLe : (minU g (minU (18446744073709551615 - p) (18446744073709551615 - t))).toNat ≤
      2 ^ 64 - 1 - t.toNat := by
    rw [minU_toNat]
    exact Nat.le_trans (Nat.min_le_right ..) hRoomLe
  have hEq : (if g < (if 18446744073709551615 - p < 18446744073709551615 - t
        then 18446744073709551615 - p else 18446744073709551615 - t)
      then g else (if 18446744073709551615 - p < 18446744073709551615 - t
        then 18446744073709551615 - p else 18446744073709551615 - t)) =
      minU g (minU (18446744073709551615 - p) (18446744073709551615 - t)) := rfl
  rw [hEq, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem marked_bounds {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hCons : D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat < 2 ^ 64)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat ≤ D.totalInsurance.toNat)
    (hCred : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (hPos : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat)
    (hSt : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN) :
    ((markedM H L M).status = STATUS_ACTIVE ∨ (markedM H L M).status = STATUS_WINDDOWN) ∧
    (markedM H L M).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
    (markedPnl L M).toNat ≤ (markedM H L M).totalPosPnl.toNat ∧
    (markedM H L M).realizedPool.toNat ≤ (markedD D H L M).totalResidual.toNat ∧
    (markedM H L M).insurance.toNat ≤ (markedD D H L M).totalInsurance.toNat ∧
    (markedH H L M).capital.toNat + (markedH H L M).totalLockedMm.toNat ≤
      (markedD D H L M).totalCapital.toNat ∧
    (markedD D H L M).totalCapital.toNat + (markedD D H L M).totalInsurance.toNat +
      (markedD D H L M).totalResidual.toNat < 2 ^ 64 ∧
    (markedL H L M).lockedMm.toNat ≤ (markedH H L M).totalLockedMm.toNat := by
  by_cases hLt : kSideOf L M < L.entryK
  · simp only [markedM, markedD, markedH, markedL, markedPnl, hLt, ↓reduceIte]
    have hBurnLe : (solventBurn L M).toNat ≤ L.posPnl.toNat := by
      unfold solventBurn
      rw [minU_toNat]
      exact Nat.min_le_right ..
    have hFreeLe : (solventFree H L M).toNat ≤ H.capital.toNat := by
      unfold solventFree
      rw [minU_toNat]
      exact Nat.min_le_right ..
    have hLockLe : (solventLock H L M).toNat ≤ L.lockedMm.toNat := by
      unfold solventLock
      rw [minU_toNat]
      exact Nat.min_le_right ..
    have hDebNat : (solventDebit H L M).toNat = (solventFree H L M).toNat + (solventLock H L M).toNat := by
      unfold solventDebit
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    unfold TypedLiqMultiLegFinal.solventM TypedLiqMultiLegFinal.solventD
      TypedLiqMultiLegFinal.solventH TypedLiqMultiLegFinal.solventL
      waterfallM waterfallD
    dsimp only
    rw [creditedM_zero, creditedD_zero]
    unfold creditedM creditedD
    have hRepLe : (minU (solventDebit H L M) M.insFronted).toNat ≤
        (solventDebit H L M).toNat := by
      rw [minU_toNat]
      exact Nat.min_le_left ..
    have hSubNat : (solventDebit H L M - minU (solventDebit H L M) M.insFronted).toNat =
        (solventDebit H L M).toNat - (minU (solventDebit H L M) M.insFronted).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRepLe)
    refine ⟨hSt, hBps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBurnLe),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hBurnLe hPos))]
      omega
    · dsimp only
      rw [UInt64.toNat_add, hSubNat, Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_add, hSubNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hFreeLe),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hLockLe hLock)),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
        UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_add, hSubNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hLockLe hLock))]
      omega
  · simp only [markedM, markedD, markedH, markedL, markedPnl, hLt, ↓reduceIte]
    refine ⟨hSt, hBps, ?_, hRes, hIns, hCred, hCons, hLock⟩
    unfold winGain
    split
    · exact satAddGain_le (winRawGain L M) L.posPnl M.totalPosPnl hPos
    · simp [hPos]

theorem marked_static (H : PortfolioHeader) (L : Leg) (M : Market) :
    (markedM H L M).magic = M.magic ∧ (markedM H L M).dex = M.dex ∧
    (markedM H L M).marketId = M.marketId ∧ (markedM H L M).status = M.status ∧
    (markedM H L M).oiLong = M.oiLong ∧ (markedM H L M).oiShort = M.oiShort ∧
    (markedM H L M).rawBasisLong = M.rawBasisLong ∧ (markedM H L M).rawBasisShort = M.rawBasisShort ∧
    (markedM H L M).markPrice = M.markPrice ∧ (markedM H L M).minMm = M.minMm ∧
    (markedM H L M).mmBps = M.mmBps ∧ (markedM H L M).imBps = M.imBps ∧
    (markedM H L M).kLong = M.kLong ∧ (markedM H L M).kShort = M.kShort ∧
    (markedM H L M).lastOracleSlot = M.lastOracleSlot ∧
    (markedH H L M).magic = H.magic ∧ (markedH H L M).dex = H.dex ∧
    (markedH H L M).totalMm = H.totalMm ∧ (markedH H L M).totalIm = H.totalIm ∧
    (markedL H L M).active = L.active ∧ (markedL H L M).side = L.side ∧
    (markedL H L M).rawBasis = L.rawBasis ∧ (markedL H L M).market = L.market ∧
    (markedL H L M).marketId = L.marketId ∧ (markedL H L M).cachedMm = L.cachedMm ∧
    (markedL H L M).cachedIm = L.cachedIm ∧ (markedL H L M).entryK = kSideOf L M := by
  by_cases hLt : kSideOf L M < L.entryK
  · simp [markedM, markedH, markedL, TypedLiqMultiLegFinal.solventM, TypedLiqMultiLegFinal.solventH,
      TypedLiqMultiLegFinal.solventL, waterfallM, creditedM, hLt]
  · simp [markedM, markedH, markedL, hLt]

private theorem syncFits_of_marginFits {D M H L D1 M1 H1 r}
    (hMF : MarginFits L M H)
    (pay : Payout (markedD D H L M) (markedM H L M) (markedH H L M) (markedPnl L M) D1 M1 H1 r)
    (hLock : (markedL H L M).lockedMm.toNat ≤ (markedH H L M).totalLockedMm.toNat)
    (hCap1 : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64) :
    SyncFits { markedL H L M with posPnl := r } M1 H1 := by
  have hMS := marked_static H L M
  have hPS := payout_static pay
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hMF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCap1⟩
  all_goals simp only [effNat, newMarginNat, marginAdlFloorNat, hMS, hPS] at *
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact hLock

theorem settle_dyn_nonbankrupt_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (hSt : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN)
    (hSide : L.side ≠ SIDE_FLAT) (hRawPos : 0 < L.rawBasis.toNat)
    (hSol : legShortfallNat H L M = 0)
    (hLossFits : kSideOf L M < L.entryK → LossFits D M H L)
    (hCons3 : D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat < 2 ^ 64)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat ≤ D.totalInsurance.toNat)
    (hCred : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (hPosLe : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat)
    (hMF : MarginFits L M H) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧
      M'.magic = M.magic ∧ M'.dex = M.dex ∧ M'.status = M.status ∧ M'.activeLegs = M.activeLegs ∧
      H'.magic = H.magic ∧ H'.dex = H.dex ∧ FreshLegAt curSlot M' L' ∧
      L'.active = L.active ∧ L'.side = L.side ∧ L'.market = L.market ∧ L'.marketId = L.marketId ∧
      RefreshMarginDelta M M' H H' L L' := by
  have hSol' : TypedLiqMultiLegExists.legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at hSol
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c room hSide hRawPos hSol' hLossFits
  have hMB := marked_bounds hCons3 hRes hIns hCred hPosLe hLock hBps hSt
  obtain ⟨r, b, D1, M1, H1, br, cb, pay, hCap1⟩ := winner_or_wd_exists (pf.leg hi) ca
    (roomA.mono (by omega)) (markedPnl L M)
    hMB.1 hMB.2.1 hMB.2.2.1 hMB.2.2.2.1 hMB.2.2.2.2.1 hMB.2.2.2.2.2.1 hMB.2.2.2.2.2.2.1
  have step := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep _ _ _
    (markedPnl L M) (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb r
  have hMS := marked_static H L M
  have hPS := payout_static pay
  have hSyncF := syncFits_of_marginFits hMF pay hMB.2.2.2.2.2.2.2 hCap1
  obtain ⟨t, nM, nI, tr, hnM, hnI, ct, -, -⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists pf hi
    curSlot cu ((step.room_after roomA).of_sp_eq usp)
    (hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hSide)
    (hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hRawPos) hSyncF
  have hPayStat : M1.magic = (markedM H L M).magic ∧ M1.dex = (markedM H L M).dex ∧
      M1.status = (markedM H L M).status ∧ M1.activeLegs = (markedM H L M).activeLegs ∧
      H1.magic = (markedH H L M).magic ∧ H1.dex = (markedH H L M).dex := by
    cases pay
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMkLegs : (markedM H L M).activeLegs = M.activeLegs := by
    by_cases hLt : kSideOf L M < L.entryK
    · simp [markedM, TypedLiqMultiLegFinal.solventM, waterfallM, creditedM, hLt]
    · simp [markedM, hLt]
  refine ⟨t, _, _, _, _, ?_, ct, hPayStat.1.trans hMS.1, hPayStat.2.1.trans hMS.2.1,
    hPayStat.2.2.1.trans hMS.2.2.2.1, hPayStat.2.2.2.1.trans hMkLegs,
    hPayStat.2.2.2.2.1.trans hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPayStat.2.2.2.2.2.trans hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨by simp [hPS, hMS], by simp [hPS, hMS], by simp [hPS, hMS], by simp [hPS, hMS],
     by simp [syncL, hMS], by simp only [syncL, hnM, newMarginNat, effNat, marginAdlFloorNat, hMS, hPS],
     by simp only [syncL, hnI, newMarginNat, effNat, marginAdlFloorNat, hMS, hPS],
     by simp only [syncH, syncL]
        rw [sub_add_u64_toNat _ _ _ (by simp only [hPS, hMS, hnM, newMarginNat, effNat, marginAdlFloorNat]
                                        exact hMF.2.2.2.2.2.1), hPS.2.2.2.2.2.2.2.2.2.2.2.1,
          hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp only [syncH, syncL]
        rw [sub_add_u64_toNat _ _ _ (by simp only [hPS, hMS, hnI, newMarginNat, effNat, marginAdlFloorNat]
                                        exact hMF.2.2.2.2.2.2), hPS.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩⟩
  · rw [expand curSlot]
    exact bind_step ar (bind_step br (bind_step ur (bind_step tr rfl)))
  · dsimp only [syncL, TypedGeneralLiveness.kSideOf]
    rw [hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPS.2.2.2.2.2.2.2.2.1, hPS.2.2.2.2.2.2.2.2.2.1,
      hMS.2.2.2.2.2.2.2.2.2.2.2.2.1, hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  · dsimp only [syncL]
    by_cases hSl : M1.lastOracleSlot = curSlot
    · exact Or.inr (by simp [hSl])
    · exact Or.inl hSl
  · dsimp only [syncL]
    rw [hnM]
    simp only [newMarginNat, effNat, marginAdlFloorNat, hMS, hPS]
  · simp only [effNat, hMS, hPS]
    exact hMF.1
  · simp only [effNat, hMS, hPS]
    exact hMF.2.2.1
  · exact hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hMS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

#print axioms winner_or_wd_exists
#print axioms marked_bounds
#print axioms settle_dyn_nonbankrupt_exists
end Percolator.Verify.TypedWindDownDynMarked
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynMarked."
