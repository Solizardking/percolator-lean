import Percolator.Verify.TypedTradeOpenPhases
import LeanSVM.Verify.Hygiene

/-!
Data structures, output record definitions, and phase helpers (`findLegLoop_slot0`,
`sideCapAndRedU64_bal`, `freeLegIfEmpty_posPnl_noop`, `close_mode2_buyer_fee_block`) for
constructive `Core.Kernels.tradeCore` (`mode = 2`, Long→Long hand-off close with deferred winner PnL).
-/

namespace Percolator.Verify.TypedTradeCloseStep

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.TypedTradeOpenStep
open Percolator.Verify.TypedTradeOpenPhases

/-- Dex record after `tradeCore (mode = 2)` charges buyer `fee`. -/
def closedDex (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, totalRewards := D.totalRewards + fee }

/-- Market record after `tradeCore (mode = 2)` hand-off close with deferred winner PnL `winGain LL M`:
OI, rawBasis, ADL, and `activeLegs` are bit-for-bit invariant, while `totalPosPnl` records the
deferred profit (`realizedPool = 0`, `maxFrontBps = 0`) and `rewardAccrued` credits buyer `fee`. -/
def closedMkt (M : Market) (LL : Leg) (fee : UInt64) : Market :=
  { M with
    totalPosPnl := M.totalPosPnl + winGain LL M
    rewardAccrued := M.rewardAccrued + fee }

/-- Seller portfolio header after `tradeCore (mode = 2)` full Long close: locked MM is released
back to free `capital`, margins drop to `0`, and profit remains deferred in `slot0.posPnl`. -/
def closedSellerHdr (HL : PortfolioHeader) (LL : Leg) : PortfolioHeader :=
  { HL with capital := HL.capital + LL.lockedMm, totalLockedMm := 0, totalMm := 0, totalIm := 0 }

/-- Seller slot 0 leg after `tradeCore (mode = 2)` full Long close with deferred winner PnL. -/
def closedSellerLeg (LL : Leg) (M : Market) (curSlot : UInt64) : Leg :=
  { LL with
    side := SIDE_FLAT, rawBasis := 0, entryK := M.kLong
    posPnl := LL.posPnl + winGain LL M
    cachedMm := 0, cachedIm := 0, lockedMm := 0, bankruptMark := 0
    lastRefreshSlot := curSlot
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }

/-- Pure economic & arithmetic obligations for `tradeCore (mode = 2)` (winning Long seller `HL/LL`
handing off `qty` at `M.markPrice` to empty buyer `HC` on an unfunded active market). -/
structure CloseMode2Data (D : Dex) (M : Market) (HL HC : PortfolioHeader) (LL : Leg)
    (mktKey : Pubkey) (qty slot : UInt64) : Prop where
  active : M.status = STATUS_ACTIVE
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  noFund : M.fundingCfg = 0
  zeroPool : M.realizedPool = 0 ∧ M.maxFrontBps = 0
  balLong : M.oiLong = qty ∧ M.rawBasisLong = qty
  qtyPos : 0 < qty.toNat
  actGe1 : 1 ≤ M.activeLegs.toNat
  sellerLeg : LL.active ≠ 0 ∧ LL.side = SIDE_LONG ∧ LL.marketId = M.marketId ∧ LL.market = mktKey ∧
    LL.rawBasis = qty ∧ LL.posPnl = 0 ∧
    LL.cachedMm = HL.totalMm ∧ LL.cachedIm = HL.totalIm ∧ LL.lockedMm = HL.totalLockedMm
  sellerCapFit : HL.capital.toNat + LL.lockedMm.toNat < 2 ^ 64
  winUp : LL.entryK < M.kLong
  winPos : 0 < (M.totalPosPnl + winGain LL M).toNat
  winPnlPos : 0 < (winGain LL M).toNat
  buyer0 : HC.totalMm = 0 ∧ HC.totalIm = 0 ∧ HC.totalLockedMm = 0
  notFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64
  feeFit : tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  capCGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ HC.capital.toNat
  totCapGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ D.totalCapital.toNat
  rewFit : M.rewardAccrued.toNat + tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  totRewFit : D.totalRewards.toNat + tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  mmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64
  imFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64
  mmLeCapC : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
    HC.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps
  imLeCapC : balMarginNat qty M.markPrice M.imBps M.minMm ≤
    HC.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps

/-- `findLegLoop` immediately returns slot `0` when slot `0` is active with matching `marketId`. -/
theorem findLegLoop_slot0 {p mid : UInt64} {s : SvmState} {L : Leg}
    (hL : Leg.read s (legPtrAt p 0) = L) (hAct : L.active ≠ 0) (hMid : L.marketId = mid) :
    findLegLoop p mid 0 s = .ok 0 s := by
  unfold findLegLoop
  rw [dite_eq_right (by decide : ¬ ((0 : UInt64) ≥ MAX_LEGS))]
  refine bind_step (fieldRun Leg.active hL) ?_
  have hActB : (L.active != 0) = true := by simp [hAct]
  rw [ite_eq_left hActB]
  refine bind_step (fieldRun Leg.marketId hL) ?_
  rw [ite_eq_left (beq_iff_eq.mpr hMid)]
  rfl

/-- `sideCapAndRedU64` on a balanced full-side close (`oi = rawMkt = rawLeg = qty > 0`) returns `qty`. -/
theorem sideCapAndRedU64_bal {qty : UInt64} (hPos : 0 < qty.toNat) (s : SvmState) :
    sideCapAndRedU64 qty qty qty qty s = .ok qty s := by
  have hGt : decide (qty > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_zero.symm ▸ hPos))
  have hNe : (qty == 0) = false := beq_false_of_ne fun h => by
    rw [h, UInt64.toNat_zero] at hPos
    exact Nat.lt_irrefl 0 hPos
  unfold sideCapAndRedU64
  refine bind_step (guard (by simp [hGt])) ?_
  rw [ite_eq_left (beq_self_eq_true qty), ite_eq_right (UInt64.lt_irrefl qty)]
  refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (by simp)) ?_)
  have hProp : proportionalRawRedU64 qty qty qty qty s = .ok qty s := by
    unfold proportionalRawRedU64
    rw [ite_eq_right (by simp [hNe]), ite_eq_left (beq_self_eq_true qty),
      ite_eq_right (UInt64.lt_irrefl qty)]
    rfl
  refine bind_step hProp ?_
  rw [ite_eq_left (beq_self_eq_true qty)]
  exact bind_step (guard (by simp [hGt])) rfl

/-- `freeLegIfEmpty` is a no-op when `posPnl > 0` (deferred winner PnL keeps the leg alive!). -/
theorem freeLegIfEmpty_posPnl_noop {p : Ptr} {s : SvmState} {L : Leg}
    (hL : Leg.read s (legPtrAt p 0) = L) (hPnl : 0 < L.posPnl.toNat) :
    freeLegIfEmpty p 0 s = .ok () s := by
  have hNe : (L.posPnl == 0) = false := beq_false_of_ne fun h => by
    rw [h, UInt64.toNat_zero] at hPnl
    exact Nat.lt_irrefl 0 hPnl
  unfold freeLegIfEmpty
  refine bind_step (fieldRun Leg.active hL) ?_
  by_cases hAct : (L.active != 0) = true
  · rw [ite_eq_left hAct]
    refine bind_step (fieldRun Leg.side hL) (bind_step (fieldRun Leg.rawBasis hL)
      (bind_step (fieldRun Leg.posPnl hL) (bind_step (fieldRun Leg.lockedMm hL) ?_)))
    rw [ite_eq_right (by simp [hNe])]
    rfl
  · rw [ite_eq_right hAct]
    rfl

/-- `SyncFits` for a single-leg portfolio whose header totals equal slot 0's cached margins/lock. -/
theorem syncFits_bal_existing {L : Leg} {M : Market} {H : PortfolioHeader}
    (hSide : L.side ≠ SIDE_FLAT) (hPos : 0 < L.rawBasis.toNat)
    (hBal : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = L.rawBasis ∧
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = L.rawBasis)
    (hNotOk : (L.rawBasis.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmFit : balMarginNat L.rawBasis M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat L.rawBasis M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hEq : L.cachedMm = H.totalMm ∧ L.cachedIm = H.totalIm ∧ L.lockedMm = H.totalLockedMm)
    (hCapFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    SyncFits L M H := by
  have hNz : L.rawBasis ≠ 0 := fun h => by
    rw [h, UInt64.toNat_zero] at hPos
    exact Nat.lt_irrefl 0 hPos
  have hNzNat : L.rawBasis.toNat ≠ 0 := Nat.ne_of_gt hPos
  have hEff : effNat L M = L.rawBasis.toNat := by
    unfold effNat
    rw [ite_eq_right (not_or.mpr ⟨hSide, hNz⟩)]
    dsimp only
    rw [hBal.1, hBal.2, ite_eq_right hNz, ite_eq_left (UInt64.le_refl _)]
  have hDust : adlDustNat L.rawBasis.toNat L.rawBasis.toNat L.rawBasis.toNat = 0 := by
    unfold adlDustNat
    rw [ite_eq_left (Or.inr (Or.inl (Nat.le_refl _)))]
  have hReqLe (bps : UInt64) (hFit : balMarginNat L.rawBasis M.markPrice bps M.minMm < 2 ^ 64) :
      marginReqNat L.rawBasis.toNat M.markPrice.toNat bps.toNat < 2 ^ 64 := by
    unfold marginReqNat
    have hP : POS_SCALE.toNat = 1000000 := rfl
    have hB : BPS_DEN.toNat = 10000 := rfl
    unfold balMarginNat at hFit
    dsimp only at hFit
    rw [hP, hB] at hFit
    rw [ite_eq_right hNzNat]
    split at hFit
    · omega
    · exact hFit
  unfold SyncFits
  rw [hEff, hBal.1, hBal.2, hDust, newMarginNat_bal_eq L M M.mmBps hSide hPos hBal,
    newMarginNat_bal_eq L M M.imBps hSide hPos hBal]
  have hP : POS_SCALE.toNat = 1000000 := rfl
  refine ⟨hP ▸ hNotOk, hReqLe M.mmBps hMmFit, (Nat.add_zero _).symm ▸ hReqLe M.mmBps hMmFit,
    hReqLe M.imBps hImFit, (Nat.add_zero _).symm ▸ hReqLe M.imBps hImFit, ?_, ?_, ?_, hCapFit⟩
  · rw [hEq.1, ite_eq_left (UInt64.le_refl _), UInt64.sub_self, UInt64.toNat_zero, Nat.zero_add]
    exact hMmFit
  · rw [hEq.2.1, ite_eq_left (UInt64.le_refl _), UInt64.sub_self, UInt64.toNat_zero, Nat.zero_add]
    exact hImFit
  · rw [hEq.2.2]
    exact Nat.le_refl _

/-- CPS buyer fee block in `tradeCore` (`mode = 2`): charges `fee` to buyer `pC`, credits
`rewardAccrued`/`totalRewards`, and runs no-op `updatePremiumEwma` (`fundingCfg = 0`). -/
theorem close_mode2_buyer_fee_block {d m pL pC : Ptr} (qf : QuadFrame d m pL pC)
    {qty : UInt64} {s : SvmState} {D : Dex} {M : Market} {HL HC : PortfolioHeader}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hHL : PortfolioHeader.read s pL = HL) (hHC : PortfolioHeader.read s pC = HC)
    (hNoFund : M.fundingCfg = 0)
    (hFeeFit : tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64)
    (hCapCGe : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ HC.capital.toNat)
    (hTotCapGe : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ D.totalCapital.toNat)
    (hRewFit : M.rewardAccrued.toNat + tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64)
    (hTotRewFit : D.totalRewards.toNat + tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    ∃ t,
      (∀ {k : SolanaM Unit} {u : SvmState}, k t = .ok () u →
        (if fee > 0 then do
          let cBuy ← PortfolioHeader.get_capital pC
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital pC (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m qty M.markPrice M.markPrice qty
          k
        else k) s = .ok () u) ∧
      Below s t (QuadWall d m pL pC) ∧ t.stackSp = s.stackSp ∧
      Dex.read t d = closedDex D fee ∧
      Market.read t m = { M with rewardAccrued := M.rewardAccrued + fee } ∧
      PortfolioHeader.read t pL = HL ∧
      PortfolioHeader.read t pC = { HC with capital := HC.capital - fee } ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pC j) = Leg.read s (legPtrAt pC j)) := by
  dsimp only
  let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFeeFit]
  by_cases hPos : fee > 0
  · obtain ⟨sC, hSetC, hbC, hspC, hDC, hMC, hHCC, hHLC, hLCC, hLLC⟩ :=
      set_cap_quad qf (Or.inr ⟨rfl, rfl⟩) (v := HC.capital - fee) (s := s)
    obtain ⟨t, hCred, hbF, hspF, hDF, hMF, hHLF, hHCF, hLLF, hLCF⟩ :=
      creditTradeFee_exists qf (hDC.trans hD) (hMC.trans hM)
        (hFeeNat.symm ▸ hTotCapGe) (hFeeNat.symm ▸ hRewFit) (hFeeNat.symm ▸ hTotRewFit)
    have hUpd := updatePremiumEwma_noFund (qty := qty) (execPrice := M.markPrice)
      (markP := M.markPrice) (oiRef := qty) hMF hNoFund
    have hGe : decide (HC.capital ≥ fee) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (hFeeNat.symm ▸ hCapCGe))
    refine ⟨t, fun hk => ?_, hbC.trans hbF, hspF.trans hspC, hDF, hMF,
      hHLF.trans (hHLC.trans hHL), hHCF.trans (hHC ▸ hHCC),
      fun j hj => (hLLF j hj).trans (hLLC j hj), fun j hj => (hLCF j hj).trans (hLCC j hj)⟩
    rw [ite_eq_left hPos]
    exact bind_step (fieldRun PortfolioHeader.capital hHC)
      (bind_step (guard hGe) (bind_step hSetC (bind_step hCred (bind_step hUpd hk))))
  · have hZ : UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)).toNat) :=
        fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      rw [UInt64.toNat_zero]
      omega)
    refine ⟨s, fun hk => by
        rw [ite_eq_right hPos]
        exact hk,
      ⟨fun _ _ => rfl, Nat.le_refl _⟩, rfl,
      by rw [hD, closedDex, hZ, UInt64.sub_zero, UInt64.add_zero],
      by rw [hM, hZ, UInt64.add_zero], hHL, by rw [hHC, hZ, UInt64.sub_zero],
      fun _ _ => rfl, fun _ _ => rfl⟩

#print axioms findLegLoop_slot0
#print axioms sideCapAndRedU64_bal
#print axioms freeLegIfEmpty_posPnl_noop
#print axioms syncFits_bal_existing
#print axioms close_mode2_buyer_fee_block

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseStep."

end Percolator.Verify.TypedTradeCloseStep
