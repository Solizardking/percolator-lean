import Percolator.Verify.TypedTradePrefixRun
import LeanSVM.Verify.Hygiene

/-!
Constructive kernel-level execution of `Core.Kernels.tradeCore` (`mode = 0`) opening a
balanced Long/Short pair (`qty > 0`, `execPrice = M.markPrice`, `fundingCfg = 0`) on an
empty active market from two flat portfolios, supporting arbitrary `tradeFeeBps` (`fee ≥ 0`).
-/

namespace Percolator.Verify.TypedTradeOpenCore

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels

/-- Expected ceiling trade fee `computeMarginReq qty markPrice bps`. -/
def tradeFeeNat (qty markPrice bps : UInt64) : Nat :=
  let notCeil := (qty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat
  (notCeil * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat

/-- Constructive execution of `computeMarginReq qty markPrice bps` for `qty > 0`. -/
theorem computeMarginReq_exists {qty markPrice bps : UInt64} {s : SvmState}
    (hPos : 0 < qty.toNat) (room : StackRoom s 16)
    (hNotFit : (qty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hFeeFit : tradeFeeNat qty markPrice bps < 2 ^ 64) :
    ∃ t, computeMarginReq qty markPrice bps s = .ok (UInt64.ofNat (tradeFeeNat qty markPrice bps)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 16 := by
  have hNz : qty ≠ 0 := fun h => by simp [h] at hPos
  obtain ⟨n1, s1, h1, v1, -, st1, m1, -⟩ :=
    mulDiv64Ceil_succeeds_full qty markPrice POS_SCALE s (by decide) hNotFit (room.mono (by omega))
  have hRoom1 : StackRoom s1 8 := st1.room_after (need := 8) room
  have hFit2 : (n1.toNat * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := by
    rw [v1]
    exact hFeeFit
  obtain ⟨f1, t, h2, v2, -, st2, m2, -⟩ :=
    mulDiv64Ceil_succeeds_full n1 bps BPS_DEN s1 (by decide) hFit2 hRoom1
  have hEq : f1 = UInt64.ofNat (tradeFeeNat qty markPrice bps) := by
    apply UInt64.toNat_inj.mp
    rw [v2, v1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFeeFit]
    rfl
  refine ⟨t, ?_, (memStackOr_false_of_stack m1).trans_same (memStackOr_false_of_stack m2), st1.trans st2⟩
  unfold computeMarginReq
  rw [ite_eq_right (by simp [hNz])]
  exact bind_step h1 (hEq ▸ h2)

/-- Market record after `tradeCore (mode = 0)` opens `qty` Long/Short on an empty market. -/
def openedMkt (M : Market) (qty fee : UInt64) : Market :=
  { M with
    oiLong := qty, oiShort := qty, rawBasisLong := qty, rawBasisShort := qty
    adlLong := ADL_ONE, adlShort := ADL_ONE
    activeLegs := M.activeLegs + 2
    rewardAccrued := M.rewardAccrued + (fee + fee) }

/-- Dex record after `tradeCore (mode = 0)` charges `fee` to each side (`2 * fee` total). -/
def openedDex (D : Dex) (fee : UInt64) : Dex :=
  { D with
    totalCapital := D.totalCapital - (fee + fee)
    totalRewards := D.totalRewards + (fee + fee) }

/-- Portfolio header after `tradeCore (mode = 0)` debits `fee` and locks `mm`. -/
def openedHdr (H : PortfolioHeader) (fee mm im : UInt64) : PortfolioHeader :=
  { H with capital := H.capital - fee - mm, totalLockedMm := mm, totalMm := mm, totalIm := im }

/-- Open leg record written to slot 0 by `tradeCore (mode = 0)`. -/
def openedLeg (M : Market) (mktKey : Pubkey) (side : UInt8) (qty mm im curSlot : UInt64) : Leg :=
  { active := 1, side := side, bankruptMark := 0
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0
    marketId := M.marketId, market := mktKey, rawBasis := qty
    entryK := if side = SIDE_LONG then M.kLong else M.kShort
    posPnl := 0, cachedMm := mm, cachedIm := im, lastRefreshSlot := curSlot, lockedMm := mm }

/-- Pure economic & arithmetic obligations for `tradeCore (mode = 0)` on an empty active market. -/
structure OpenMode0Data (D : Dex) (M : Market) (HL HS : PortfolioHeader) (qty slot : UInt64) : Prop where
  active : M.status = STATUS_ACTIVE
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  empty : M.oiLong = 0 ∧ M.oiShort = 0 ∧ M.rawBasisLong = 0 ∧ M.rawBasisShort = 0
  noFund : M.fundingCfg = 0
  qtyPos : 0 < qty.toNat
  qtyLeMaxOi : qty ≤ M.maxOi
  qtyLeMaxRaw : qty ≤ MAX_RAW
  notionalOk : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
  actFit : M.activeLegs.toNat + 2 < 2 ^ 64
  hL0 : HL.totalMm = 0 ∧ HL.totalIm = 0 ∧ HL.totalLockedMm = 0
  hS0 : HS.totalMm = 0 ∧ HS.totalIm = 0 ∧ HS.totalLockedMm = 0
  feeFit : tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  twoFeeFit : 2 * tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  capLGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ HL.capital.toNat
  capSGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ HS.capital.toNat
  totCapGe2Fee : 2 * tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ D.totalCapital.toNat
  rewFit : M.rewardAccrued.toNat + 2 * tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  totRewFit : D.totalRewards.toNat + 2 * tradeFeeNat qty M.markPrice M.tradeFeeBps < 2 ^ 64
  mmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64
  imFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64
  mmLeCapL : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
    HL.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps
  mmLeCapS : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
    HS.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps
  imLeCapL : balMarginNat qty M.markPrice M.imBps M.minMm ≤
    HL.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps
  imLeCapS : balMarginNat qty M.markPrice M.imBps M.minMm ≤
    HS.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps

theorem newMarginNat_bal_eq (L : Leg) (M : Market) (bps : UInt64)
    (hSide : L.side ≠ SIDE_FLAT) (hPos : 0 < L.rawBasis.toNat)
    (hBal : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = L.rawBasis ∧
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = L.rawBasis) :
    newMarginNat L M bps = balMarginNat L.rawBasis M.markPrice bps M.minMm := by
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
  have hReq : marginReqNat L.rawBasis.toNat M.markPrice.toNat bps.toNat =
      ((L.rawBasis.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat *
        bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat := by
    unfold marginReqNat
    have hP : POS_SCALE.toNat = 1000000 := rfl
    have hB : BPS_DEN.toNat = 10000 := rfl
    rw [ite_eq_right hNzNat, hP, hB]
  unfold newMarginNat
  dsimp only
  rw [hEff, hBal.1, hBal.2]
  unfold marginAdlFloorNat
  rw [ite_eq_right hNzNat, hDust, Nat.add_zero, hReq]
  unfold balMarginNat
  dsimp only
  by_cases hlt : ((L.rawBasis.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat *
      bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < M.minMm.toNat
  · rw [ite_eq_left hlt, Nat.max_eq_left (Nat.le_of_lt hlt),
      ite_eq_right (fun hc => Nat.lt_irrefl _ hc.2)]
  · rw [ite_eq_right hlt, Nat.max_eq_right (Nat.le_of_not_lt hlt),
      ite_eq_right (fun hc => hlt hc.2)]

/-- `SyncFits` for any balanced single-leg portfolio whose header totals equal slot 0's cached margins/lock. -/
theorem syncFits_bal_general {L : Leg} {M : Market} {H : PortfolioHeader}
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

theorem syncFits_bal_open {L : Leg} {M : Market} {H : PortfolioHeader}
    (hSide : L.side ≠ SIDE_FLAT) (hPos : 0 < L.rawBasis.toNat)
    (hBal : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = L.rawBasis ∧
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = L.rawBasis)
    (hNotOk : (L.rawBasis.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmFit : balMarginNat L.rawBasis M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat L.rawBasis M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hL0 : L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0)
    (hH0 : H.totalMm = 0 ∧ H.totalIm = 0 ∧ H.totalLockedMm = 0) :
    SyncFits L M H :=
  syncFits_bal_general hSide hPos hBal hNotOk hMmFit hImFit
    ⟨hL0.1.trans hH0.1.symm, hL0.2.1.trans hH0.2.1.symm, hL0.2.2.trans hH0.2.2.symm⟩
    (by
      rw [hH0.2.2, UInt64.toNat_zero, Nat.add_zero]
      exact H.capital.toNat_lt)

#print axioms computeMarginReq_exists
#print axioms newMarginNat_bal_eq
#print axioms syncFits_bal_open

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenCore."

end Percolator.Verify.TypedTradeOpenCore
