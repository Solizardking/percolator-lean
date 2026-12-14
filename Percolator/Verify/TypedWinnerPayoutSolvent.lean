import Percolator.Verify.TypedWinnerPayoutMid
import LeanSVM.Verify.Hygiene

/-!
Pure solvent-waterfall, zero-payout `PayoutFits`, and short-side loss identity helpers used by
Stage B of the 7-transaction compiled `Core.dispatch` winner payout chain.
-/

namespace Percolator.Verify.TypedWinnerPayoutSolvent

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownLosingLeg
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedWinnerPayoutSetup

theorem solvent_eval_short {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pnl : UInt64} (hLossEq : legLossNat L M = pnl.toNat) (hPos0 : L.posPnl = 0)
    (hSol : pnl.toNat ≤ H.capital.toNat) (hInsF0 : M.insFronted = 0) :
    legShortfallNat H L M = 0 ∧
    solventBurn L M = 0 ∧ solventFree H L M = pnl ∧ solventLock H L M = 0 ∧
    solventDebit H L M = pnl ∧
    solventD D H L M =
      { D with totalCapital := D.totalCapital - pnl, totalResidual := D.totalResidual + pnl } ∧
    solventM H L M = { M with realizedPool := M.realizedPool + pnl } ∧
    solventH H L M = { H with capital := H.capital - pnl } ∧
    solventL H L M = L := by
  have hW := solvent_waterfall_toNat H L M
  dsimp only [waterfallNat] at hW
  rw [hLossEq, hPos0, UInt64.toNat_zero, Nat.min_zero, Nat.sub_zero, Nat.min_eq_left hSol,
    Nat.sub_self, Nat.zero_min] at hW
  have hB : solventBurn L M = 0 := UInt64.toNat_inj.mp hW.1
  have hF : solventFree H L M = pnl := UInt64.toNat_inj.mp hW.2.1
  have hK : solventLock H L M = 0 := UInt64.toNat_inj.mp hW.2.2.1
  have hDeb : solventDebit H L M = pnl := by
    unfold solventDebit
    rw [hF, hK, UInt64.add_zero]
  have hSf : legShortfallNat H L M = 0 := by
    unfold legShortfallNat
    omega
  have hMin0 (x : UInt64) : minU x 0 = 0 := UInt64.toNat_inj.mp (by
    rw [minU_toNat, UInt64.toNat_zero, Nat.min_zero])
  have hD : solventD D H L M =
      { D with totalCapital := D.totalCapital - pnl, totalResidual := D.totalResidual + pnl } := by
    unfold solventD waterfallD creditedD creditedM
    dsimp only
    simp only [hDeb, hInsF0, hMin0, UInt64.sub_zero, UInt64.add_zero]
  have hM : solventM H L M = { M with realizedPool := M.realizedPool + pnl } := by
    unfold solventM waterfallM creditedM
    dsimp only
    simp only [hB, hDeb, hInsF0, hMin0, UInt64.sub_zero, UInt64.add_zero]
  have hH : solventH H L M = { H with capital := H.capital - pnl } := by
    unfold solventH
    rw [hF, hK, UInt64.sub_zero]
  have hL : solventL H L M = L := by
    unfold solventL
    rw [hK, UInt64.sub_zero]
  exact ⟨hSf, hB, hF, hK, hDeb, hD, hM, hH, hL⟩

theorem payoutFits_zero {D : Dex} {M : Market} {H : PortfolioHeader}
    (hMaxF : M.maxFrontBps = 0) (hInsF : M.insFronted = 0) :
    PayoutFits D M H 0 := by
  have hFA : frontAvail M = 0 := by
    unfold frontAvail frontCap
    have hNe : (M.maxFrontBps.toUInt64 == BPS_DEN) = false := by
      rw [hMaxF]
      decide
    rw [hNe]
    simp [hMaxF, hInsF]
  have hMin0 : minU 0 M.realizedPool = 0 := UInt64.toNat_inj.mp (by
    rw [minU_toNat, UInt64.toNat_zero, Nat.zero_min])
  exact
    { posTot := Nat.zero_le _
      residual := by
        rw [hMin0, UInt64.toNat_zero]
        exact Nat.zero_le _
      insurance := fun _ => by
        rw [hMin0, UInt64.sub_zero, UInt64.toNat_zero]
        exact Nat.zero_le _
      totalInsurance := fun _ => by
        rw [hMin0, UInt64.sub_zero, UInt64.toNat_zero]
        exact Nat.zero_le _
      fronted := fun _ => by
        rw [hMin0, UInt64.sub_zero, UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      capital := by
        rw [UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      totalCapital := by
        rw [UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      available := by
        rw [hFA, UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      cap := by
        rw [hMaxF]
        simp }

theorem short_loss_eq {M0 : Market} {mktKey : Pubkey} {qty mm0 im0 slot0 p1 fee0 fee1 pnl : UInt64}
    (hUp : M0.markPrice < p1) (hDiff : (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hKS : (p1 - M0.markPrice).toNat * K_SCALE.toNat ≤ M0.kShort.toNat)
    (hPnlLt : pnl.toNat < 2 ^ 64)
    (hCeil : (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
      (POS_SCALE * K_SCALE).toNat = pnl.toNat) :
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let M3 := { openedMkt M0 qty fee0 with
      kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
      markPrice := p1, lastOracleSlot := slot0 + 1 }
    let M4 := { M3 with totalPosPnl := pnl, rewardAccrued := M3.rewardAccrued + fee1 }
    let LS := openedLeg M0 mktKey SIDE_SHORT qty mm0 im0 slot0
    TypedGeneralLiveness.kSideOf LS M4 < LS.entryK ∧ legLossNat LS M4 = pnl.toNat := by
  dsimp only
  have hDiffPos : 0 < (p1 - M0.markPrice).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hUp)]
    exact Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp hUp)
  have hDK : ((p1 - M0.markPrice) * K_SCALE).toNat = (p1 - M0.markPrice).toNat * K_SCALE.toNat :=
    (UInt64.toNat_mul ..).trans (Nat.mod_eq_of_lt hDiff)
  have hDKPos : 0 < ((p1 - M0.markPrice) * K_SCALE).toNat :=
    hDK.symm ▸ Nat.mul_pos hDiffPos (by decide)
  have hDKLe : (p1 - M0.markPrice) * K_SCALE ≤ M0.kShort :=
    UInt64.le_iff_toNat_le.mpr (hDK.symm ▸ hKS)
  have hSubK : (M0.kShort - (p1 - M0.markPrice) * K_SCALE).toNat =
      M0.kShort.toNat - ((p1 - M0.markPrice) * K_SCALE).toNat :=
    UInt64.toNat_sub_of_le _ _ hDKLe
  have hKs : TypedGeneralLiveness.kSideOf (openedLeg M0 mktKey SIDE_SHORT qty mm0 im0 slot0)
      { { openedMkt M0 qty fee0 with
          kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE
          kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
          markPrice := p1, lastOracleSlot := slot0 + 1 } with
        totalPosPnl := pnl
        rewardAccrued := (openedMkt M0 qty fee0).rewardAccrued + fee1 } =
      M0.kShort - (p1 - M0.markPrice) * K_SCALE := rfl
  have hEnt : (openedLeg M0 mktKey SIDE_SHORT qty mm0 im0 slot0).entryK = M0.kShort := rfl
  have hLt : M0.kShort - (p1 - M0.markPrice) * K_SCALE < M0.kShort :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨by
      rw [hKs, hEnt]
      exact hLt, ?_⟩
  unfold legLossNat
  rw [hKs, hEnt, ite_eq_left hLt]
  have hSubBack : M0.kShort - (M0.kShort - (p1 - M0.markPrice) * K_SCALE) =
      (p1 - M0.markPrice) * K_SCALE := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLt), hSubK]
    omega)
  have hRaw : (openedLeg M0 mktKey SIDE_SHORT qty mm0 im0 slot0).rawBasis = qty := rfl
  rw [hSubBack, hRaw, hCeil, Nat.min_eq_right (Nat.le_sub_one_of_lt hPnlLt)]

theorem d4_totCap_toNat {D0 : Dex} {principal openFee closeFee : UInt64}
    (hDep : D0.totalCapital.toNat + principal.toNat < 2 ^ 64)
    (hGe2 : 2 * openFee.toNat ≤ D0.totalCapital.toNat + principal.toNat)
    (hGeC : closeFee.toNat ≤ (D0.totalCapital + principal - (openFee + openFee)).toNat) :
    (closedDex (openedDex
        { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
        openFee) closeFee).totalCapital.toNat =
      D0.totalCapital.toNat + principal.toNat - 2 * openFee.toNat - closeFee.toNat := by
  dsimp only [closedDex, openedDex]
  have hAdd1 : (D0.totalCapital + principal).toNat = D0.totalCapital.toNat + principal.toNat :=
    u64_add_toNat_noWrap hDep
  have hTwoFee : (openFee + openFee).toNat = 2 * openFee.toNat := by
    have hFit : openFee.toNat + openFee.toNat < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap hFit]
    omega
  have hLe1 : openFee + openFee ≤ D0.totalCapital + principal :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [hAdd1, hTwoFee]
      exact hGe2)
  have hSub1 := UInt64.toNat_sub_of_le _ _ hLe1
  have hLe2 : closeFee ≤ (D0.totalCapital + principal) - (openFee + openFee) :=
    UInt64.le_iff_toNat_le.mpr hGeC
  rw [UInt64.toNat_sub_of_le _ _ hLe2, hSub1, hAdd1, hTwoFee]

theorem payoutFits_pool_exact {D : Dex} {M : Market} {H : PortfolioHeader} {pnl : UInt64}
    (hR : M.realizedPool = pnl) (hTot : M.totalPosPnl = pnl)
    (hMaxF : M.maxFrontBps = 0) (hInsF : M.insFronted = 0)
    (hRes : pnl.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pnl.toNat < 2 ^ 64)
    (hTotCap : D.totalCapital.toNat + pnl.toNat < 2 ^ 64) :
    PayoutFits D M H pnl := by
  have hMin : minU pnl pnl = pnl := UInt64.toNat_inj.mp (by rw [minU_toNat, Nat.min_self])
  have hFA : frontAvail M = 0 := by
    unfold frontAvail frontCap
    have hNe : (M.maxFrontBps.toUInt64 == BPS_DEN) = false := by
      rw [hMaxF]
      decide
    rw [hNe]
    simp [hMaxF, hInsF]
  exact
    { posTot := hTot.symm ▸ Nat.le_refl _
      residual := by
        rw [hR, hMin]
        exact hRes
      insurance := fun _ => by
        rw [hR, hMin, UInt64.sub_self, UInt64.toNat_zero]
        exact Nat.zero_le _
      totalInsurance := fun _ => by
        rw [hR, hMin, UInt64.sub_self, UInt64.toNat_zero]
        exact Nat.zero_le _
      fronted := fun _ => by
        rw [hR, hMin, UInt64.sub_self, UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      capital := hCap
      totalCapital := hTotCap
      available := by
        rw [hFA, UInt64.toNat_zero, Nat.add_zero]
        exact UInt64.toNat_lt_size _
      cap := by
        rw [hMaxF]
        simp }

#print axioms solvent_eval_short
#print axioms payoutFits_zero
#print axioms short_loss_eq
#print axioms d4_totCap_toNat
#print axioms payoutFits_pool_exact

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutSolvent."

end Percolator.Verify.TypedWinnerPayoutSolvent
