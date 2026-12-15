import Percolator.Verify.AbstractWinnerPayoutGeneralStageA
import LeanSVM.Verify.Hygiene

/-!
Pure solvent-waterfall, `PayoutFits`, short-side loss, and Stage B obligation helpers
(`RefreshRecords`, `PoolOrFrontFunded`, `PayoutFits`, post-realize `Dex`/`Market`) over `WinnerStoryPre`.
-/

namespace Percolator.Verify.AbstractWinnerPayoutGeneralRealize

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownLosingLeg Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerLosersSeq
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.AbstractWinnerPayoutGeneralStageA

private abbrev rD1 (D0 : Dex) (p : UInt64) : Dex :=
  { D0 with vaultBalance := D0.vaultBalance + p, totalCapital := D0.totalCapital + p }
private abbrev rD4 (D0 : Dex) (M0 : Market) (principal qty p1 : UInt64) : Dex :=
  closedDex (openedDex (rD1 D0 principal) (gFee qty M0.markPrice M0.tradeFeeBps)) (gFee qty p1 M0.tradeFeeBps)
private abbrev rM4 (M0 : Market) (qty p1 slot0 : UInt64) : Market :=
  { gM3 M0 qty p1 slot0 with
    totalPosPnl := gPnl M0 qty p1, rewardAccrued := (gM3 M0 qty p1 slot0).rewardAccrued + gFee qty p1 M0.tradeFeeBps }

theorem solvent_eval_short {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {pnl : UInt64}
    (hLossEq : legLossNat L M = pnl.toNat) (hPos0 : L.posPnl = 0)
    (hSol : pnl.toNat ≤ H.capital.toNat) (hInsF0 : M.insFronted = 0) :
    legShortfallNat H L M = 0 ∧ solventBurn L M = 0 ∧ solventFree H L M = pnl ∧
    solventLock H L M = 0 ∧ solventDebit H L M = pnl ∧
    solventD D H L M = { D with totalCapital := D.totalCapital - pnl, totalResidual := D.totalResidual + pnl } ∧
    solventM H L M = { M with realizedPool := M.realizedPool + pnl } ∧
    solventH H L M = { H with capital := H.capital - pnl } ∧ solventL H L M = L := by
  have hW := solvent_waterfall_toNat H L M
  dsimp only [waterfallNat] at hW
  rw [hLossEq, hPos0, UInt64.toNat_zero, Nat.min_zero, Nat.sub_zero, Nat.min_eq_left hSol,
    Nat.sub_self, Nat.zero_min] at hW
  have hB : solventBurn L M = 0 := UInt64.toNat_inj.mp hW.1
  have hF : solventFree H L M = pnl := UInt64.toNat_inj.mp hW.2.1
  have hK : solventLock H L M = 0 := UInt64.toNat_inj.mp hW.2.2.1
  have hDeb : solventDebit H L M = pnl := (congrArg (· + solventLock H L M) hF).trans (hK ▸ UInt64.add_zero pnl)
  have hMin0 (x : UInt64) : minU x 0 = 0 := UInt64.toNat_inj.mp (by rw [minU_toNat, UInt64.toNat_zero, Nat.min_zero])
  refine ⟨by simp only [legShortfallNat, hLossEq, hPos0, UInt64.toNat_zero]
             omega, hB, hF, hK, hDeb,
    by simp only [solventD, waterfallD, creditedD, creditedM, hDeb, hInsF0, hMin0, UInt64.sub_zero, UInt64.add_zero],
    by simp only [solventM, waterfallM, creditedM, hB, hDeb, hInsF0, hMin0, UInt64.sub_zero, UInt64.add_zero],
    by simp only [solventH, hF, hK, UInt64.sub_zero], by simp only [solventL, hK, UInt64.sub_zero]⟩

private theorem payoutFits_of_zeroFront {D : Dex} {M : Market} {H : PortfolioHeader} {pnl : UInt64}
    (hMaxF : M.maxFrontBps = 0) (hInsF : M.insFronted = 0) (hMin : minU pnl M.realizedPool = pnl)
    (hPosTot : pnl.toNat ≤ M.totalPosPnl.toNat) (hRes : pnl.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pnl.toNat < 2 ^ 64) (hTotCap : D.totalCapital.toNat + pnl.toNat < 2 ^ 64) :
    PayoutFits D M H pnl := by
  have hFA : frontAvail M = 0 := by
    unfold frontAvail frontCap
    rw [show (M.maxFrontBps.toUInt64 == BPS_DEN) = false from hMaxF ▸ (by decide)]
    simp [hMaxF, hInsF]
  have hRes' : (minU pnl M.realizedPool).toNat ≤ D.totalResidual.toNat := hMin.symm ▸ hRes
  exact
    { posTot := hPosTot, residual := hRes', insurance := fun _ => by simp [hMin, UInt64.sub_self]
      totalInsurance := fun _ => by simp [hMin, UInt64.sub_self], cap := by simp [hMaxF]
      fronted := fun _ => by
        rw [hMin, UInt64.sub_self, UInt64.toNat_zero, Nat.add_zero]
        exact Nat.lt_of_lt_of_eq (UInt64.toNat_lt_size _) (by decide)
      capital := hCap, totalCapital := hTotCap
      available := hFA ▸ UInt64.toNat_zero ▸ Nat.add_zero 0 ▸ UInt64.toNat_lt_size _ }

theorem payoutFits_zero {D : Dex} {M : Market} {H : PortfolioHeader} (hMaxF : M.maxFrontBps = 0)
    (hInsF : M.insFronted = 0) : PayoutFits D M H 0 :=
  payoutFits_of_zeroFront hMaxF hInsF (UInt64.toNat_inj.mp (by rw [minU_toNat, UInt64.toNat_zero, Nat.zero_min]))
    (Nat.zero_le _) (Nat.zero_le _) (UInt64.toNat_zero ▸ Nat.add_zero _ ▸ UInt64.toNat_lt_size _)
    (UInt64.toNat_zero ▸ Nat.add_zero _ ▸ UInt64.toNat_lt_size _)

theorem payoutFits_pool_exact {D : Dex} {M : Market} {H : PortfolioHeader} {pnl : UInt64}
    (hR : M.realizedPool = pnl) (hTot : M.totalPosPnl = pnl) (hMaxF : M.maxFrontBps = 0)
    (hInsF : M.insFronted = 0) (hRes : pnl.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pnl.toNat < 2 ^ 64) (hTotCap : D.totalCapital.toNat + pnl.toNat < 2 ^ 64) :
    PayoutFits D M H pnl :=
  payoutFits_of_zeroFront hMaxF hInsF (hR ▸ UInt64.toNat_inj.mp (by rw [minU_toNat, Nat.min_self]))
    (hTot ▸ Nat.le_refl _) hRes hCap hTotCap

theorem short_loss_eq {M0 : Market} {mktKey : Pubkey} {qty mm0 im0 slot0 p1 fee0 fee1 pnl : UInt64}
    (hUp : M0.markPrice < p1) (hDiff : (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hKS : (p1 - M0.markPrice).toNat * K_SCALE.toNat ≤ M0.kShort.toNat) (hPnlLt : pnl.toNat < 2 ^ 64)
    (hCeil : (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
      (POS_SCALE * K_SCALE).toNat = pnl.toNat) :
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let M3 := { openedMkt M0 qty fee0 with
      kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK, markPrice := p1, lastOracleSlot := slot0 + 1 }
    let M4 := { M3 with totalPosPnl := pnl, rewardAccrued := M3.rewardAccrued + fee1 }
    let LS := openedLeg M0 mktKey SIDE_SHORT qty mm0 im0 slot0
    TypedGeneralLiveness.kSideOf LS M4 < LS.entryK ∧ legLossNat LS M4 = pnl.toNat := by
  dsimp only
  have hDiffPos : 0 < (p1 - M0.markPrice).toNat :=
    (UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hUp)).symm ▸ Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp hUp)
  have hDK : ((p1 - M0.markPrice) * K_SCALE).toNat = (p1 - M0.markPrice).toNat * K_SCALE.toNat :=
    (UInt64.toNat_mul ..).trans (Nat.mod_eq_of_lt hDiff)
  have hDKPos : 0 < ((p1 - M0.markPrice) * K_SCALE).toNat := hDK.symm ▸ Nat.mul_pos hDiffPos (by decide)
  have hSubK := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hDK.symm ▸ hKS))
  have hLt : M0.kShort - (p1 - M0.markPrice) * K_SCALE < M0.kShort := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨hLt, ?_⟩
  unfold legLossNat
  change (if M0.kShort - (p1 - M0.markPrice) * K_SCALE < M0.kShort then _ else 0) = _
  rw [ite_eq_left hLt]
  have hSubBack : M0.kShort - (M0.kShort - (p1 - M0.markPrice) * K_SCALE) = (p1 - M0.markPrice) * K_SCALE :=
    UInt64.toNat_inj.mp ((UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLt)).trans
      (hSubK ▸ Nat.sub_sub_self (hDK.symm ▸ hKS)))
  change min (2 ^ 64 - 1) ((qty.toNat * (M0.kShort - (M0.kShort - (p1 - M0.markPrice) * K_SCALE)).toNat +
    (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat) = pnl.toNat
  rw [hSubBack, hCeil, Nat.min_eq_right (Nat.le_sub_one_of_lt hPnlLt)]

theorem d4_totCap_toNat {D0 : Dex} {principal openFee closeFee : UInt64}
    (hDep : D0.totalCapital.toNat + principal.toNat < 2 ^ 64)
    (hGe2 : 2 * openFee.toNat ≤ D0.totalCapital.toNat + principal.toNat)
    (hGeC : closeFee.toNat ≤ (D0.totalCapital + principal - (openFee + openFee)).toNat) :
    (closedDex (openedDex
        { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
        openFee) closeFee).totalCapital.toNat =
      D0.totalCapital.toNat + principal.toNat - 2 * openFee.toNat - closeFee.toNat := by
  dsimp only [closedDex, openedDex]
  have hAdd1 := u64_add_toNat_noWrap hDep
  have hTwoFee : (openFee + openFee).toNat = 2 * openFee.toNat :=
    (u64_add_toNat_noWrap (a := openFee) (b := openFee) (by omega)).trans (Nat.two_mul _).symm
  have hSub1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hAdd1 ▸ hTwoFee ▸ hGe2))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hGeC), hSub1, hAdd1, hTwoFee]

theorem stageB_obligations {K : WinnerStoryKeys} {c0 : Chain}
    {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 fS2 : ChainAcct} {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (rHS2 : let M0 := Market.readBytes m0.data
      PortfolioHeader.readBytes fS2.data = openedHdr (PortfolioHeader.readBytes fS0.data)
        (gFee qty M0.markPrice M0.tradeFeeBps) (gBal qty M0.markPrice M0.mmBps M0.minMm)
        (gBal qty M0.markPrice M0.imBps M0.minMm))
    (rLS2 : let M0 := Market.readBytes m0.data
      portfolioLayout.readSlotBytes fS2.data 0 = openedLeg M0 K.mktKey SIDE_SHORT qty
        (gBal qty M0.markPrice M0.mmBps M0.minMm) (gBal qty M0.markPrice M0.imBps M0.minMm) c0.slot) :
    let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    let D4 := rD4 D0 M0 principal qty p1
    let M4 := rM4 M0 qty p1 c0.slot
    let HW4 := { PortfolioHeader.readBytes fW0.data with
      capital := principal - gFee qty M0.markPrice M0.tradeFeeBps, totalLockedMm := 0, totalMm := 0, totalIm := 0 }
    let D5 := solventD D4 (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4
    let M5 := solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4
    let pnl := gPnl M0 qty p1
    RefreshRecords K.dexKey K.mktKey D4 M4 fS2 0 ∧
    TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes fS2.data 0) M4 <
      (portfolioLayout.readSlotBytes fS2.data 0).entryK ∧
    (portfolioLayout.readSlotBytes fS2.data 0).posPnl.toNat ≤ legLossNat (portfolioLayout.readSlotBytes fS2.data 0) M4 ∧
    PoolOrFrontFunded M5 ∧ PayoutFits D5 M5 HW4 pnl ∧ (realizeD D5 M5 pnl).totalCapital = D4.totalCapital ∧
    (realizeD D5 M5 pnl).vaultBalance = (rD1 D0 principal).vaultBalance ∧
    (realizeD D5 M5 pnl).magic = MAGIC_DEX ∧ (realizeD D5 M5 pnl).quoteMint = K.mintKey ∧
    (realizeD D5 M5 pnl).vaultPda = K.vaultKey ∧ (realizeD D5 M5 pnl).decimals = D0.decimals ∧
    (realizeD D5 M5 pnl).vaultBump = D0.vaultBump ∧ (realizeM M5 pnl).status = STATUS_ACTIVE ∧
    (realizeM M5 pnl).realizedPool = 0 ∧ (realizeM M5 pnl).totalPosPnl = 0 := by
  dsimp only
  let D0 := Dex.readBytes d0.data
  let M0 := Market.readBytes m0.data
  let openFee := gFee qty M0.markPrice M0.tradeFeeBps
  let closeFee := gFee qty p1 M0.tradeFeeBps
  let mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm
  let im0 := gBal qty M0.markPrice M0.imBps M0.minMm
  let pnl := gPnl M0 qty p1
  let D4 := rD4 D0 M0 principal qty p1
  let M4 := rM4 M0 qty p1 c0.slot
  have hPnlNat : pnl.toNat =
      qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hOpenFeeNat : openFee.toNat = tradeFeeNat qty M0.markPrice M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hCloseFeeNat : closeFee.toNat = tradeFeeNat qty p1 M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.closeBuyer.2.2.2.1)
  have hMm0Nat : mm0.toNat = balMarginNat qty M0.markPrice M0.mmBps M0.minMm :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.mmFit)
  have hSL := short_loss_eq (M0 := M0) (mktKey := K.mktKey) (qty := qty) (mm0 := mm0) (im0 := im0)
    (slot0 := c0.slot) (p1 := p1) (fee0 := openFee) (fee1 := closeFee) (pnl := pnl)
    pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.2.1 (UInt64.toNat_lt_size pnl) (hPnlNat.symm ▸ pre.exactPnl.2.2)
  have hLossLt := rLS2 ▸ hSL.1
  have hPos0 : (portfolioLayout.readSlotBytes fS2.data 0).posPnl = 0 := rLS2 ▸ rfl
  have hCapS2 : (PortfolioHeader.readBytes fS2.data).capital.toNat =
      (PortfolioHeader.readBytes fS0.data).capital.toNat - openFee.toNat - mm0.toNat := by
    rw [rHS2]
    dsimp only [openedHdr]
    have hSub1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capSGeFee))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hSub1 ▸ hOpenFeeNat ▸ hMm0Nat ▸ pre.openOk.mmLeCapS)),
      hSub1]
  have hSolCap : pnl.toNat ≤ (PortfolioHeader.readBytes fS2.data).capital.toNat :=
    hCapS2 ▸ hPnlNat ▸ hOpenFeeNat ▸ hMm0Nat ▸ pre.loserSolvent.1
  obtain ⟨hNonB, hBurn, _, _, hDeb, hD5, hM5, hH5, hL5⟩ := solvent_eval_short (D := D4) (M := M4)
    (H := PortfolioHeader.readBytes fS2.data) (L := portfolioLayout.readSlotBytes fS2.data 0) (pnl := pnl)
    (rLS2 ▸ hSL.2) hPos0 hSolCap pre.mktUnfunded.2.2.2.1
  have hD4TotCap := d4_totCap_toNat pre.depFits.2 ((u64_add_toNat_noWrap pre.depFits.2).symm ▸
    hOpenFeeNat.symm ▸ pre.openOk.totCapGe2Fee) (hCloseFeeNat.symm ▸ pre.closeBuyer.2.2.2.2.2.1)
  have hM5R : (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
      M4).realizedPool = pnl :=
    (congrArg Market.realizedPool hM5).trans ((congrArg (· + pnl) pre.mktUnfunded.1).trans (UInt64.zero_add pnl))
  have hM5Tot : (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
      M4).totalPosPnl = pnl := congrArg Market.totalPosPnl hM5
  have hMinPP : minU pnl pnl = pnl := UInt64.toNat_inj.mp (by rw [minU_toNat, Nat.min_self])
  have hResFit : D0.totalResidual.toNat + pnl.toNat < 2 ^ 64 := hPnlNat.symm ▸ pre.loserSolvent.2.2.2.2
  have hDebLeD4 : pnl.toNat ≤ D4.totalCapital.toNat :=
    hD4TotCap ▸ hPnlNat ▸ hOpenFeeNat ▸ hCloseFeeNat ▸ pre.loserSolvent.2.1
  have hPnl0 : markedPnl (portfolioLayout.readSlotBytes fS2.data 0) M4 = 0 := by
    rw [markedPnl, ite_eq_left hLossLt, hBurn, hPos0, UInt64.sub_zero]
  have hMin0 (x : UInt64) : minU 0 x = 0 := UInt64.toNat_inj.mp (by rw [minU_toNat, UInt64.toNat_zero, Nat.zero_min])
  have rLS2' : portfolioLayout.readSlotBytes fS2.data (0 : UInt64).toNat =
      openedLeg M0 K.mktKey SIDE_SHORT qty mm0 im0 c0.slot := rLS2
  have hRec : RefreshRecords K.dexKey K.mktKey D4 M4 fS2 0 :=
    { magic := ⟨pre.magic.1, pre.magic.2.1, (congrArg PortfolioHeader.magic rHS2).trans pre.magic.2.2.2.1⟩
      linked := ⟨pre.linked.1, (congrArg PortfolioHeader.dex rHS2).trans pre.linked.2.2.2.2.1⟩
      index := by decide, first := fun _ h => absurd h (Nat.not_lt_zero _)
      target := rLS2' ▸ ⟨show (1 : UInt8) ≠ 0 from by decide, rfl, rfl⟩
      side := rLS2' ▸ (by decide : SIDE_SHORT ≠ SIDE_FLAT), risk := rLS2' ▸ pre.openOk.qtyPos
      live := ⟨pre.openOk.active, rLS2' ▸ pre.openOk.qtyPos,
        Nat.lt_of_le_of_lt (Nat.zero_le _) (UInt64.lt_iff_toNat_lt.mp pre.pxBounds.1),
        (u64_add_toNat_noWrap (a := c0.slot) (b := 1) pre.slotLt).symm ▸ Nat.succ_pos _⟩
      nonbankrupt := hNonB
      fits :=
        { loss := fun _ =>
            { posTot := (congrArg (fun l : Leg => l.posPnl.toNat) rLS2').symm ▸ Nat.zero_le _
              locked := rLS2' ▸ rHS2 ▸ Nat.le_refl _, debit := hDeb.symm ▸ hDebLeD4
              insurance := hDeb.symm ▸ hPnlNat.symm ▸ pre.loserSolvent.2.2.1
              totalInsurance := hDeb.symm ▸ hPnlNat.symm ▸ pre.loserSolvent.2.2.2.1
              pool := by rw [UInt64.toNat_zero, hDeb, show M4.realizedPool = 0 from pre.mktUnfunded.1,
                             UInt64.toNat_zero, Nat.zero_add]
                         exact Nat.lt_of_lt_of_eq (UInt64.toNat_lt_size pnl) (by decide)
              residual := hDeb.symm ▸ hResFit }
          payout := by rw [UInt64.toNat_zero, hPnl0]
                       dsimp only [markedM]
                       rw [ite_eq_left hLossLt, hM5]
                       exact payoutFits_zero pre.mktUnfunded.2.1 pre.mktUnfunded.2.2.2.1
          margins := fun D' M' H' r hPay => by
            rw [UInt64.toNat_zero, hPnl0] at hPay
            dsimp only [markedM, markedH] at hPay
            rw [ite_eq_left hLossLt, ite_eq_left hLossLt] at hPay
            have hMH : M' = solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
                  M4 ∧ H' = solventH (PortfolioHeader.readBytes fS2.data)
                  (portfolioLayout.readSlotBytes fS2.data 0) M4 ∧ r = 0 := by
              cases hPay
              · exact ⟨rfl, rfl, rfl⟩
              · exact ⟨by simp [UInt64.sub_zero], by simp [UInt64.add_zero], rfl⟩
              · exact ⟨by simp [hMin0, UInt64.sub_zero, UInt64.add_zero], by simp [UInt64.add_zero], by simp⟩
            rw [UInt64.toNat_zero, hMH.1, hMH.2.1, hMH.2.2, hM5, hH5]
            dsimp only [markedL]
            rw [ite_eq_left hLossLt, hL5, rLS2]
            refine syncFits_bal_existing (by decide : SIDE_SHORT ≠ SIDE_FLAT) pre.openOk.qtyPos ⟨rfl, rfl⟩
              (Nat.lt_of_le_of_lt pre.oracleClamp.2.2 (by decide)) pre.closeBuyer.2.2.2.2.2.2.2.2.1
              pre.closeBuyer.2.2.2.2.2.2.2.2.2.1 (rHS2 ▸ ⟨rfl, rfl, rfl⟩) (by
                rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSolCap), hCapS2, rHS2]
                change ((PortfolioHeader.readBytes fS0.data).capital.toNat - openFee.toNat - mm0.toNat -
                  pnl.toNat) + mm0.toNat < 2 ^ 64
                have hS : (PortfolioHeader.readBytes fS0.data).capital.toNat < 2 ^ 64 :=
                  Nat.lt_of_lt_of_eq (UInt64.toNat_lt_size _) (by decide)
                have hMmLe := hOpenFeeNat ▸ hMm0Nat ▸ pre.openOk.mmLeCapS
                omega) } }
  have hPayWin := payoutFits_pool_exact hM5R hM5Tot
    (hM5.symm ▸ pre.mktUnfunded.2.1) (hM5.symm ▸ pre.mktUnfunded.2.2.2.1)
    (by rw [congrArg Dex.totalResidual hD5, show D4.totalResidual = D0.totalResidual from rfl,
          u64_add_toNat_noWrap hResFit]
        omega)
    (by have hHW4Cap : ({ PortfolioHeader.readBytes fW0.data with
            capital := principal - openFee, totalLockedMm := 0, totalMm := 0, totalIm := 0 } :
            PortfolioHeader).capital = principal - openFee := rfl
        rw [hHW4Cap, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capLGeFee)),
          hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.2.1)
    (by rw [congrArg Dex.totalCapital hD5, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hDebLeD4)]
        have hT : D4.totalCapital.toNat < 2 ^ 64 := Nat.lt_of_lt_of_eq (UInt64.toNat_lt_size _) (by decide)
        omega)
  have hRD : realizeD (solventD D4 (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4)
      (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4) pnl =
      { D4 with totalResidual := D4.totalResidual + pnl - pnl } := by
    dsimp only [realizeD]
    rw [hM5R, hMinPP, UInt64.sub_self, hD5, UInt64.sub_zero, UInt64.sub_add_cancel]
  have hRM : realizeM (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4)
      pnl = { M4 with realizedPool := 0, totalPosPnl := 0 } := by
    dsimp only [realizeM]
    rw [hM5R, hM5Tot, hMinPP, UInt64.sub_self, UInt64.sub_zero, hM5, UInt64.add_zero]
    dsimp only
    rw [UInt64.add_zero]
  refine ⟨hRec, hLossLt, hPos0 ▸ Nat.zero_le _, Or.inl (hM5Tot ▸ hM5R ▸ Nat.le_refl _), hPayWin,
    (congrArg Dex.totalCapital hRD).trans rfl, (congrArg Dex.vaultBalance hRD).trans rfl,
    (congrArg Dex.magic hRD).trans pre.magic.1, (congrArg Dex.quoteMint hRD).trans pre.depSpl.dexMint,
    (congrArg Dex.vaultPda hRD).trans pre.depSpl.dexVault, (congrArg Dex.decimals hRD).trans rfl,
    (congrArg Dex.vaultBump hRD).trans rfl, (congrArg Market.status hRM).trans pre.openOk.active,
    (congrArg Market.realizedPool hRM).trans rfl, (congrArg Market.totalPosPnl hRM).trans rfl⟩

end Percolator.Verify.AbstractWinnerPayoutGeneralRealize

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutGeneralRealize."
