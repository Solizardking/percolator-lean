import Percolator.Verify.TypedWinnerPayoutSolvent
import LeanSVM.Verify.Hygiene

/-!
Pure record & arithmetic obligations bridging Stage A (`cClose`, deferred winner `posPnl > 0`)
into Stage B (`permissionless_live_realize_flat_winner_seq` over `losers = [(pflSKey, 0)]`).
-/

namespace Percolator.Verify.TypedWinnerPayoutRealize

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownLosingLeg
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerSeq Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutSolvent

/-- Packages all pure obligations for Stage B (`permissionless_live_realize_flat_winner_seq` with
`losers = [(K.pflSKey, 0)]`), plus exact post-realize `(Dex, Market)` fields. -/
theorem stageB_obligations {K : WinnerStoryKeys} {c0 : Chain}
    {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 fS2 : ChainAcct} {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (rHS2 : let M0 := Market.readBytes m0.data
      PortfolioHeader.readBytes fS2.data = openedHdr (PortfolioHeader.readBytes fS0.data)
        (UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps))
        (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
        (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)))
    (rLS2 : let M0 := Market.readBytes m0.data
      portfolioLayout.readSlotBytes fS2.data 0 = openedLeg M0 K.mktKey SIDE_SHORT qty
        (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
        (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)) c0.slot) :
    let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    let HW0 := PortfolioHeader.readBytes fW0.data
    let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
    let closeFee := UInt64.ofNat (tradeFeeNat qty p1 M0.tradeFeeBps)
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let pnl := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
    let D1 := { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
    let M3 := { openedMkt M0 qty openFee with
      kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
      markPrice := p1, lastOracleSlot := c0.slot + 1 }
    let D4 := closedDex (openedDex D1 openFee) closeFee
    let M4 := { M3 with totalPosPnl := pnl, rewardAccrued := M3.rewardAccrued + closeFee }
    let HW4 := { HW0 with capital := principal - openFee, totalLockedMm := 0, totalMm := 0, totalIm := 0 }
    let D5 := solventD D4 (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4
    let M5 := solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4
    RefreshRecords K.dexKey K.mktKey D4 M4 fS2 0 ∧
    TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes fS2.data 0) M4 <
      (portfolioLayout.readSlotBytes fS2.data 0).entryK ∧
    (portfolioLayout.readSlotBytes fS2.data 0).posPnl.toNat ≤
      legLossNat (portfolioLayout.readSlotBytes fS2.data 0) M4 ∧
    PoolOrFrontFunded M5 ∧ PayoutFits D5 M5 HW4 pnl ∧
    (realizeD D5 M5 pnl).totalCapital = D4.totalCapital ∧
    (realizeD D5 M5 pnl).vaultBalance = D1.vaultBalance ∧
    (realizeD D5 M5 pnl).magic = MAGIC_DEX ∧ (realizeD D5 M5 pnl).quoteMint = K.mintKey ∧
    (realizeD D5 M5 pnl).vaultPda = K.vaultKey ∧ (realizeD D5 M5 pnl).decimals = D0.decimals ∧
    (realizeD D5 M5 pnl).vaultBump = D0.vaultBump ∧
    (realizeM M5 pnl).status = STATUS_ACTIVE ∧
    (realizeM M5 pnl).realizedPool = 0 ∧ (realizeM M5 pnl).totalPosPnl = 0 := by
  dsimp only
  let D0 := Dex.readBytes d0.data
  let M0 := Market.readBytes m0.data
  let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
  let closeFee := UInt64.ofNat (tradeFeeNat qty p1 M0.tradeFeeBps)
  let mm0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm)
  let im0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)
  let deltaK := (p1 - M0.markPrice) * K_SCALE
  let pnl := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
  let D1 := { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
  let M3 := { openedMkt M0 qty openFee with
    kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
    markPrice := p1, lastOracleSlot := c0.slot + 1 }
  let D4 := closedDex (openedDex D1 openFee) closeFee
  let M4 := { M3 with totalPosPnl := pnl, rewardAccrued := M3.rewardAccrued + closeFee }
  have hPnlNat : pnl.toNat = qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hOpenFeeNat : openFee.toNat = tradeFeeNat qty M0.markPrice M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hCloseFeeNat : closeFee.toNat = tradeFeeNat qty p1 M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.closeBuyer.2.2.2.1)
  have hMm0Nat : mm0.toNat = balMarginNat qty M0.markPrice M0.mmBps M0.minMm :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.mmFit)
  have hShortLoss := short_loss_eq (M0 := M0) (mktKey := K.mktKey) (qty := qty) (mm0 := mm0)
    (im0 := im0) (slot0 := c0.slot) (p1 := p1) (fee0 := openFee) (fee1 := closeFee) (pnl := pnl)
    pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.2.1 (UInt64.toNat_lt_size pnl) (hPnlNat.symm ▸ pre.exactPnl.2.2)
  have hLossLt : TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes fS2.data 0) M4 <
      (portfolioLayout.readSlotBytes fS2.data 0).entryK := by
    rw [rLS2]
    exact hShortLoss.1
  have hLossVal : legLossNat (portfolioLayout.readSlotBytes fS2.data 0) M4 = pnl.toNat := by
    rw [rLS2]
    exact hShortLoss.2
  have hPos0 : (portfolioLayout.readSlotBytes fS2.data 0).posPnl = 0 := by
    rw [rLS2]
    rfl
  have hCapS2 : (PortfolioHeader.readBytes fS2.data).capital.toNat =
      (PortfolioHeader.readBytes fS0.data).capital.toNat - openFee.toNat - mm0.toNat := by
    rw [rHS2]
    dsimp only [openedHdr]
    have hLe1 : openFee ≤ (PortfolioHeader.readBytes fS0.data).capital :=
      UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capSGeFee)
    have hSub1 := UInt64.toNat_sub_of_le _ _ hLe1
    have hLe2 : mm0 ≤ (PortfolioHeader.readBytes fS0.data).capital - openFee :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [hSub1, hOpenFeeNat, hMm0Nat]
        exact pre.openOk.mmLeCapS)
    rw [UInt64.toNat_sub_of_le _ _ hLe2, hSub1]
  have hSolCap : pnl.toNat ≤ (PortfolioHeader.readBytes fS2.data).capital.toNat := by
    rw [hCapS2, hPnlNat, hOpenFeeNat, hMm0Nat]
    exact pre.loserSolvent.1
  have hSol := solvent_eval_short (D := D4) (M := M4) (H := PortfolioHeader.readBytes fS2.data)
    (L := portfolioLayout.readSlotBytes fS2.data 0) (pnl := pnl)
    hLossVal hPos0 hSolCap pre.mktUnfunded.2.2.2.1
  have hD4TotCap : D4.totalCapital.toNat =
      D0.totalCapital.toNat + principal.toNat - 2 * openFee.toNat - closeFee.toNat :=
    d4_totCap_toNat pre.depFits.2 (by
      have hAdd := u64_add_toNat_noWrap pre.depFits.2
      rw [hOpenFeeNat, ← hAdd]
      exact pre.openOk.totCapGe2Fee) (by
        rw [hCloseFeeNat]
        exact pre.closeBuyer.2.2.2.2.2.1)
  have hM5R : (solventM (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) M4).realizedPool = pnl := by
    rw [hSol.2.2.2.2.2.2.1]
    change M0.realizedPool + pnl = pnl
    rw [pre.mktUnfunded.1, UInt64.zero_add]
  have hM5Tot : (solventM (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) M4).totalPosPnl = pnl :=
    congrArg Market.totalPosPnl hSol.2.2.2.2.2.2.1
  have hD5Res : (solventD D4 (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) M4).totalResidual = D0.totalResidual + pnl :=
    congrArg Dex.totalResidual hSol.2.2.2.2.2.1
  have hD5Cap : (solventD D4 (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) M4).totalCapital = D4.totalCapital - pnl :=
    congrArg Dex.totalCapital hSol.2.2.2.2.2.1
  have hMinPP : minU pnl pnl = pnl := UInt64.toNat_inj.mp (by rw [minU_toNat, Nat.min_self])
  have hResFit : D0.totalResidual.toNat + pnl.toNat < 2 ^ 64 := hPnlNat.symm ▸ pre.loserSolvent.2.2.2.2
  have hDebLeD4 : pnl.toNat ≤ D4.totalCapital.toNat := by
    rw [hD4TotCap, hPnlNat, hOpenFeeNat, hCloseFeeNat]
    exact pre.loserSolvent.2.1
  have hPnl0 : markedPnl (portfolioLayout.readSlotBytes fS2.data 0) M4 = 0 := by
    unfold markedPnl
    rw [ite_eq_left hLossLt, hSol.2.1, hPos0]
    rfl
  have hLossFits : LossFits D4 M4 (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) :=
    { posTot := by
        rw [hPos0]
        exact Nat.zero_le _
      locked := by
        rw [rLS2, rHS2]
        exact Nat.le_refl _
      debit := hSol.2.2.2.2.1.symm ▸ hDebLeD4
      insurance := by
        rw [hSol.2.2.2.2.1, hPnlNat]
        exact pre.loserSolvent.2.2.1
      totalInsurance := by
        rw [hSol.2.2.2.2.1, hPnlNat]
        exact pre.loserSolvent.2.2.2.1
      pool := by
        rw [hSol.2.2.2.2.1]
        change M0.realizedPool.toNat + pnl.toNat < 2 ^ 64
        rw [pre.mktUnfunded.1, UInt64.toNat_zero, Nat.zero_add]
        exact UInt64.toNat_lt_size pnl
      residual := hSol.2.2.2.2.1.symm ▸ hResFit }
  have hLiveFits : LiveFits D4 M4 (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) :=
    { loss := fun _ => hLossFits
      payout := by
        rw [hPnl0]
        unfold markedM
        rw [ite_eq_left hLossLt, hSol.2.2.2.2.2.2.1]
        exact payoutFits_zero pre.mktUnfunded.2.1 pre.mktUnfunded.2.2.2.1
      margins := fun D' M' H' r hPay => by
        rw [hPnl0] at hPay
        simp only [markedM, markedH, hLossLt, ↓reduceIte] at hPay
        have hM' : M' = solventM (PortfolioHeader.readBytes fS2.data)
            (portfolioLayout.readSlotBytes fS2.data 0) M4 := by
          cases hPay with
          | deferred => rfl
          | pool => simp [UInt64.sub_zero]
          | fronted =>
            have h0 : minU 0 (solventM (PortfolioHeader.readBytes fS2.data)
                (portfolioLayout.readSlotBytes fS2.data 0) M4).realizedPool = 0 :=
              UInt64.toNat_inj.mp (by rw [minU_toNat, UInt64.toNat_zero, Nat.zero_min])
            simp [h0, UInt64.sub_zero, UInt64.add_zero]
        have hH' : H' = solventH (PortfolioHeader.readBytes fS2.data)
            (portfolioLayout.readSlotBytes fS2.data 0) M4 := by
          cases hPay with
          | deferred => rfl
          | pool => simp [UInt64.add_zero]
          | fronted => simp [UInt64.add_zero]
        rw [hM', hH', hSol.2.2.2.2.2.2.1, hSol.2.2.2.2.2.2.2.1]
        unfold markedL
        rw [ite_eq_left hLossLt, hSol.2.2.2.2.2.2.2.2]
        refine syncFits_bal_existing (by rw [rLS2]
                                         exact show SIDE_SHORT ≠ SIDE_FLAT from by decide)
          (by rw [rLS2]
              exact pre.openOk.qtyPos)
          (by rw [rLS2]
              exact ⟨rfl, rfl⟩)
          (by rw [rLS2]
              exact Nat.lt_of_le_of_lt pre.oracleClamp.2.2 (by decide))
          (by rw [rLS2]
              exact pre.closeBuyer.2.2.2.2.2.2.2.2.1)
          (by rw [rLS2]
              exact pre.closeBuyer.2.2.2.2.2.2.2.2.2.1)
          (by rw [rLS2, rHS2]
              exact ⟨rfl, rfl, rfl⟩) (by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSolCap), hCapS2, rHS2]
            change ((PortfolioHeader.readBytes fS0.data).capital.toNat - openFee.toNat - mm0.toNat -
              pnl.toNat) + mm0.toNat < 2 ^ 64
            have hS : (PortfolioHeader.readBytes fS0.data).capital.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
            have hMmLe : mm0.toNat ≤ (PortfolioHeader.readBytes fS0.data).capital.toNat - openFee.toNat := by
              rw [hOpenFeeNat, hMm0Nat]
              exact pre.openOk.mmLeCapS
            omega) }
  have hRec : RefreshRecords K.dexKey K.mktKey D4 M4 fS2 0 :=
    { magic := ⟨pre.magic.1, pre.magic.2.1, (congrArg PortfolioHeader.magic rHS2).trans pre.magic.2.2.2.1⟩
      linked := ⟨pre.linked.1, (congrArg PortfolioHeader.dex rHS2).trans pre.linked.2.2.2.2.1⟩
      index := by decide
      first := fun _ h => absurd h (Nat.not_lt_zero _)
      target := by
        rw [UInt64.toNat_zero, rLS2]
        exact ⟨show (1 : UInt8) ≠ 0 from by decide, rfl, rfl⟩
      side := by
        rw [UInt64.toNat_zero, rLS2]
        exact show SIDE_SHORT ≠ SIDE_FLAT from by decide
      risk := by
        rw [UInt64.toNat_zero, rLS2]
        exact pre.openOk.qtyPos
      live := ⟨pre.openOk.active, by
          rw [UInt64.toNat_zero, rLS2]
          exact pre.openOk.qtyPos,
        Nat.lt_of_le_of_lt (Nat.zero_le _) (UInt64.lt_iff_toNat_lt.mp pre.pxBounds.1),
        by
          change 0 < (c0.slot + 1).toNat
          rw [u64_add_toNat_noWrap pre.slotLt]
          exact Nat.succ_pos _⟩
      nonbankrupt := hSol.1
      fits := hLiveFits }
  have hPayWin : PayoutFits (solventD D4 (PortfolioHeader.readBytes fS2.data)
      (portfolioLayout.readSlotBytes fS2.data 0) M4)
      (solventM (PortfolioHeader.readBytes fS2.data)
        (portfolioLayout.readSlotBytes fS2.data 0) M4)
      { PortfolioHeader.readBytes fW0.data with
        capital := principal - openFee, totalLockedMm := 0, totalMm := 0, totalIm := 0 } pnl :=
    payoutFits_pool_exact hM5R hM5Tot
      (by
        rw [hSol.2.2.2.2.2.2.1]
        exact pre.mktUnfunded.2.1)
      (by
        rw [hSol.2.2.2.2.2.2.1]
        exact pre.mktUnfunded.2.2.2.1)
      (by
        rw [hD5Res, u64_add_toNat_noWrap hResFit]
        omega)
      (by
        change (principal - openFee).toNat + pnl.toNat < 2 ^ 64
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capLGeFee)),
          hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.2.1)
      (by
        rw [hD5Cap, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hDebLeD4)]
        have hT : D4.totalCapital.toNat < 2 ^ 64 := UInt64.toNat_lt_size D4.totalCapital
        omega)
  refine ⟨hRec, hLossLt, by
      rw [hPos0]
      exact Nat.zero_le _,
    Or.inl (by
      rw [hM5Tot, hM5R]
      exact Nat.le_refl _),
    hPayWin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold realizeD
    rw [hD5Cap]
    exact UInt64.sub_add_cancel _ _
  · exact congrArg Dex.vaultBalance hSol.2.2.2.2.2.1
  · exact (congrArg Dex.magic hSol.2.2.2.2.2.1).trans pre.magic.1
  · exact (congrArg Dex.quoteMint hSol.2.2.2.2.2.1).trans pre.depSpl.dexMint
  · exact (congrArg Dex.vaultPda hSol.2.2.2.2.2.1).trans pre.depSpl.dexVault
  · exact (congrArg Dex.decimals hSol.2.2.2.2.2.1).trans rfl
  · exact (congrArg Dex.vaultBump hSol.2.2.2.2.2.1).trans rfl
  · exact (congrArg Market.status hSol.2.2.2.2.2.2.1).trans pre.openOk.active
  · unfold realizeM
    dsimp only
    rw [hM5R, hMinPP, UInt64.sub_self]
  · unfold realizeM
    dsimp only
    rw [hM5Tot, UInt64.sub_self]

#print axioms stageB_obligations

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutRealize."

end Percolator.Verify.TypedWinnerPayoutRealize
