import Percolator.Verify.TypedWinnerPayoutStage1
import LeanSVM.Verify.Hygiene

/-!
Stage 2 of the 7-transaction compiled `Core.dispatch` winner payout chain:
appends Op 11 `Trade (mode = 2, Close Long via hand-off)` on top of `winner_deposit_open_oracle`,
reaching a `STATUS_ACTIVE` state `cClose` where the winner holds **provably deferred**
`posPnl = pnl > 0` (`realizedPool = 0`, `maxFrontBps = 0`, `totalPosPnl = pnl`) while the losing
Short remains open and untouched at slot 0.
-/

namespace Percolator.Verify.TypedWinnerPayoutMid

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.TypedTradeCloseChain
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutStage1
open Percolator.Verify.TypedExactTrace Percolator.Verify.TypedWinnerPayoutTrace

private theorem closeData_of_pre {K : WinnerStoryKeys} {c0 : Chain}
    {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct} {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1) :
    let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    let HW0 := PortfolioHeader.readBytes fW0.data
    let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
    let mm0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm)
    let im0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let D1 := { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
    let M3 := { openedMkt M0 qty openFee with
      kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
      markPrice := p1, lastOracleSlot := c0.slot + 1 }
    CloseMode2Data (openedDex D1 openFee) M3
      (openedHdr { HW0 with capital := principal } openFee mm0 im0)
      (PortfolioHeader.readBytes fC0.data)
      (openedLeg M0 K.mktKey SIDE_LONG qty mm0 im0 c0.slot) K.mktKey qty (c0.slot + 1) := by
  dsimp only
  obtain ⟨hWinUp, hWinEq⟩ := winGain_openedLong (M0 := Market.readBytes m0.data) (mktKey := K.mktKey)
    (qty := qty) (mm0 := UInt64.ofNat (balMarginNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).mmBps (Market.readBytes m0.data).minMm))
    (im0 := UInt64.ofNat (balMarginNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).imBps (Market.readBytes m0.data).minMm))
    (slot0 := c0.slot) (p1 := p1)
    (fee0 := UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).tradeFeeBps))
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1
  have hFee0Nat : (UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).tradeFeeBps)).toNat =
      tradeFeeNat qty (Market.readBytes m0.data).markPrice (Market.readBytes m0.data).tradeFeeBps :=
    (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hMm0Nat : (UInt64.ofNat (balMarginNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).mmBps (Market.readBytes m0.data).minMm)).toNat =
      balMarginNat qty (Market.readBytes m0.data).markPrice (Market.readBytes m0.data).mmBps
        (Market.readBytes m0.data).minMm :=
    (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt pre.openOk.mmFit)
  have hCapSub1 : (principal - UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).tradeFeeBps)).toNat =
      principal.toNat - tradeFeeNat qty (Market.readBytes m0.data).markPrice
        (Market.readBytes m0.data).tradeFeeBps :=
    (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFee0Nat.symm ▸ pre.openOk.capLGeFee))).trans
      (by rw [hFee0Nat])
  have hCapSub2 : (principal - UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).tradeFeeBps) - UInt64.ofNat (balMarginNat qty
      (Market.readBytes m0.data).markPrice (Market.readBytes m0.data).mmBps
      (Market.readBytes m0.data).minMm)).toNat =
      principal.toNat - tradeFeeNat qty (Market.readBytes m0.data).markPrice
        (Market.readBytes m0.data).tradeFeeBps - balMarginNat qty (Market.readBytes m0.data).markPrice
        (Market.readBytes m0.data).mmBps (Market.readBytes m0.data).minMm := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [hMm0Nat, hCapSub1]
      exact pre.openOk.mmLeCapL)), hCapSub1, hMm0Nat]
  have hPnlNat : (UInt64.ofNat (qty.toNat * ((p1 - (Market.readBytes m0.data).markPrice) * K_SCALE).toNat /
      (POS_SCALE * K_SCALE).toNat)).toNat =
      qty.toNat * ((p1 - (Market.readBytes m0.data).markPrice) * K_SCALE).toNat /
        (POS_SCALE * K_SCALE).toNat :=
    (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hActFit := pre.openOk.actFit
  exact
    { active := pre.openOk.active
      fresh := by simp [UInt64.sub_self, UInt64.zero_le]
      noFund := pre.openOk.noFund
      zeroPool := ⟨pre.mktUnfunded.1, pre.mktUnfunded.2.1⟩
      balLong := ⟨rfl, rfl⟩
      qtyPos := pre.openOk.qtyPos
      actGe1 := by
        change 1 ≤ ((Market.readBytes m0.data).activeLegs + 2).toNat
        have hTwo : (2 : UInt64).toNat = 2 := rfl
        have h2 := u64_add_toNat_noWrap (a := (Market.readBytes m0.data).activeLegs) (b := 2) (by omega)
        omega
      sellerLeg := ⟨show (1 : UInt8) ≠ 0 from by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      sellerCapFit := by
        dsimp only [openedHdr, openedLeg]
        rw [hCapSub2, hMm0Nat]
        have hP : principal.toNat < 2 ^ 64 := UInt64.toNat_lt_size principal
        have hLe : balMarginNat qty (Market.readBytes m0.data).markPrice (Market.readBytes m0.data).mmBps
            (Market.readBytes m0.data).minMm ≤ principal.toNat -
            tradeFeeNat qty (Market.readBytes m0.data).markPrice (Market.readBytes m0.data).tradeFeeBps :=
          pre.openOk.mmLeCapL
        omega
      winUp := hWinUp
      winPos := by
        rw [hWinEq]
        change 0 < ((Market.readBytes m0.data).totalPosPnl + _).toNat
        rw [pre.mktUnfunded.2.2.1, UInt64.zero_add, hPnlNat]
        exact pre.exactPnl.1
      winPnlPos := by
        rw [hWinEq, hPnlNat]
        exact pre.exactPnl.1
      buyer0 := ⟨pre.closeBuyer.1, pre.closeBuyer.2.1, pre.closeBuyer.2.2.1⟩
      notFit := Nat.lt_of_le_of_lt pre.oracleClamp.2.2 (by decide)
      feeFit := pre.closeBuyer.2.2.2.1
      capCGeFee := pre.closeBuyer.2.2.2.2.1
      totCapGeFee := pre.closeBuyer.2.2.2.2.2.1
      rewFit := pre.closeBuyer.2.2.2.2.2.2.1
      totRewFit := pre.closeBuyer.2.2.2.2.2.2.2.1
      mmFit := pre.closeBuyer.2.2.2.2.2.2.2.2.1
      imFit := pre.closeBuyer.2.2.2.2.2.2.2.2.2.1
      mmLeCapC := pre.closeBuyer.2.2.2.2.2.2.2.2.2.2.1
      imLeCapC := pre.closeBuyer.2.2.2.2.2.2.2.2.2.2.2 }

/-- Structured Stage A (`Deposit → Open → tick + Oracle → Close mode 2`): returns exact
`StageATrace` (all 4 compiled dispatches + clock tick) reaching `cClose` on `STATUS_ACTIVE`
where winner holds **provably deferred** `posPnl = pnl > 0` (`realizedPool = 0`,
`maxFrontBps = 0`, `totalPosPnl = pnl`), `fW4.capital = principal - openFee`, and losing Short
`fS2` is untouched. -/
theorem winner_deposit_open_oracle_close_exact
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 : Chain} {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct}
    {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (sigS : allowedSigners K.ownerSKey ∧ ¬ isOffCurve K.ownerSKey)
    (sigC : allowedSigners K.ownerCKey ∧ ¬ isOffCurve K.ownerCKey)
    (sigO : allowedSigners K.oracleKey ∧ ¬ isOffCurve K.oracleKey) :
    let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    let HW0 := PortfolioHeader.readBytes fW0.data
    let HS0 := PortfolioHeader.readBytes fS0.data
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
    let HW4 := { HW0 with capital := principal - openFee, totalLockedMm := 0, totalMm := 0, totalIm := 0 }
    let LW4 := closedSellerLeg (openedLeg M0 K.mktKey SIDE_LONG qty mm0 im0 c0.slot) M3 (c0.slot + 1)
    ∃ cClose d4 m4 fW4 fS2 tokW1 vlt1,
      StageATrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        principal qty M0.markPrice p1 c0 cClose ∧
      ChainDataBounded cClose ∧ cClose.slot = c0.slot + 1 ∧
      cClose.accts K.dexKey = some d4 ∧ cClose.accts K.mktKey = some m4 ∧
      cClose.accts K.pflWKey = some fW4 ∧ cClose.accts K.pflSKey = some fS2 ∧
      cClose.accts K.tokWKey = some tokW1 ∧ cClose.accts K.mintKey = some mnt0 ∧
      cClose.accts K.vaultKey = some vlt1 ∧
      d4.owner = K.pid ∧ m4.owner = K.pid ∧ fW4.owner = K.pid ∧ fS2.owner = K.pid ∧
      tokW1.owner = tokW0.owner ∧ vlt1.owner = vlt0.owner ∧
      d4.data.size = Dex.size.toNat ∧ m4.data.size = Market.size.toNat ∧
      fW4.data.size = portfolioLayout.totalSize.toNat ∧ fS2.data.size = portfolioLayout.totalSize.toNat ∧
      tokW1.data.size = tokW0.data.size ∧ vlt1.data.size = vlt0.data.size ∧
      Dex.readBytes d4.data = D4 ∧ Market.readBytes m4.data = M4 ∧
      PortfolioHeader.readBytes fW4.data = HW4 ∧
      portfolioLayout.readSlotBytes fW4.data 0 = LW4 ∧
      (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW4.data j = zeroLeg) ∧
      PortfolioHeader.readBytes fS2.data = openedHdr HS0 openFee mm0 im0 ∧
      portfolioLayout.readSlotBytes fS2.data 0 = openedLeg M0 K.mktKey SIDE_SHORT qty mm0 im0 c0.slot ∧
      tokW1.splAmount = tokW0.splAmount - principal ∧ vlt1.splAmount = vlt0.splAmount + principal ∧
      (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
        byteArrayRead tokW1.data off = byteArrayRead tokW0.data off) ∧
      (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
        byteArrayRead vlt1.data off = byteArrayRead vlt0.data off) := by
  dsimp only
  obtain ⟨c3, d2, m3, fW2, fS2, tokW1, vlt1, hTr13, s1⟩ :=
    winner_deposit_open_oracle_exact K pre sigW sigS sigO
  have hc3 := s1.cdb
  have hSlot3 := s1.slot
  obtain ⟨hd3, hm3, hfW3, hfS3, hfC3, htok3, hmnt3, hvlt3⟩ := s1.accts
  obtain ⟨od2, om3, ofW2, ofS2, otok1, ovlt1⟩ := s1.owner
  obtain ⟨sd2, sm3, sfW2, sfS2, stok1, svlt1⟩ := s1.size
  obtain ⟨aTok1, aVlt1, bTok1, bVlt1⟩ := s1.spl
  have rD2 := s1.rD
  have rM3 := s1.rM
  have rHW2 := s1.rHW
  have rLW2 := s1.rLW
  have hDist := pre.distinct
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDist (i := i) (j := j) hi hj hne
  have hDist4 : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.pflCKey, K.ownerCKey].Nodup :=
    nodup_of_map hDist (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩,
      ⟨4, by simp⟩, ⟨7, by simp⟩, ⟨8, by simp⟩]) (by simp)
  have hB4 : AgaveTxBounds c3 (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey)
      [K.ownerWKey, K.ownerCKey] (tradeIx 2 qty (Market.readBytes m3.data).markPrice) :=
    agaveTxBounds_of_chainDataBounded c3 _ _ _ hc3 (by simp [tradeMetas, MAX_TX_ACCOUNTS])
      (by simp [tradeIx_size, PACKET_DATA_SIZE])
  have hCD : CloseMode2Data (Dex.readBytes d2.data) (Market.readBytes m3.data)
      (PortfolioHeader.readBytes fW2.data) (PortfolioHeader.readBytes fC0.data)
      (portfolioLayout.readSlotBytes fW2.data 0) K.mktKey qty c3.slot := by
    rw [rD2, rM3, rHW2, rLW2, hSlot3]
    exact closeData_of_pre pre
  obtain ⟨t4, hDisp4, hSt4, hFr4, d4, m4, fW4, fC4, hd4, hm4, hfW4, hfC4,
      od4, om4, ofW4, _, sd4, sm4, sfW4, sfC4, rD4, rM4, rHW4, _, rLW4, _, roW4, _⟩ :=
    op11_trade_close_long_handoff_constructive c3 K.pid K.dexKey K.mktKey K.pflWKey K.ownerWKey
      K.pflCKey K.ownerCKey d2 m3 fW2 fC0 qty hB4 hDist4 hd3 hm3 hfW3 hfC3
      ⟨od2, om3, ofW2, pre.owner.2.2.2.2⟩ ⟨sd2, sm3, sfW2, pre.size.2.2.2.2⟩
      ⟨(congrArg Dex.magic rD2).trans pre.magic.1, (congrArg Market.magic rM3).trans pre.magic.2.1,
        (congrArg PortfolioHeader.magic rHW2).trans pre.magic.2.2.1, pre.magic.2.2.2.2⟩
      ⟨(congrArg Market.dex rM3).trans pre.linked.1,
        (congrArg PortfolioHeader.dex rHW2).trans pre.linked.2.2.1, pre.linked.2.2.2.2.2.2.1,
        (congrArg PortfolioHeader.owner rHW2).trans pre.linked.2.2.2.1, pre.linked.2.2.2.2.2.2.2⟩
      (rM3 ▸ pre.pxBounds.2) s1.roW pre.flatC hCD
  obtain ⟨c4, hc4Eq⟩ : ∃ c4, c4 = commitTx c3
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey)
      [K.ownerWKey, K.ownerCKey] t4 := ⟨_, rfl⟩
  rw [← hc4Eq] at hd4 hm4 hfW4 hfC4 hFr4
  have hM3Px : (Market.readBytes m3.data).markPrice = p1 := congrArg Market.markPrice rM3
  have hStep4 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey)
      [K.ownerWKey, K.ownerCKey] (tradeIx 2 qty p1) IxOp.trade c3 c4 :=
    ⟨hc4Eq.symm ▸ hSt4 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW sigC,
      hM3Px ▸ hB4, by simp [tradeIx_size], tradeIx_op 2 qty p1, ⟨t4, hM3Px ▸ hDisp4, hc4Eq⟩⟩
  have hc4 : ChainDataBounded c4 :=
    cdb_update4 hc3 hd3 hm3 hfW3 hfC3 hd4 hm4 hfW4 hfC4 sd4 sm4 sfW4 sfC4 hFr4
  have h4Fr : c4.accts K.pflSKey = some fS2 ∧ c4.accts K.tokWKey = some tokW1 ∧
      c4.accts K.mintKey = some mnt0 ∧ c4.accts K.vaultKey = some vlt1 :=
    ⟨(hFr4 K.pflSKey (kn 5 0) (kn 5 1) (kn 5 3) (kn 5 7)).trans hfS3,
      (hFr4 K.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (kn 9 7)).trans htok3,
      (hFr4 K.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (kn 10 7)).trans hmnt3,
      (hFr4 K.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (kn 11 7)).trans hvlt3⟩
  have hWinEq := (winGain_openedLong (M0 := Market.readBytes m0.data) (mktKey := K.mktKey)
    (qty := qty) (mm0 := UInt64.ofNat (balMarginNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).mmBps (Market.readBytes m0.data).minMm))
    (im0 := UInt64.ofNat (balMarginNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).imBps (Market.readBytes m0.data).minMm))
    (slot0 := c0.slot) (p1 := p1)
    (fee0 := UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
      (Market.readBytes m0.data).tradeFeeBps))
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1).2
  have hHW4Eq : PortfolioHeader.readBytes fW4.data =
      { PortfolioHeader.readBytes fW0.data with
        capital := principal - UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
          (Market.readBytes m0.data).tradeFeeBps)
        totalLockedMm := 0, totalMm := 0, totalIm := 0 } := by
    rw [rHW4, rHW2, rLW2]
    unfold closedSellerHdr openedHdr openedLeg
    dsimp only
    congr 1
    exact UInt64.sub_add_cancel _ _
  have hM4Eq : Market.readBytes m4.data =
      { { openedMkt (Market.readBytes m0.data) qty
            (UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
              (Market.readBytes m0.data).tradeFeeBps)) with
          kLong := (Market.readBytes m0.data).kLong + (p1 - (Market.readBytes m0.data).markPrice) * K_SCALE
          kShort := (Market.readBytes m0.data).kShort - (p1 - (Market.readBytes m0.data).markPrice) * K_SCALE
          markPrice := p1, lastOracleSlot := c0.slot + 1 } with
        totalPosPnl := UInt64.ofNat (qty.toNat * ((p1 - (Market.readBytes m0.data).markPrice) * K_SCALE).toNat /
          (POS_SCALE * K_SCALE).toNat)
        rewardAccrued := (openedMkt (Market.readBytes m0.data) qty
          (UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
            (Market.readBytes m0.data).tradeFeeBps))).rewardAccrued +
          UInt64.ofNat (tradeFeeNat qty p1 (Market.readBytes m0.data).tradeFeeBps) } := by
    rw [rM4, rM3, rLW2]
    unfold closedMkt
    dsimp only
    have hM3Tot : ({ openedMkt (Market.readBytes m0.data) qty
          (UInt64.ofNat (tradeFeeNat qty (Market.readBytes m0.data).markPrice
            (Market.readBytes m0.data).tradeFeeBps)) with
        kLong := (Market.readBytes m0.data).kLong + (p1 - (Market.readBytes m0.data).markPrice) * K_SCALE
        kShort := (Market.readBytes m0.data).kShort - (p1 - (Market.readBytes m0.data).markPrice) * K_SCALE
        markPrice := p1, lastOracleSlot := c0.slot + 1 }).totalPosPnl = 0 := pre.mktUnfunded.2.2.1
    rw [hWinEq, hM3Tot, UInt64.zero_add]
    rfl
  refine ⟨c4, d4, m4, fW4, fS2, tokW1, vlt1, ⟨c3, hTr13, hStep4⟩, hc4,
    ((congrArg Chain.slot hc4Eq).trans (commitTx_slot _ _ _ _)).trans hSlot3,
    hd4, hm4, hfW4, h4Fr.1, h4Fr.2.1, h4Fr.2.2.1, h4Fr.2.2.2, od4, om4, ofW4, ofS2, otok1, ovlt1,
    sd4.trans sd2, sm4.trans sm3, sfW4.trans sfW2, sfS2, stok1, svlt1,
    by
      rw [rD4, rD2, rM3]
      rfl,
    hM4Eq, hHW4Eq, by rw [rLW4, rM3, rLW2, hSlot3],
    roW4, s1.rHS, s1.rLS, aTok1, aVlt1, bTok1, bVlt1⟩

#print axioms winner_deposit_open_oracle_close_exact

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutMid."

end Percolator.Verify.TypedWinnerPayoutMid
