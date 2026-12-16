import Percolator.Verify.AbstractWinnerPayoutData
import LeanSVM.Verify.Hygiene

/-!
General Stage A (`Op 6 Deposit -> Op 11 Open -> tick + Op 4 Oracle -> Op 11 Close mode 2`)
over `WinnerStoryPre`: any keys, principal, qty, and upward price move `p0 -> p1`.
-/

namespace Percolator.Verify.AbstractWinnerPayoutGeneralStageA

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedOutageExit Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositChain
open Percolator.Verify.TypedOracleChain Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.AbstractTradeOpenCore
open Percolator.Verify.AbstractTradeOpenChain Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedTradeCloseChain
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerPayoutData

abbrev gFee (qty p bps : UInt64) : UInt64 := UInt64.ofNat (tradeFeeNat qty p bps)
abbrev gBal (qty p bps minM : UInt64) : UInt64 := UInt64.ofNat (balMarginNat qty p bps minM)
abbrev gPnl (M0 : Market) (qty p1 : UInt64) : UInt64 :=
  UInt64.ofNat (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat)
abbrev gM3 (M0 : Market) (qty p1 slot0 : UInt64) : Market :=
  let dK := (p1 - M0.markPrice) * K_SCALE
  { openedMkt M0 qty (gFee qty M0.markPrice M0.tradeFeeBps) with
    kLong := M0.kLong + dK, kShort := M0.kShort - dK, markPrice := p1, lastOracleSlot := slot0 + 1 }

theorem winGain_openedLong {M0 : Market} {mktKey : Pubkey} {qty mm0 im0 slot0 p1 fee0 : UInt64}
    (hTot0 : M0.totalPosPnl = 0) (hUp : M0.markPrice < p1)
    (hDiff : (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hKL : M0.kLong.toNat + (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hPnlLt : qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat < 2 ^ 64) :
    let M3 := { openedMkt M0 qty fee0 with
      kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE, kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := slot0 + 1 }
    let LW := openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0
    LW.entryK < M3.kLong ∧ winGain LW M3 = gPnl M0 qty p1 := by
  dsimp only
  have hDK : ((p1 - M0.markPrice) * K_SCALE).toNat = (p1 - M0.markPrice).toNat * K_SCALE.toNat :=
    (UInt64.toNat_mul ..).trans (Nat.mod_eq_of_lt hDiff)
  have hKLAdd := u64_add_toNat_noWrap (a := M0.kLong) (b := (p1 - M0.markPrice) * K_SCALE) (hDK.symm ▸ hKL)
  have hDiffPos : 0 < (p1 - M0.markPrice).toNat :=
    (UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hUp)).symm ▸ Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp hUp)
  have hDKPos : 0 < ((p1 - M0.markPrice) * K_SCALE).toNat := hDK.symm ▸ Nat.mul_pos hDiffPos (by decide)
  have hLt : M0.kLong < M0.kLong + (p1 - M0.markPrice) * K_SCALE := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨hLt, ?_⟩
  unfold winGain winRawGain satAddGain
  rw [show TypedGeneralLiveness.kSideOf (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0)
      { openedMkt M0 qty fee0 with
        kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE, kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
        markPrice := p1, lastOracleSlot := slot0 + 1 } = M0.kLong + (p1 - M0.markPrice) * K_SCALE from rfl]
  change (if M0.kLong < M0.kLong + (p1 - M0.markPrice) * K_SCALE then _ else 0) = _
  rw [ite_eq_left hLt]
  have hSub := UInt64.toNat_inj.mp ((UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLt)).trans
    (hKLAdd ▸ Nat.add_sub_cancel_left _ _))
  have hM3Tot : ({ openedMkt M0 qty fee0 with
      kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE, kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := slot0 + 1 }).totalPosPnl = 0 := hTot0
  rw [show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).rawBasis = qty from rfl,
    show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).entryK = M0.kLong from rfl,
    show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).posPnl = 0 from rfl,
    hM3Tot, hSub, UInt64.sub_zero, Nat.min_eq_right (Nat.le_sub_one_of_lt hPnlLt)]
  dsimp only
  rw [show (if (0xFFFFFFFFFFFFFFFF : UInt64) < 0xFFFFFFFFFFFFFFFF then
      (0xFFFFFFFFFFFFFFFF : UInt64) else 0xFFFFFFFFFFFFFFFF) = 0xFFFFFFFFFFFFFFFF from by decide]
  split
  · rfl
  · rename_i hNlt
    exact UInt64.toNat_inj.mp (by
      have hNotLt : ¬ (gPnl M0 qty p1).toNat < (0xFFFFFFFFFFFFFFFF : UInt64).toNat :=
        fun hlt => hNlt (UInt64.lt_iff_toNat_lt.mpr hlt)
      rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hPnlLt] at hNotLt ⊢
      omega)

private theorem closeData_of_pre {K : WinnerStoryKeys} {c0 : Chain}
    {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct} {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1) :
    let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    let openFee := gFee qty M0.markPrice M0.tradeFeeBps
    let mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm
    let im0 := gBal qty M0.markPrice M0.imBps M0.minMm
    CloseMode2Data (openedDex { D0 with
        vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal } openFee)
      (gM3 M0 qty p1 c0.slot) (openedHdr { PortfolioHeader.readBytes fW0.data with capital := principal }
        openFee mm0 im0) (PortfolioHeader.readBytes fC0.data)
      (openedLeg M0 K.mktKey SIDE_LONG qty mm0 im0 c0.slot) K.mktKey qty (c0.slot + 1) := by
  dsimp only
  let M0 := Market.readBytes m0.data
  let openFee := gFee qty M0.markPrice M0.tradeFeeBps
  let mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm
  obtain ⟨hWinUp, hWinEq⟩ := winGain_openedLong (M0 := M0) (mktKey := K.mktKey) (qty := qty) (mm0 := mm0)
    (im0 := gBal qty M0.markPrice M0.imBps M0.minMm) (slot0 := c0.slot) (p1 := p1) (fee0 := openFee)
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1
  have hFee0Nat : openFee.toNat = tradeFeeNat qty M0.markPrice M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hMm0Nat : mm0.toNat = balMarginNat qty M0.markPrice M0.mmBps M0.minMm :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.mmFit)
  have hCapSub1 : (principal - openFee).toNat = principal.toNat - openFee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFee0Nat.symm ▸ pre.openOk.capLGeFee))
  have hCapSub2 : (principal - openFee - mm0).toNat = principal.toNat - openFee.toNat - mm0.toNat :=
    (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (hCapSub1 ▸ hFee0Nat ▸ hMm0Nat ▸ pre.openOk.mmLeCapL))).trans (by rw [hCapSub1])
  have hPnlNat : (gPnl M0 qty p1).toNat =
      qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hAct := (u64_add_toNat_noWrap (a := M0.activeLegs) (b := 2) pre.openOk.actFit) ▸
    (by omega : 1 ≤ M0.activeLegs.toNat + 2)
  exact
    { active := pre.openOk.active, fresh := by simp [UInt64.sub_self, UInt64.zero_le], noFund := pre.openOk.noFund
      zeroPool := ⟨pre.mktUnfunded.1, pre.mktUnfunded.2.1⟩, balLong := ⟨rfl, rfl⟩, qtyPos := pre.openOk.qtyPos
      actGe1 := hAct, sellerLeg := ⟨show (1 : UInt8) ≠ 0 from by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      sellerCapFit := by
        change (principal - openFee - mm0).toNat + mm0.toNat < 2 ^ 64
        rw [hCapSub2, hFee0Nat, hMm0Nat]
        have hP : principal.toNat < 2 ^ 64 := Nat.lt_of_lt_of_eq (UInt64.toNat_lt_size principal) (by decide)
        have hLe : balMarginNat qty M0.markPrice M0.mmBps M0.minMm ≤
            principal.toNat - tradeFeeNat qty M0.markPrice M0.tradeFeeBps := pre.openOk.mmLeCapL
        omega
      winUp := hWinUp, winPnlPos := hWinEq.symm ▸ hPnlNat.symm ▸ pre.exactPnl.1
      winPos := hWinEq ▸ pre.mktUnfunded.2.2.1 ▸ (UInt64.zero_add _).symm ▸ hPnlNat.symm ▸ pre.exactPnl.1
      buyer0 := ⟨pre.closeBuyer.1, pre.closeBuyer.2.1, pre.closeBuyer.2.2.1⟩
      notFit := Nat.lt_of_le_of_lt pre.oracleClamp.2.2 (by decide), feeFit := pre.closeBuyer.2.2.2.1
      capCGeFee := pre.closeBuyer.2.2.2.2.1, totCapGeFee := pre.closeBuyer.2.2.2.2.2.1
      rewFit := pre.closeBuyer.2.2.2.2.2.2.1, totRewFit := pre.closeBuyer.2.2.2.2.2.2.2.1
      mmFit := pre.closeBuyer.2.2.2.2.2.2.2.2.1, imFit := pre.closeBuyer.2.2.2.2.2.2.2.2.2.1
      mmLeCapC := pre.closeBuyer.2.2.2.2.2.2.2.2.2.2.1, imLeCapC := pre.closeBuyer.2.2.2.2.2.2.2.2.2.2.2 }

abbrev StageAGeneralPost (K : WinnerStoryKeys) (c0 cClose : Chain)
    (d0 m0 fW0 fS0 tokW0 mnt0 vlt0 d4 m4 fW4 fS2 tokW1 vlt1 : ChainAcct) (principal qty p1 : UInt64) : Prop :=
  let D0 := Dex.readBytes d0.data
  let M0 := Market.readBytes m0.data
  let openFee := gFee qty M0.markPrice M0.tradeFeeBps
  let mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm
  let im0 := gBal qty M0.markPrice M0.imBps M0.minMm
  let M3 := gM3 M0 qty p1 c0.slot
  ChainDataBounded cClose ∧ cClose.accts K.dexKey = some d4 ∧ cClose.accts K.mktKey = some m4 ∧
  cClose.accts K.pflWKey = some fW4 ∧ cClose.accts K.pflSKey = some fS2 ∧ cClose.accts K.tokWKey = some tokW1 ∧
  cClose.accts K.mintKey = some mnt0 ∧ cClose.accts K.vaultKey = some vlt1 ∧ d4.owner = K.pid ∧ m4.owner = K.pid ∧
  fW4.owner = K.pid ∧ fS2.owner = K.pid ∧ tokW1.owner = tokW0.owner ∧ vlt1.owner = vlt0.owner ∧
  d4.data.size = Dex.size.toNat ∧ m4.data.size = Market.size.toNat ∧ fW4.data.size = portfolioLayout.totalSize.toNat ∧
  fS2.data.size = portfolioLayout.totalSize.toNat ∧ tokW1.data.size = tokW0.data.size ∧
  vlt1.data.size = vlt0.data.size ∧ Dex.readBytes d4.data = closedDex (openedDex
    { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
    openFee) (gFee qty p1 M0.tradeFeeBps) ∧
  Market.readBytes m4.data =
    { M3 with totalPosPnl := gPnl M0 qty p1, rewardAccrued := M3.rewardAccrued + gFee qty p1 M0.tradeFeeBps } ∧
  PortfolioHeader.readBytes fW4.data = { PortfolioHeader.readBytes fW0.data with
    capital := principal - openFee, totalLockedMm := 0, totalMm := 0, totalIm := 0 } ∧
  portfolioLayout.readSlotBytes fW4.data 0 =
    closedSellerLeg (openedLeg M0 K.mktKey SIDE_LONG qty mm0 im0 c0.slot) M3 (c0.slot + 1) ∧
  (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW4.data j = zeroLeg) ∧
  PortfolioHeader.readBytes fS2.data = openedHdr (PortfolioHeader.readBytes fS0.data) openFee mm0 im0 ∧
  portfolioLayout.readSlotBytes fS2.data 0 = openedLeg M0 K.mktKey SIDE_SHORT qty mm0 im0 c0.slot ∧
  tokW1.splAmount = tokW0.splAmount - principal ∧ vlt1.splAmount = vlt0.splAmount + principal ∧
  (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead tokW1.data off = byteArrayRead tokW0.data off) ∧
  (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead vlt1.data off = byteArrayRead vlt0.data off)

private abbrev fi (n : Nat) (h : n < 13 := by decide) : Fin 13 := ⟨n, h⟩

theorem winner_general_stageA
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 : Chain} {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct} {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (sigS : allowedSigners K.ownerSKey ∧ ¬ isOffCurve K.ownerSKey)
    (sigC : allowedSigners K.ownerCKey ∧ ¬ isOffCurve K.ownerCKey)
    (sigO : allowedSigners K.oracleKey ∧ ¬ isOffCurve K.oracleKey) :
    ∃ cClose d4 m4 fW4 fS2 tokW1 vlt1,
      StageATrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        principal qty (Market.readBytes m0.data).markPrice p1 c0 cClose ∧
      StageAGeneralPost K c0 cClose d0 m0 fW0 fS0 tokW0 mnt0 vlt0 d4 m4 fW4 fS2 tokW1 vlt1 principal qty p1 := by
  let M0 := Market.readBytes m0.data
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne pre.distinct (i := i) (j := j) hi hj hne
  have nd (l : List (Fin 13)) (h : l.Nodup := by decide) := nodup_of_map pre.distinct (idxs := l) h
  let mDep := depositMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
  have hB1 := agaveTxBounds_of_chainDataBounded c0 mDep [K.ownerWKey] (depositIx principal) pre.cdb0
    (by simp [mDep, depositMetas, MAX_TX_ACCOUNTS]) (by simp [depositIx_size, PACKET_DATA_SIZE])
  obtain ⟨t1, hDisp1, hSt1, hFr1, d1, fW1, tokW1, vlt1, hd1, hfW1, htok1, hvlt1, od1, ofW1, otok1, ovlt1,
      sd1, sfW1, stok1, svlt1, rD1, rHW1, rLW1, aTok1, aVlt1, bTok1, bVlt1⟩ :=
    op6_depositCollateral_constructive c0 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
      K.tokProgKey d0 fW0 tokW0 mnt0 vlt0 principal hB1 (nd [fi 0, fi 3, fi 4, fi 9, fi 10, fi 11, fi 12])
      pre.hd pre.hfW pre.htokW pre.hmnt pre.hvlt ⟨pre.owner.1, pre.owner.2.2.1⟩ ⟨pre.size.1, pre.size.2.2.1⟩
      ⟨pre.magic.1, pre.magic.2.2.1⟩ pre.linked.2.2.1 pre.depFits.1 pre.depFits.2
      (pre.winStartCap0 ▸ UInt64.toNat_zero ▸ Nat.zero_add _ ▸ UInt64.toNat_lt_size principal) pre.depSpl
  let c1 := commitTx c0 mDep [K.ownerWKey] t1
  have hc1 := cdb_update4 pre.cdb0 pre.hd pre.hfW pre.htokW pre.hvlt hd1 hfW1 htok1 hvlt1 sd1 sfW1 stok1 svlt1 hFr1
  have hSlot1 : c1.slot = c0.slot := commitTx_slot _ _ _ _
  have rHW1' := rHW1.trans (by rw [pre.winStartCap0, UInt64.zero_add])
  have hm1 := (hFr1 K.mktKey (kn 1 0) (kn 1 3) (kn 1 9) (kn 1 11)).trans pre.hm
  have hfS1 := (hFr1 K.pflSKey (kn 5 0) (kn 5 3) (kn 5 9) (kn 5 11)).trans pre.hfS
  let mOpen := tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey
  have hB2 := agaveTxBounds_of_chainDataBounded c1 mOpen [K.ownerWKey, K.ownerSKey] (tradeIx 0 qty M0.markPrice)
    hc1 (by simp [mOpen, tradeMetas, MAX_TX_ACCOUNTS]) (by simp [tradeIx_size, PACKET_DATA_SIZE])
  obtain ⟨t2, hDisp2, hSt2, hFr2, d2, m2, fW2, fS2, hd2, hm2, hfW2, hfS2, od2, om2, ofW2, ofS2,
      sd2, sm2, sfW2, sfS2, rD2, rM2, rHW2, rHS2, rLW2, rLS2, roW2, _⟩ :=
    op11_trade_open_constructive c1 K.pid K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey d1 m0 fW1
      fS0 qty hB2 (nd [fi 0, fi 1, fi 3, fi 4, fi 5, fi 6]) hd1 hm1 hfW1 hfS1
      ⟨od1, pre.owner.2.1, ofW1, pre.owner.2.2.2.1⟩ ⟨sd1.trans pre.size.1, pre.size.2.1, sfW1.trans pre.size.2.2.1,
        pre.size.2.2.2.1⟩ ⟨(congrArg Dex.magic rD1).trans pre.magic.1, pre.magic.2.1,
        (congrArg PortfolioHeader.magic rHW1').trans pre.magic.2.2.1, pre.magic.2.2.2.1⟩
      ⟨pre.linked.1, (congrArg PortfolioHeader.dex rHW1').trans pre.linked.2.2.1, pre.linked.2.2.2.2.1,
        (congrArg PortfolioHeader.owner rHW1').trans pre.linked.2.2.2.1, pre.linked.2.2.2.2.2.1⟩
      (UInt64.le_trans (UInt64.le_of_lt pre.pxBounds.1) pre.pxBounds.2)
      (fun j hj => (rLW1 j hj).trans (pre.flatW j hj)) pre.flatS (rD1 ▸ rHW1' ▸ hSlot1 ▸ pre.openOk)
  let c2 := commitTx c1 mOpen [K.ownerWKey, K.ownerSKey] t2
  have hc2 := cdb_update4 hc1 hd1 hm1 hfW1 hfS1 hd2 hm2 hfW2 hfS2 sd2 sm2 sfW2 sfS2 hFr2
  let c2t : Chain := { c2 with slot := c0.slot + 1 }
  have hSlotLe : c2.slot ≤ c2t.slot := ((commitTx_slot _ _ _ _).trans hSlot1).symm ▸
    UInt64.le_iff_toNat_le.mpr ((u64_add_toNat_noWrap (a := c0.slot) (b := 1) pre.slotLt).symm ▸ Nat.le_succ _)
  let mOra := updateOracleMetas K.mktKey K.oracleKey
  have hB3 := agaveTxBounds_of_chainDataBounded c2t mOra [K.oracleKey] (updateOracleIx p1) (cdb_tick hc2)
    (by simp [mOra, updateOracleMetas, MAX_TX_ACCOUNTS]) (by simp [updateOracleIx_size, PACKET_DATA_SIZE])
  have hSlotGt3 : (Market.readBytes m2.data).lastOracleSlot < c2t.slot := rM2 ▸ pre.mktUnfunded.2.2.2.2.symm ▸
    UInt64.lt_iff_toNat_lt.mpr ((u64_add_toNat_noWrap (a := c0.slot) (b := 1) pre.slotLt).symm ▸ Nat.lt_succ_self _)
  obtain ⟨t3, hDisp3, hSt3, ⟨m3, hm3, om3, sm3, rM3⟩, hFr3⟩ :=
    op4_updateOracle_up_constructive c2t K.pid K.mktKey K.oracleKey m2 p1 hB3 (kn 1 2) hm2 om2
      (sm2.trans pre.size.2.1) ((congrArg Market.magic rM2).trans pre.magic.2.1)
      ((congrArg Market.status rM2).trans pre.openOk.active) ((congrArg Market.oracleAuth rM2).trans pre.linked.2.1)
      hSlotGt3 (rM2 ▸ pre.pxBounds.1) pre.pxBounds.2
      ⟨rM2 ▸ pre.openOk.qtyPos, (congrArg Market.oiLong rM2).trans (congrArg Market.rawBasisLong rM2).symm⟩
      ⟨rM2 ▸ pre.openOk.qtyPos, (congrArg Market.oiShort rM2).trans (congrArg Market.rawBasisShort rM2).symm⟩
      ((congrArg Market.fundingCfg rM2).trans pre.openOk.noFund) (rM2 ▸ ⟨pre.oracleClamp.1, pre.oracleClamp.2.1⟩)
      (by
        rw [rM2]
        simpa [openedMkt] using pre.oracleClamp.2.2) (rM2 ▸ pre.oracleK)
  let c3 := commitTx c2t mOra [K.oracleKey] t3
  have hc3 := cdb_update1 (cdb_tick hc2) hm2 hm3 sm3 hFr3
  have hSlot3 : c3.slot = c0.slot + 1 := commitTx_slot _ _ _ _
  have rD2' := rD2.trans (congrArg (fun d => openedDex d _) rD1)
  have rM3' : Market.readBytes m3.data = gM3 M0 qty p1 c0.slot := rM3.trans (rM2 ▸ rfl)
  have rHW2' := rHW2.trans (congrArg (fun h => openedHdr h _ _ _) rHW1')
  have rLW2' := rLW2.trans (congrArg (openedLeg _ _ _ _ _ _) hSlot1)
  have hd3 := (hFr3 K.dexKey (kn 0 1)).trans hd2
  have hfW3 := (hFr3 K.pflWKey (kn 3 1)).trans hfW2
  have hfC3 := (hFr3 K.pflCKey (kn 7 1)).trans ((hFr2 K.pflCKey (kn 7 0) (kn 7 1) (kn 7 3) (kn 7 5)).trans
    ((hFr1 K.pflCKey (kn 7 0) (kn 7 3) (kn 7 9) (kn 7 11)).trans pre.hfC))
  let mCls := tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey
  have hB4 := agaveTxBounds_of_chainDataBounded c3 mCls [K.ownerWKey, K.ownerCKey]
    (tradeIx 2 qty (Market.readBytes m3.data).markPrice) hc3
    (by simp [mCls, tradeMetas, MAX_TX_ACCOUNTS]) (by simp [tradeIx_size, PACKET_DATA_SIZE])
  obtain ⟨t4, hDisp4, hSt4, hFr4, d4, m4, fW4, fC4, hd4, hm4, hfW4, hfC4, od4, om4, ofW4, _,
      sd4, sm4, sfW4, sfC4, rD4, rM4, rHW4, _, rLW4, _, roW4, _⟩ :=
    op11_trade_close_long_handoff_constructive c3 K.pid K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey
      K.ownerCKey d2 m3 fW2 fC0 qty hB4 (nd [fi 0, fi 1, fi 3, fi 4, fi 7, fi 8]) hd3 hm3 hfW3 hfC3
      ⟨od2, om3, ofW2, pre.owner.2.2.2.2⟩ ⟨sd2.trans (sd1.trans pre.size.1), sm3.trans (sm2.trans pre.size.2.1),
        sfW2.trans (sfW1.trans pre.size.2.2.1), pre.size.2.2.2.2⟩
      ⟨(congrArg Dex.magic rD2').trans pre.magic.1, (congrArg Market.magic rM3').trans pre.magic.2.1,
        (congrArg PortfolioHeader.magic rHW2').trans pre.magic.2.2.1, pre.magic.2.2.2.2⟩
      ⟨(congrArg Market.dex rM3').trans pre.linked.1, (congrArg PortfolioHeader.dex rHW2').trans pre.linked.2.2.1,
        pre.linked.2.2.2.2.2.2.1, (congrArg PortfolioHeader.owner rHW2').trans pre.linked.2.2.2.1,
        pre.linked.2.2.2.2.2.2.2⟩
      (rM3' ▸ pre.pxBounds.2) roW2 pre.flatC (rD2' ▸ rM3' ▸ rHW2' ▸ rLW2' ▸ hSlot3 ▸ closeData_of_pre pre)
  have hWinEq := (winGain_openedLong (M0 := M0) (mktKey := K.mktKey) (qty := qty)
    (mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm) (im0 := gBal qty M0.markPrice M0.imBps M0.minMm)
    (slot0 := c0.slot) (p1 := p1) (fee0 := gFee qty M0.markPrice M0.tradeFeeBps)
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1).2
  have hM3Px : (Market.readBytes m3.data).markPrice = p1 := congrArg Market.markPrice rM3'
  have fr234 (k : Pubkey) (h0 : k ≠ K.dexKey) (h1 : k ≠ K.mktKey) (h3 : k ≠ K.pflWKey) (h5 : k ≠ K.pflSKey)
      (h7 : k ≠ K.pflCKey) := (hFr4 k h0 h1 h3 h7).trans ((hFr3 k h1).trans (hFr2 k h0 h1 h3 h5))
  refine ⟨_, d4, m4, fW4, fS2, tokW1, vlt1, ⟨c3, ⟨c1, c2, c2t,
      ⟨hSt1 _ _ _ _ _ sigW, hB1, by simp [depositIx_size], depositIx_op principal, ⟨t1, hDisp1, rfl⟩⟩,
      ⟨hSt2 _ _ _ _ _ sigW sigS, hB2, by simp [tradeIx_size], tradeIx_op 0 qty _, ⟨t2, hDisp2, rfl⟩⟩,
      ⟨.tick hSlotLe rfl, hSlotLe, rfl⟩,
      ⟨hSt3 _ _ _ _ _ sigO, hB3, by simp [updateOracleIx_size], updateOracleIx_op p1, ⟨t3, hDisp3, rfl⟩⟩⟩,
      ⟨hSt4 _ _ _ _ _ sigW sigC, hM3Px ▸ hB4, by simp [tradeIx_size], tradeIx_op 2 qty p1, ⟨t4, hM3Px ▸ hDisp4, rfl⟩⟩⟩,
    cdb_update4 hc3 hd3 hm3 hfW3 hfC3 hd4 hm4 hfW4 hfC4 sd4 sm4 sfW4 sfC4 hFr4, hd4, hm4, hfW4,
    (hFr4 K.pflSKey (kn 5 0) (kn 5 1) (kn 5 3) (kn 5 7)).trans ((hFr3 K.pflSKey (kn 5 1)).trans hfS2),
    (fr234 K.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (kn 9 5) (kn 9 7)).trans htok1,
    (fr234 K.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (kn 10 5) (kn 10 7)).trans
      ((hFr1 K.mintKey (kn 10 0) (kn 10 3) (kn 10 9) (kn 10 11)).trans pre.hmnt),
    (fr234 K.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (kn 11 5) (kn 11 7)).trans hvlt1,
    od4, om4, ofW4, ofS2, otok1, ovlt1, sd4.trans (sd2.trans (sd1.trans pre.size.1)),
    sm4.trans (sm3.trans (sm2.trans pre.size.2.1)), sfW4.trans (sfW2.trans (sfW1.trans pre.size.2.2.1)),
    sfS2.trans pre.size.2.2.2.1, stok1, svlt1, rD4.trans (rD2' ▸ rM3' ▸ rfl), by
      rw [rM4, rM3', rLW2']
      unfold closedMkt
      rw [show (gM3 M0 qty p1 c0.slot).markPrice = p1 from rfl,
        show (gM3 M0 qty p1 c0.slot).tradeFeeBps = M0.tradeFeeBps from rfl,
        hWinEq, show (gM3 M0 qty p1 c0.slot).totalPosPnl = 0 from pre.mktUnfunded.2.2.1, UInt64.zero_add],
    rHW4.trans (rHW2' ▸ rLW2' ▸ congrArg (fun c => { PortfolioHeader.readBytes fW0.data with
      capital := c, totalLockedMm := 0, totalMm := 0, totalIm := 0 }) (UInt64.sub_add_cancel _ _)),
    rLW4.trans (rM3' ▸ rLW2' ▸ hSlot3 ▸ rfl), roW4, rHS2, rLS2.trans (hSlot1 ▸ rfl), aTok1, aVlt1, bTok1, bVlt1⟩

end Percolator.Verify.AbstractWinnerPayoutGeneralStageA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutGeneralStageA."
