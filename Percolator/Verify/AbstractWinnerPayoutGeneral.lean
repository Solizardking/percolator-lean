import Percolator.Verify.AbstractWinnerPayoutGeneralRealize
import Percolator.Verify.AbstractWinnerPayoutSteps
import LeanSVM.Verify.Hygiene

/-!
End-to-end universally quantified 7-transaction compiled `Core.dispatch` winner payout theorems
over `WinnerStoryPre` (`winner_open_close_realise_withdraw_exact_trace` and its `AT` corollary
`winner_open_close_realise_withdraw_exact_payout`).
-/

namespace Percolator.Verify.AbstractWinnerPayoutGeneral

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedGeneralLiveness TypedLiqMultiLegCover TypedLiqMultiLegFinal TypedOutageExit
open TypedWindDownAndLiveness TypedWindDownLosingLeg TypedWindDownTrace TypedLiveWinnerRealize
open TypedLiveWinnerSeq TypedTradeChainHelpers TypedTradeOpenCore TypedTradeCloseStep
open TypedWinnerPayoutSetup TypedExactTrace AbstractWinnerPayoutData AbstractWinnerPayoutSteps
open AbstractWinnerPayoutGeneralStageA AbstractWinnerPayoutGeneralRealize

/-- Shared post-close, post-realize, and post-withdraw readback postcondition over `WinnerStoryPre`. -/
abbrev WinnerPayoutGeneralPost (K : WinnerStoryKeys) (m0 tokW0 vlt0 : ChainAcct)
    (principal qty p1 : UInt64) (cClose cRealized cFinal : Chain)
    (m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal : ChainAcct) : Prop :=
  let M0 := Market.readBytes m0.data
  let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
  let deltaK := (p1 - M0.markPrice) * K_SCALE
  let realisedPnL := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
  let payout := (principal - openFee) + realisedPnL
  cClose.accts K.mktKey = some m4 ∧ cClose.accts K.pflWKey = some fW4 ∧
  (Market.readBytes m4.data).status = STATUS_ACTIVE ∧
  (Market.readBytes m4.data).realizedPool = 0 ∧ (Market.readBytes m4.data).maxFrontBps = 0 ∧
  (Market.readBytes m4.data).totalPosPnl = realisedPnL ∧
  (PortfolioHeader.readBytes fW4.data).capital = principal - openFee ∧
  (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
  (portfolioLayout.readSlotBytes fW4.data 0).posPnl = realisedPnL ∧
  cRealized.accts K.mktKey = some m6 ∧ cRealized.accts K.pflWKey = some fW6 ∧
  (Market.readBytes m6.data).status = STATUS_ACTIVE ∧
  (Market.readBytes m6.data).realizedPool = 0 ∧ (Market.readBytes m6.data).totalPosPnl = 0 ∧
  (PortfolioHeader.readBytes fW6.data).capital = payout ∧ portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
  cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
  cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
  0 < realisedPnL.toNat ∧ payout.toNat + openFee.toNat = principal.toNat + realisedPnL.toNat ∧
  (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
  tokWFinal.splAmount = (tokW0.splAmount - principal) + payout ∧
  tokWFinal.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + realisedPnL.toNat ∧
  vltFinal.splAmount = (vlt0.splAmount + principal) - payout

/-- Universally quantified end-to-end 7-transaction compiled `Core.dispatch` user-story theorem
retaining exact `WinnerPayoutExactTrace` and exact SPL Token payout `payout = principal + realisedPnL - openFee`. -/
theorem winner_open_close_realise_withdraw_exact_trace
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 : Chain} {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct}
    {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (sigS : allowedSigners K.ownerSKey ∧ ¬ isOffCurve K.ownerSKey)
    (sigC : allowedSigners K.ownerCKey ∧ ¬ isOffCurve K.ownerCKey)
    (sigO : allowedSigners K.oracleKey ∧ ¬ isOffCurve K.oracleKey) :
    let M0 := Market.readBytes m0.data
    let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let realisedPnL := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
    let payout := (principal - openFee) + realisedPnL
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      WinnerPayoutExactTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        principal qty M0.markPrice p1 payout c0 cClose cRealized cFinal ∧
      WinnerPayoutGeneralPost K m0 tokW0 vlt0 principal qty p1 cClose cRealized cFinal
        m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal := by
  dsimp only
  let D0 := Dex.readBytes d0.data
  let M0 := Market.readBytes m0.data
  let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
  let closeFee := UInt64.ofNat (tradeFeeNat qty p1 M0.tradeFeeBps)
  let deltaK := (p1 - M0.markPrice) * K_SCALE
  let pnl := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
  let payout := (principal - openFee) + pnl
  have hPnlNat : pnl.toNat = qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hOpenFeeNat : openFee.toNat = tradeFeeNat qty M0.markPrice M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hCloseFeeNat : closeFee.toNat = tradeFeeNat qty p1 M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.closeBuyer.2.2.2.1)
  have hCapSub : (principal - openFee).toNat = principal.toNat - openFee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capLGeFee))
  have hPayoutNat : payout.toNat = principal.toNat - openFee.toNat + pnl.toNat :=
    (u64_add_toNat_noWrap (hCapSub ▸ hOpenFeeNat ▸ hPnlNat ▸ pre.payoutFits.2.1)).trans
      (congrArg (· + pnl.toNat) hCapSub)
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne pre.distinct (i := i) (j := j) hi hj hne
  obtain ⟨c4, d4, m4, fW4, fS2, tokW1, vlt1, hTrA, hc4, hd4, hm4, hfW4, hfS4, htok4, hmnt4, hvlt4,
      od4, om4, ofW4, ofS2, otok1, ovlt1, sd4, sm4, sfW4, sfS2, stok1, svlt1,
      rD4, rM4, rHW4, rLW4, roW4, rHS2, rLS2, aTok1, aVlt1, bTok1, bVlt1⟩ :=
    winner_general_stageA K pre sigW sigS sigC sigO
  have hWinEq := (winGain_openedLong (M0 := M0) (mktKey := K.mktKey) (qty := qty)
    (mm0 := gBal qty M0.markPrice M0.mmBps M0.minMm) (im0 := gBal qty M0.markPrice M0.imBps M0.minMm)
    (slot0 := c0.slot) (p1 := p1) (fee0 := openFee)
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1).2
  have hLW4Pos : (portfolioLayout.readSlotBytes fW4.data 0).posPnl = pnl := by
    rw [rLW4]
    dsimp only [closedSellerLeg]
    rw [hWinEq]
    exact UInt64.zero_add _
  obtain ⟨hRecS, hLossS, hBurnS, hFunded5, hPayFits5, hD6Cap, hD6Vb, hD6Mag, hD6Mint, hD6Vlt,
      hD6Dec, hD6Bump, _, hM6R0, hM6Tot0⟩ := stageB_obligations pre rHS2 rLS2
  have hLosers : SolventLosersReady K.pid K.dexKey K.mktKey c4 (Dex.readBytes d4.data) (Market.readBytes m4.data)
      [(K.pflSKey, 0)] (solventD (Dex.readBytes d4.data) (PortfolioHeader.readBytes fS2.data)
        (portfolioLayout.readSlotBytes fS2.data 0) (Market.readBytes m4.data))
      (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
        (Market.readBytes m4.data)) :=
    .cons (kn 5 0) (kn 5 1) (by simp) hfS4 ofS2 sfS2 (rD4 ▸ rM4 ▸ hRecS) (rM4 ▸ hLossS) (rM4 ▸ hBurnS) (.nil _ _)
  obtain ⟨c6, d6, m6, fW6, hSeqB, hc6, _, hd6, hm6, hfW6, od6, _, ofW6, sd6, _, sfW6,
      rD6, rM6, hM6Act6, rHW6, rLW6, roW6, hFr6⟩ :=
    permissionless_live_realize_flat_winner_exact_seq (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) (idxW := 0)
      ⟨kn 0 1, kn 3 0, kn 3 1, fun h => kn 3 5 (by decide) (by decide) (by decide) (List.mem_singleton.mp h),
        hLosers, hc4, hd4, hm4, hfW4,
        ⟨od4, om4, ofW4⟩, ⟨sd4, sm4, sfW4⟩,
        ⟨(congrArg Dex.magic rD4).trans pre.magic.1, (congrArg Market.magic rM4).trans pre.magic.2.1,
          (congrArg PortfolioHeader.magic rHW4).trans pre.magic.2.2.1⟩,
        ⟨(congrArg Market.dex rM4).trans pre.linked.1, (congrArg PortfolioHeader.dex rHW4).trans pre.linked.2.2.1⟩,
        (congrArg Market.status rM4).trans pre.openOk.active, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
        by
          rw [UInt64.toNat_zero, rLW4, rM4]
          dsimp only [closedSellerLeg, openedLeg, gM3, openedMkt]
          exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by rw [rM4]
           exact hFunded5,
        by rw [UInt64.toNat_zero, hLW4Pos, rD4, rM4, rHW4]
           exact hPayFits5⟩
  cases hSeqB with
  | cons hStep5 hTail5 =>
    cases hTail5 with
    | cons hStep6 hNil6 =>
      cases hNil6
      rename_i c5
      have hHW6Eq : PortfolioHeader.readBytes fW6.data = { PortfolioHeader.readBytes fW0.data with
          capital := payout, totalLockedMm := 0, totalMm := 0, totalIm := 0 } := by
        rw [rHW6, rHW4, UInt64.toNat_zero, hLW4Pos]
      let D4r := closedDex (openedDex { D0 with
          vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal } openFee) closeFee
      let M4r := { gM3 M0 qty p1 c0.slot with
        totalPosPnl := pnl, rewardAccrued := (gM3 M0 qty p1 c0.slot).rewardAccrued + closeFee }
      have hD6Eq : Dex.readBytes d6.data = realizeD
          (solventD D4r (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4r)
          (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4r) pnl := by
        rw [rD6, UInt64.toNat_zero, hLW4Pos, rD4, rM4]
      have hM6Eq : Market.readBytes m6.data = realizeM
          (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0) M4r) pnl := by
        rw [rM6, UInt64.toNat_zero, hLW4Pos, rM4]
      have hFlat6 : ∀ j, j < 8 → portfolioLayout.readSlotBytes fW6.data j = zeroLeg := fun j hj => by
        by_cases h0 : j = 0
        · rw [h0, ← UInt64.toNat_zero, rLW6]
        · exact (roW6 j hj h0).trans (roW4 j hj h0)
      have hTok1Bal : tokW1.splAmount.toNat = tokW0.splAmount.toNat - principal.toNat :=
        aTok1 ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr pre.depSpl.srcBal)
      have hVlt1Bal : vlt1.splAmount.toNat = vlt0.splAmount.toNat + principal.toNat :=
        aVlt1 ▸ u64_add_toNat_noWrap pre.depSpl.vaultNoOv
      have hFr6Mem (i : Nat) (hi : i < 13) (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3) (h5 : i ≠ 5) :=
        hFr6 (([K.dexKey, K.mktKey, K.oracleKey, K.pflWKey, K.ownerWKey, K.pflSKey, K.ownerSKey,
          K.pflCKey, K.ownerCKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])[i]'hi)
          (kn i 0 hi (by decide) h0) (kn i 1 hi (by decide) h1) (kn i 3 hi (by decide) h3)
          (fun h => kn i 5 hi (by decide) h5 (List.mem_singleton.mp h))
      have hB7 := agaveTxBounds_of_chainDataBounded c6 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey
        K.mintKey K.vaultKey K.tokProgKey) [K.ownerWKey] (withdrawIx payout) hc6
        (by simp [withdrawMetas, MAX_TX_ACCOUNTS]) (by simp [withdrawIx_size, PACKET_DATA_SIZE])
      have hD6TotCapNat : (Dex.readBytes d6.data).totalCapital.toNat =
          D0.totalCapital.toNat + principal.toNat - 2 * openFee.toNat - closeFee.toNat :=
        (congrArg Dex.totalCapital hD6Eq).trans hD6Cap ▸ d4_totCap_toNat pre.depFits.2
          ((u64_add_toNat_noWrap pre.depFits.2).symm ▸ hOpenFeeNat.symm ▸ pre.openOk.totCapGe2Fee)
          (hCloseFeeNat.symm ▸ pre.closeBuyer.2.2.2.2.2.1)
      obtain ⟨t7, hDisp7, hSt7, _, d7, fW7, vlt7, tokW7, hd7, hfW7, hvlt7, htok7,
          _, _, _, _, _, _, _, _, _, _, hCap7, hVlt7Amt, hTok7Amt⟩ :=
        op7_withdraw_constructive c6 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
          K.tokProgKey d6 fW6 tokW1 mnt0 vlt1 (withdrawIx payout) payout hB7
          (nodup_of_map pre.distinct (idxs := [⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩, ⟨9, by simp⟩,
            ⟨10, by simp⟩, ⟨11, by simp⟩, ⟨12, by simp⟩]) (by simp))
          hd6 hfW6 ((hFr6Mem 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans htok4)
          ((hFr6Mem 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmnt4)
          ((hFr6Mem 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hvlt4)
          (withdrawIx_op payout) (by simp [withdrawIx_size]) (withdrawIx_amount payout)
          (hPayoutNat ▸ hOpenFeeNat ▸ hPnlNat ▸ pre.payoutFits.1) ⟨od6, ofW6⟩ ⟨sd6, sfW6⟩
          ⟨(congrArg Dex.magic hD6Eq).trans hD6Mag, (congrArg PortfolioHeader.magic hHW6Eq).trans pre.magic.2.2.1⟩
          ⟨(congrArg PortfolioHeader.dex hHW6Eq).trans pre.linked.2.2.1,
            (congrArg PortfolioHeader.owner hHW6Eq).trans pre.linked.2.2.2.1⟩
          pre.depSpl.tokId ((congrArg Dex.quoteMint hD6Eq).trans hD6Mint) ((congrArg Dex.vaultPda hD6Eq).trans hD6Vlt)
          (fun j hj => Or.inl (by
            change (portfolioLayout.readSlotBytes fW6.data j.toNat).active = 0
            rw [hFlat6 j.toNat hj]
            rfl))
          (by
            change payout.toNat ≤ (PortfolioHeader.readBytes fW6.data).capital.toNat
            exact hHW6Eq ▸ Nat.le_refl _)
          (by
            change ((PortfolioHeader.readBytes fW6.data).capital.toNat - payout.toNat) +
              (PortfolioHeader.readBytes fW6.data).totalLockedMm.toNat < 2 ^ 64
            rw [hHW6Eq]
            change (payout.toNat - payout.toNat) + (0 : UInt64).toNat < 2 ^ 64
            rw [Nat.sub_self, UInt64.toNat_zero]
            decide)
          (by
            change (PortfolioHeader.readBytes fW6.data).totalIm.toNat ≤ _
            exact hHW6Eq ▸ Nat.zero_le _)
          (hD6TotCapNat ▸ hPayoutNat ▸ hOpenFeeNat ▸ hCloseFeeNat ▸ hPnlNat ▸ pre.payoutFits.2.2.1)
          (by
            change payout.toNat ≤ (Dex.readBytes d6.data).vaultBalance.toNat
            rw [(congrArg Dex.vaultBalance hD6Eq).trans hD6Vb, u64_add_toNat_noWrap pre.depFits.1,
              hPayoutNat, hOpenFeeNat, hPnlNat]
            exact pre.payoutFits.2.2.2.1)
          ⟨ovlt1.trans pre.depSpl.splOwn.1, pre.depSpl.splOwn.2.1, otok1.trans pre.depSpl.splOwn.2.2⟩
          ⟨svlt1.trans pre.depSpl.splSz.1, pre.depSpl.splSz.2.1, stok1.trans pre.depSpl.splSz.2.2⟩
          pre.depSpl.mintInit (pre.depSpl.mintDec.trans ((congrArg Dex.decimals hD6Eq).trans hD6Dec).symm)
          ((bVlt1 108 (by decide) (Or.inr (by decide))).trans pre.depSpl.vaultSt)
          ((bTok1 108 (by decide) (Or.inr (by decide))).trans pre.depSpl.srcSt)
          ((byteArrayReadPubkey_congr fun j hj => bVlt1 (0 + j) (by omega) (Or.inl (by omega))).trans
            pre.depSpl.vaultMint)
          ((byteArrayReadPubkey_congr fun j hj => bTok1 (0 + j) (by omega) (Or.inl (by omega))).trans
            pre.depSpl.srcMint)
          ((byteArrayReadU32_congr fun j hj => bVlt1 (109 + j) (by omega) (Or.inr (by omega))).trans pre.depSpl.vaultNN)
          ((byteArrayReadU32_congr fun j hj => bTok1 (109 + j) (by omega) (Or.inr (by omega))).trans pre.depSpl.srcNN)
          ((byteArrayReadPubkey_congr fun j hj => bVlt1 (32 + j) (by omega) (Or.inl (by omega))).trans
            pre.vltPda.2.2.1)
          (hVlt1Bal ▸ hPayoutNat ▸ hOpenFeeNat ▸ hPnlNat ▸ pre.payoutFits.2.2.2.2.1)
          (hTok1Bal ▸ hPayoutNat ▸ hOpenFeeNat ▸ hPnlNat ▸ pre.payoutFits.2.2.2.2.2)
          (by
            change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d6.data).vaultBump) _ = _
            rw [(congrArg Dex.vaultBump hD6Eq).trans hD6Bump]
            exact pre.vltPda.1)
          pre.vltPda.2.1 (fun hTag => by
            rw [byteArrayReadU32_congr fun j hj => bVlt1 (72 + j) (by omega) (Or.inr (by omega))] at hTag
            rw [byteArrayReadPubkey_congr fun j hj => bVlt1 (76 + j) (by omega) (Or.inr (by omega))]
            exact pre.vltPda.2.2.2 hTag)
      have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
            K.tokProgKey) [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral c6 _ :=
        ⟨hSt7 _ _ _ _ _ sigW, hB7, by simp [withdrawIx_size], withdrawIx_op payout, ⟨t7, hDisp7, rfl⟩⟩
      have hFeeLe : openFee.toNat ≤ principal.toNat := hOpenFeeNat.symm ▸ pre.openOk.capLGeFee
      have hNetSpl : tokW7.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + pnl.toNat := by
        rw [hTok7Amt, u64_add_toNat_noWrap (hTok1Bal ▸ hPayoutNat ▸ hOpenFeeNat ▸ hPnlNat ▸ pre.payoutFits.2.2.2.2.2),
          hTok1Bal, hPayoutNat]
        have hPriLe := pre.depSpl.srcBal
        omega
      refine ⟨c4, c6, _, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, ⟨hTrA, c5, hStep5, hStep6, hStep7⟩,
        hm4, hfW4, (congrArg Market.status rM4).trans pre.openOk.active,
        (congrArg Market.realizedPool rM4).trans pre.mktUnfunded.1,
        (congrArg Market.maxFrontBps rM4).trans pre.mktUnfunded.2.1, congrArg Market.totalPosPnl rM4,
        congrArg PortfolioHeader.capital rHW4, congrArg Leg.side rLW4, hLW4Pos, hm6, hfW6, hM6Act6,
        (congrArg Market.realizedPool hM6Eq).trans hM6R0, (congrArg Market.totalPosPnl hM6Eq).trans hM6Tot0,
        congrArg PortfolioHeader.capital hHW6Eq, UInt64.toNat_zero ▸ rLW6, hd7, hfW7, htok7, hvlt7,
        hPnlNat.symm ▸ pre.exactPnl.1, by change payout.toNat + openFee.toNat = principal.toNat + pnl.toNat
                                          rw [hPayoutNat]
                                          omega,
        (hCap7.trans (congrArg (fun h : PortfolioHeader => h.capital - payout) hHW6Eq)).trans (UInt64.sub_self _),
        hTok7Amt.trans (congrArg (· + payout) aTok1), hNetSpl, hVlt7Amt.trans (congrArg (· - payout) aVlt1)⟩

/-- `AT` corollary of `winner_open_close_realise_withdraw_exact_trace` preserving the exact
original headline signature. -/
theorem winner_open_close_realise_withdraw_exact_payout
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 : Chain} {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct}
    {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (sigS : allowedSigners K.ownerSKey ∧ ¬ isOffCurve K.ownerSKey)
    (sigC : allowedSigners K.ownerCKey ∧ ¬ isOffCurve K.ownerCKey)
    (sigO : allowedSigners K.oracleKey ∧ ¬ isOffCurve K.oracleKey) :
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cClose ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cFinal ∧
      WinnerPayoutGeneralPost K m0 tokW0 vlt0 principal qty p1 cClose cRealized cFinal
        m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal := by
  obtain ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, ⟨hTrA, _, h5, h6, h7⟩, rest⟩ :=
    winner_open_close_realise_withdraw_exact_trace (isProgPda := isProgPda)
      (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard) K pre sigW sigS sigC sigO
  have hB := h5.toAT.trans h6.toAT
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTrA.toAT, hB, h7.toAT, hTrA.toAT.trans (hB.trans h7.toAT), rest⟩

#print axioms winner_open_close_realise_withdraw_exact_trace
#print axioms winner_open_close_realise_withdraw_exact_payout

end Percolator.Verify.AbstractWinnerPayoutGeneral

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutGeneral."
