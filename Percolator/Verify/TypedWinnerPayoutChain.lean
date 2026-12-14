import Percolator.Verify.TypedWinnerPayoutWithdraw
import LeanSVM.Verify.Hygiene

/-!
End-to-end 7-transaction compiled `Core.dispatch` user story on `AccountDb` (`ProgramAgaveTrace`):
  1. Op 6 `DepositCollateral` (winner deposits `principal` via SPL Token `TransferChecked` CPI)
  2. Op 11 `Trade (mode = 0)` (winner opens Long vs loser Short at `p0`, paying `openFee`)
  3. `ProgramAgaveStep.tick` + Op 4 `UpdateOracle` (`p0 → p1`, `realizedPool = 0`)
  4. Op 11 `Trade (mode = 2)` (winner closes Long to `SIDE_FLAT` via hand-off, leaving
     **provably deferred** `posPnl = realisedPnL > 0` while `realizedPool = 0, maxFrontBps = 0`)
  5. Op 10 `RefreshLeg` on losing Short (`signers = []`, permissionless) → funds `R_m = realisedPnL`
  6. Op 10 `RefreshLeg` on winner (`signers = []`, permissionless) → `realizeWinnerPnl` takes the
     full-payout branch, turning `posPnl` into `capital = principal + realisedPnL - openFee` on
     `STATUS_ACTIVE` and freeing slot 0 to `zeroLeg`
  7. Op 7 `WithdrawCollateral` (PDA-signed SPL Token `TransferChecked` CPI) → pays exact
     `payout = principal + realisedPnL - openFee` back into winner's SPL token account!
-/

namespace Percolator.Verify.TypedWinnerPayoutChain

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownLosingLeg Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerSeq Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutStage1
open Percolator.Verify.TypedWinnerPayoutMid Percolator.Verify.TypedWinnerPayoutRealize
open Percolator.Verify.TypedWinnerPayoutWithdraw Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedWinnerPayoutTrace

/-- Structured end-to-end compiled `Core.dispatch` user-story theorem retaining exact
`WinnerPayoutExactTrace` (all 7 compiled `Core.dispatch` equations, opcodes `6, 11, 4, 11, 10, 10, 7`,
intermediate `commitTx` states, and exact signer lists including `signers = []` for both
permissionless Op 10 steps) and exact SPL Token payout `payout = principal + realisedPnL - fees`. -/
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
      (PortfolioHeader.readBytes fW6.data).capital = payout ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      0 < realisedPnL.toNat ∧
      payout.toNat + openFee.toNat = principal.toNat + realisedPnL.toNat ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = (tokW0.splAmount - principal) + payout ∧
      tokWFinal.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + realisedPnL.toNat ∧
      vltFinal.splAmount = (vlt0.splAmount + principal) - payout := by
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
  have hCapSub : (principal - openFee).toNat = principal.toNat - openFee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capLGeFee))
  have hPayoutNat : payout.toNat = principal.toNat - openFee.toNat + pnl.toNat := by
    have hFit : (principal - openFee).toNat + pnl.toNat < 2 ^ 64 := by
      rw [hCapSub, hOpenFeeNat, hPnlNat]
      exact pre.payoutFits.2.1
    rw [u64_add_toNat_noWrap hFit, hCapSub]
  have hDist := pre.distinct
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDist (i := i) (j := j) hi hj hne
  obtain ⟨c4, d4, m4, fW4, fS2, tokW1, vlt1, hTrA, hc4, _,
      hd4, hm4, hfW4, hfS4, htok4, hmnt4, hvlt4, od4, om4, ofW4, ofS2, otok1, ovlt1,
      sd4, sm4, sfW4, sfS2, stok1, svlt1, rD4, rM4, rHW4, rLW4, roW4, rHS2, rLS2,
      aTok1, aVlt1, bTok1, bVlt1⟩ :=
    winner_deposit_open_oracle_close_exact K pre sigW sigS sigC sigO
  have hWinEq := (winGain_openedLong (M0 := M0) (mktKey := K.mktKey) (qty := qty)
    (mm0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
    (im0 := UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm))
    (slot0 := c0.slot) (p1 := p1) (fee0 := openFee)
    pre.mktUnfunded.2.2.1 pre.pxBounds.1 pre.oracleK.1 pre.oracleK.2.1 pre.exactPnl.2.1).2
  have hLW4Pos : (portfolioLayout.readSlotBytes fW4.data 0).posPnl = pnl := by
    rw [rLW4]
    unfold closedSellerLeg
    dsimp only
    rw [hWinEq]
    exact UInt64.zero_add _
  obtain ⟨hRecS, hLossS, hBurnS, hFunded5, hPayFits5, hD6Cap, hD6Vb, hD6Mag, hD6Mint, hD6Vlt,
      hD6Dec, hD6Bump, _, hM6R0, hM6Tot0⟩ := stageB_obligations pre rHS2 rLS2
  have hLosers : SolventLosersReady K.pid K.dexKey K.mktKey c4 (Dex.readBytes d4.data)
      (Market.readBytes m4.data) [(K.pflSKey, 0)]
      (solventD (Dex.readBytes d4.data) (PortfolioHeader.readBytes fS2.data)
        (portfolioLayout.readSlotBytes fS2.data 0) (Market.readBytes m4.data))
      (solventM (PortfolioHeader.readBytes fS2.data)
        (portfolioLayout.readSlotBytes fS2.data 0) (Market.readBytes m4.data)) :=
    .cons (kn 5 0) (kn 5 1) (by simp) hfS4 ofS2 sfS2
      (rD4 ▸ rM4 ▸ hRecS) (rM4 ▸ hLossS) (rM4 ▸ hBurnS) (.nil _ _)
  obtain ⟨c6, d6, m6, fW6, hSeqB, hc6, _, hd6, hm6, hfW6, od6, _, ofW6, sd6, _, sfW6,
      rD6, rM6, hM6Act6, rHW6, rLW6, roW6, hFr6⟩ :=
    permissionless_live_realize_flat_winner_exact_seq (isOffCurve := isOffCurve)
      (isProgPda := isProgPda) (allowedSigners := allowedSigners)
      (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard) (idxW := 0)
      ⟨kn 0 1, kn 3 0, kn 3 1,
        by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
          exact kn 3 5,
        hLosers, hc4, hd4, hm4, hfW4,
        ⟨od4, om4, ofW4⟩, ⟨sd4, sm4, sfW4⟩,
        ⟨by
            rw [rD4, rM4]
            exact pre.magic.1,
          by
            rw [rM4]
            exact pre.magic.2.1,
          (congrArg PortfolioHeader.magic rHW4).trans pre.magic.2.2.1⟩,
        ⟨by
            rw [rM4]
            exact pre.linked.1,
          (congrArg PortfolioHeader.dex rHW4).trans pre.linked.2.2.1⟩,
        by
          rw [rM4]
          exact pre.openOk.active, by decide,
        fun _ h => absurd h (Nat.not_lt_zero _),
        by
          rw [UInt64.toNat_zero, rLW4, rM4]
          unfold closedSellerLeg solventM waterfallM creditedM
          exact ⟨show (1 : UInt8) ≠ 0 from by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rM4 ▸ hFunded5,
        by
          rw [UInt64.toNat_zero, hLW4Pos, rD4, rM4, rHW4]
          exact hPayFits5⟩
  cases hSeqB with
  | cons hStep5 hTail5 =>
    cases hTail5 with
    | cons hStep6 hNil6 =>
      cases hNil6
      rename_i c5
      have hHW6Eq : PortfolioHeader.readBytes fW6.data =
          { PortfolioHeader.readBytes fW0.data with
            capital := payout, totalLockedMm := 0, totalMm := 0, totalIm := 0 } := by
        rw [rHW6, rHW4, UInt64.toNat_zero, hLW4Pos]
      have hD6Eq : Dex.readBytes d6.data =
          realizeD (solventD (closedDex (openedDex
              { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
              openFee) closeFee) (PortfolioHeader.readBytes fS2.data)
              (portfolioLayout.readSlotBytes fS2.data 0)
              { { openedMkt M0 qty openFee with
                  kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
                  markPrice := p1, lastOracleSlot := c0.slot + 1 } with
                totalPosPnl := pnl
                rewardAccrued := (openedMkt M0 qty openFee).rewardAccrued + closeFee })
            (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
              { { openedMkt M0 qty openFee with
                  kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
                  markPrice := p1, lastOracleSlot := c0.slot + 1 } with
                totalPosPnl := pnl
                rewardAccrued := (openedMkt M0 qty openFee).rewardAccrued + closeFee }) pnl := by
        rw [rD6, UInt64.toNat_zero, hLW4Pos, rD4, rM4]
      have hM6Eq : Market.readBytes m6.data =
          realizeM (solventM (PortfolioHeader.readBytes fS2.data) (portfolioLayout.readSlotBytes fS2.data 0)
              { { openedMkt M0 qty openFee with
                  kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
                  markPrice := p1, lastOracleSlot := c0.slot + 1 } with
                totalPosPnl := pnl
                rewardAccrued := (openedMkt M0 qty openFee).rewardAccrued + closeFee }) pnl := by
        rw [rM6, UInt64.toNat_zero, hLW4Pos, rM4]
      obtain ⟨c7, d7, fW7, tokW7, vlt7, hStep7, hd7, hfW7, htok7, hvlt7, hCap7, hTok7, hNetSpl, hVlt7⟩ :=
        stageC_withdraw_exact_step K pre sigW hc6 hd6 hfW6
          ((hFr6 K.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
            exact kn 9 5)).trans htok4)
          ((hFr6 K.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
            exact kn 10 5)).trans hmnt4)
          ((hFr6 K.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
            exact kn 11 5)).trans hvlt4)
          od6 ofW6 otok1 ovlt1 sd6 sfW6 stok1 svlt1
          ((congrArg Dex.totalCapital hD6Eq).trans hD6Cap)
          ((congrArg Dex.vaultBalance hD6Eq).trans hD6Vb)
          ⟨(congrArg Dex.magic hD6Eq).trans hD6Mag, (congrArg Dex.quoteMint hD6Eq).trans hD6Mint,
            (congrArg Dex.vaultPda hD6Eq).trans hD6Vlt, (congrArg Dex.decimals hD6Eq).trans hD6Dec,
            (congrArg Dex.vaultBump hD6Eq).trans hD6Bump⟩
          hHW6Eq
          (fun j hj => by
            by_cases h0 : j = 0
            · rw [h0, ← UInt64.toNat_zero, rLW6]
            · exact (roW6 j hj h0).trans (roW4 j hj h0))
          aTok1 aVlt1 bTok1 bVlt1
      refine ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
        ⟨hTrA, c5, hStep5, hStep6, hStep7⟩,
        hm4, hfW4, (congrArg Market.status rM4).trans pre.openOk.active,
        (congrArg Market.realizedPool rM4).trans pre.mktUnfunded.1,
        (congrArg Market.maxFrontBps rM4).trans pre.mktUnfunded.2.1,
        congrArg Market.totalPosPnl rM4, congrArg PortfolioHeader.capital rHW4,
        congrArg Leg.side rLW4, hLW4Pos,
        hm6, hfW6, hM6Act6, (congrArg Market.realizedPool hM6Eq).trans hM6R0,
        (congrArg Market.totalPosPnl hM6Eq).trans hM6Tot0, congrArg PortfolioHeader.capital hHW6Eq,
        UInt64.toNat_zero ▸ rLW6, hd7, hfW7, htok7, hvlt7,
        hPnlNat.symm ▸ pre.exactPnl.1,
        by
          have hFeeLe : openFee.toNat ≤ principal.toNat := hOpenFeeNat.symm ▸ pre.openOk.capLGeFee
          change payout.toNat + openFee.toNat = principal.toNat + pnl.toNat
          rw [hPayoutNat]
          omega,
        hCap7, hTok7, hNetSpl, hVlt7⟩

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
    let M0 := Market.readBytes m0.data
    let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let realisedPnL := UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat)
    let payout := (principal - openFee) + realisedPnL
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cClose ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cFinal ∧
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
      (PortfolioHeader.readBytes fW6.data).capital = payout ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      0 < realisedPnL.toNat ∧
      payout.toNat + openFee.toNat = principal.toNat + realisedPnL.toNat ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = (tokW0.splAmount - principal) + payout ∧
      tokWFinal.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + realisedPnL.toNat ∧
      vltFinal.splAmount = (vlt0.splAmount + principal) - payout := by
  obtain ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, hTr, rest⟩ :=
    winner_open_close_realise_withdraw_exact_trace K pre sigW sigS sigC sigO
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTr.toAT_stageA, hTr.toAT_stageB, hTr.toAT_stageC, hTr.toAT_all, rest⟩

#print axioms winner_open_close_realise_withdraw_exact_trace
#print axioms winner_open_close_realise_withdraw_exact_payout

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutChain."

end Percolator.Verify.TypedWinnerPayoutChain
