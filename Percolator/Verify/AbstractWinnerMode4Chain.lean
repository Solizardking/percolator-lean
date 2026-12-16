import Percolator.Verify.AbstractWinnerMode4Op23
import LeanSVM.Verify.Hygiene

/-!
Issue #173 Headline Chains (`winner_mode4_lpGrow_op23_op7_direct_chain` and
`winner_mode4_lpGrow_op23_losers_op10_op7_chain`):
Composes `op23_oracleAmm_lpGrow_commit_step` (`mode = 4` LP-growing fills via
`AbstractOp23LpGrowDispatch.dispatch_oracleAmm_lpGrow_mode4_entry_exists`) with BOTH:
1. Direct chain: Op 23 directly realizes -> Op 7 partial withdraw `w` with sibling legs intact.
2. Deferred chain: Op 23 defers `posPnl > 0` -> intervening loser refreshes (`CompiledTxSeq`) ->
   Op 10 -> Op 7 partial withdraw `w` with sibling legs intact.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Chain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractOp23LpGrowModel Percolator.Verify.AbstractOp23LpGrowPreHyps
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerDeferredSuffix
open Percolator.Verify.AbstractWinnerMode4Setup Percolator.Verify.AbstractWinnerMode4Op23
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.AbstractLiveWinnerSeq
open Percolator.Verify.AbstractWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawIx)
open Percolator.Verify.AbstractWithdrawOpenMultiLeg (withdrawMultiMetas)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne)

/-- Direct 2-tx trace for `mode = 4` LP-growing close -> Op 7 partial withdrawal (Issue #173). -/
structure WinnerMode4DirectTrace (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cFinal : Chain) : Prop where
  op23Mode4 : Op23Mode4CalleeLinkedStep K trailKeys ix23 c0 cClose
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cClose cFinal

/-- Deferred multi-tx trace for `mode = 4` LP-growing close -> loser refreshes -> Op 10 -> Op 7 (Issue #173). -/
structure WinnerMode4DeferredTrace (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (losers : List (Pubkey × UInt64)) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cPre10 cRealized cFinal : Chain) : Prop where
  op23Mode4 : Op23Mode4CalleeLinkedStep K trailKeys ix23 c0 cClose
  loserRefreshes : CompiledTxSeq K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard (refreshLosersSteps K.dexKey K.mktKey losers) cClose cPre10
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cPre10 cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cRealized cFinal

/-- **Issue #173 Direct Chain**: Compiled `mode = 4` LP-growing Op 23 (directly realized inside
    Op 23, freeing `H.slotSell` to `zeroLeg`) -> compiled Op 7 partial withdraw `w` with sibling legs intact. -/
theorem winner_mode4_lpGrow_op23_op7_direct_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct} {ix23 : ByteArray} {px fq : UInt64}
    {kind : LpStartKind} {side : UInt8}
    (P : Mode4Op23Pre K c0 d0 m0 fW0 fLp0 trailKeys ix23 px fq kind side)
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0 P.H.slotSell trailKeys mktAcct)
    (hFreed : hoPostLegSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq P.tail.sCore.slot = zeroLeg)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let D1 := hoPostDex kind P.H.D P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey fq
    let M1 := hoPostMkt kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey (lpGrowHoMode side) fq px
    let H1 := hoPostHdrSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq px P.tail.sCore.slot
    let L1Lp := hoPostLegBuy kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq px P.tail.sCore.slot
    ∃ cClose m1 fW1 fLp1, tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧ cClose.accts K.lpPflKey = some fLp1 ∧
      Market.readBytes m1.data = M1 ∧ (PortfolioHeader.readBytes fW1.data).capital = H1.capital ∧
      portfolioLayout.readSlotBytes fW1.data P.H.slotSell.toNat = zeroLeg ∧
      portfolioLayout.readSlotBytes fLp1.data P.H.slotBuy.toNat = L1Lp ∧
      (∀ j, j < 8 → j ≠ P.H.slotSell.toNat →
        portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64, 0 < w.toNat → w.toNat ≤ H1.capital.toNat →
        H1.totalIm.toNat ≤ (H1.capital.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (H1.capital.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D1.totalCapital.toNat → w.toNat ≤ D1.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          WinnerMode4DirectTrace K trailKeys isOffCurve isProgPda allowedSigners
            allowedInboundPdas matcherIxGuard ix23 w c0 cClose cFinal ∧
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = H1.capital - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW1.data j.toNat) := by
  dsimp only
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne P.hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨hOp23, hc1, hSlot1, ⟨d1, m1, fW1, fLp1, hd1, hm1, hfW1, hfLp1, od1, _, ofW1,
      sd1, _, sfW1, rD1, rM1, rHW1, rLW1, hSib1, rLLp1⟩, hFr1⟩ := op23_oracleAmm_lpGrow_commit_step K P
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, _, _, _, _, mH1Mag, mH1Dex, mH1Own⟩ :=
    hoPost_meta_eq kind P.H.D P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq px P.tail.sCore.slot
  have hZero1 : portfolioLayout.readSlotBytes fW1.data P.H.slotSell.toNat = zeroLeg := rLW1.trans hFreed
  refine ⟨_, m1, fW1, fLp1, hSpl.destOwner, hm1, hfW1, hfLp1, rM1,
    congrArg PortfolioHeader.capital rHW1, hZero1, rLLp1, hSib1, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hStep7, hAt7, hdF, hfWF, htokF, hvltF,
      hCapF, hTokF, hVltF, hLegsF⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := _) (d0 := d0) (d := d1) (fW0 := fW0) (fW := fW1)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := P.H.slotSell) (w := w) P.hDistinct P.hTrailNd P.hTrailDisj hc1 hSlot1 hd1 hfW1
      ((hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0)
      ((hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0)
      ((hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0)
      (fun r hr => by
        have hNot := P.hTrailDisj trailKeys[r] (List.getElem_mem hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans (hOpenSibs.2.2.1 r hr))
      ⟨od1, ofW1⟩ ⟨sd1, sfW1⟩
      ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans P.hD0Meta.1),
        (congrArg Dex.quoteMint rD1).trans (mD1Mint.trans P.hD0Meta.2.1),
        (congrArg Dex.vaultPda rD1).trans (mD1Vlt.trans P.hD0Meta.2.2.1),
        (congrArg Dex.decimals rD1).trans (mD1Dec.trans P.hD0Meta.2.2.2.1),
        (congrArg Dex.vaultBump rD1).trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW1).trans (mH1Mag.trans P.hH0Meta.1),
        (congrArg PortfolioHeader.dex rHW1).trans (mH1Dex.trans P.hH0Meta.2.1),
        (congrArg PortfolioHeader.owner rHW1).trans (mH1Own.trans P.hH0Meta.2.2)⟩
      hZero1 hSib1 hOpenSibs hSpl sigW hwPos (rHW1.symm ▸ hwCap) (rHW1.symm ▸ hwIm)
      (rHW1.symm ▸ hwNoOv) (rD1.symm ▸ hwTotCap) (rD1.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, ⟨hOp23, hStep7⟩, hAt7, hdF, hfWF,
    htokF, hvltF, hCapF.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW1)),
    hTokF, hVltF, hLegsF⟩

/-- **Issue #173 Deferred Chain**: Compiled `mode = 4` LP-growing Op 23 (temporarily underfunded,
    leaving `posPnl > 0` deferred) -> intervening loser refreshes (`CompiledTxSeq`) -> Op 10 ->
    Op 7 partial withdraw `w` with sibling legs intact. -/
theorem winner_mode4_lpGrow_op23_losers_op10_op7_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct}
    {losers : List (Pubkey × UInt64)} {DPre10 : Dex} {MPre10 : Market}
    {ix23 : ByteArray} {px fq : UInt64} {kind : LpStartKind} {side : UInt8}
    (P : Mode4Op23Pre K c0 d0 m0 fW0 fLp0 trailKeys ix23 px fq kind side)
    (hLosersDisj : ∀ k ∈ losers.map Prod.fst,
      k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.lpPflKey, K.matcherCtxKey, K.tokWKey, K.mintKey, K.vaultKey] ∧
      k ∉ trailKeys)
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hFirst : ∀ j < P.H.slotSell.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ P.H.M.marketId)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0 P.H.slotSell trailKeys mktAcct)
    (hFlat1 :
      let M1 := hoPostMkt kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey (lpGrowHoMode side) fq px
      let L1 := hoPostLegSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
        (lpGrowHoMode side) fq P.tail.sCore.slot
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧ L1.side = SIDE_FLAT ∧
      L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧ 0 < L1.posPnl.toNat)
    (hLosers : SolventLosersReady K.pid K.dexKey K.mktKey c0
      (hoPostDex kind P.H.D P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey fq)
      (hoPostMkt kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey (lpGrowHoMode side) fq px)
      losers DPre10 MPre10)
    (hFunded10 : PoolOrFrontFunded MPre10)
    (hFits10 : PayoutFits DPre10 MPre10
      (hoPostHdrSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
        (lpGrowHoMode side) fq px P.tail.sCore.slot)
      (hoPostLegSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
        (lpGrowHoMode side) fq P.tail.sCore.slot).posPnl)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let H1 := hoPostHdrSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq px P.tail.sCore.slot
    let L1 := hoPostLegSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq P.tail.sCore.slot
    let D2 := AbstractLiveWinnerRealize.realizeD DPre10 MPre10 L1.posPnl
    let freeCap := H1.capital + L1.posPnl
    ∃ cClose cPre10 cRealized m1 fW1 fLp1 mPre10 m2 fW2,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cPre10 ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cPre10 cRealized ∧
      tokW0.splOwner = K.ownerWKey ∧ cClose.accts K.mktKey = some m1 ∧
      cClose.accts K.pflWKey = some fW1 ∧ cClose.accts K.lpPflKey = some fLp1 ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotSell.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotSell.toNat).posPnl = L1.posPnl ∧ 0 < L1.posPnl.toNat ∧
      cPre10.accts K.mktKey = some mPre10 ∧ cPre10.accts K.pflWKey = some fW1 ∧
      PoolOrFrontFunded (Market.readBytes mPre10.data) ∧ cRealized.accts K.mktKey = some m2 ∧
      cRealized.accts K.pflWKey = some fW2 ∧ (PortfolioHeader.readBytes fW2.data).capital = freeCap ∧
      portfolioLayout.readSlotBytes fW2.data P.H.slotSell.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ P.H.slotSell.toNat →
        portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64, 0 < w.toNat → w.toNat ≤ freeCap.toNat →
        H1.totalIm.toNat ≤ (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D2.totalCapital.toNat → w.toNat ≤ D2.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          WinnerMode4DeferredTrace K trailKeys losers isOffCurve isProgPda allowedSigners
            allowedInboundPdas matcherIxGuard ix23 w c0 cClose cPre10 cRealized cFinal ∧
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = freeCap - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW2.data j.toNat) := by
  dsimp only
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne P.hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨hOp23, hc1, hSlot1, ⟨d1, m1, fW1, fLp1, hd1, hm1, hfW1, hfLp1, od1, om1, ofW1,
      sd1, sm1, sfW1, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ := op23_oracleAmm_lpGrow_commit_step K P
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, mM1Mag, mM1Dex, mM1St, mM1Id,
      mH1Mag, mH1Dex, mH1Own⟩ :=
    hoPost_meta_eq kind P.H.D P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
      (lpGrowHoMode side) fq px P.tail.sCore.slot
  have hLosers1 : SolventLosersReady K.pid K.dexKey K.mktKey _
      (Dex.readBytes d1.data) (Market.readBytes m1.data) losers DPre10 MPre10 :=
    rD1.symm ▸ rM1.symm ▸ solventLosers_congr_chain hLosers fun k hk => by
      have hNd := (hLosersDisj k hk).1
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
      exact hFr1 k hNd.1 hNd.2.2.1 hNd.2.2.2.1 hNd.2.2.2.2.1 hNd.2.1
  obtain ⟨cPre, c2, mPre, m2, fW2, hLosersSeq, hStep10, hAtLos, hAt10, hmPre, hfWPre, _,
      hFundedPre, hm2, hfW2, _, rHW2, rLW2, hSib20, hAllW⟩ := deferred_losers_op10_op7_suffix (c0 := c0) K
      { hDistinct := P.hDistinct, hTrailNd := P.hTrailNd, hTrailDisj := P.hTrailDisj
        hLosersDisj := fun k hk => ⟨by
          have h := (hLosersDisj k hk).1
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
          exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, (hLosersDisj k hk).2⟩
        hc1 := hc1, hSlot1 := hSlot1, hd1 := hd1, hm1 := hm1, hfW1 := hfW1
        htok1 := (hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0
        hmnt1 := (hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0
        hvlt1 := (hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0
        hmkt1 := fun r hr => by
          have hNot := P.hTrailDisj trailKeys[r] (List.getElem_mem hr)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
          exact (hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans (hOpenSibs.2.2.1 r hr)
        hOwn1 := ⟨od1, om1, ofW1⟩, hSz1 := ⟨sd1, sm1, sfW1⟩
        hDMeta1 := ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans P.hD0Meta.1),
          (congrArg Dex.quoteMint rD1).trans (mD1Mint.trans P.hD0Meta.2.1),
          (congrArg Dex.vaultPda rD1).trans (mD1Vlt.trans P.hD0Meta.2.2.1),
          (congrArg Dex.decimals rD1).trans (mD1Dec.trans P.hD0Meta.2.2.2.1),
          (congrArg Dex.vaultBump rD1).trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)⟩
        hMMeta1 := ⟨(congrArg Market.magic rM1).trans (mM1Mag.trans P.hM0Meta.1),
          (congrArg Market.dex rM1).trans (mM1Dex.trans P.hM0Meta.2.1),
          (congrArg Market.status rM1).trans (mM1St.trans P.hM0Meta.2.2)⟩
        hHMeta1 := ⟨(congrArg PortfolioHeader.magic rHW1).trans (mH1Mag.trans P.hH0Meta.1),
          (congrArg PortfolioHeader.dex rHW1).trans (mH1Dex.trans P.hH0Meta.2.1),
          (congrArg PortfolioHeader.owner rHW1).trans (mH1Own.trans P.hH0Meta.2.2)⟩
        hIdxLt := P.H.hiSell, hFirst := fun j hj => (congrArg Market.marketId rM1).trans mM1Id ▸ hFirst j hj
        hFlat1 := by
          dsimp only
          rw [rLW1, rM1]
          exact ⟨hFlat1.1, hFlat1.2.1, hFlat1.2.2.1, hFlat1.2.2.2.1, hFlat1.2.2.2.2.1,
            hFlat1.2.2.2.2.2.1, hFlat1.2.2.2.2.2.2.1, hFlat1.2.2.2.2.2.2.2.1⟩
        hSib1 := hSib1, hOpenSibs := hOpenSibs, hSpl := hSpl, hLosers := hLosers1, hFunded10 := hFunded10
        hFits10 := rHW1.symm ▸ rLW1.symm ▸ hFits10 } sigW
  refine ⟨_, cPre, c2, m1, fW1, fLp1, mPre, m2, fW2, hAtLos, hAt10, hSpl.destOwner,
    hm1, hfW1, hfLp1, (congrArg Leg.side rLW1).trans hFlat1.2.2.2.1, congrArg Leg.posPnl rLW1,
    hFlat1.2.2.2.2.2.2.2.2, hmPre, hfWPre, hFundedPre, hm2, hfW2, by rw [rHW2, rHW1, rLW1],
    rLW2, hSib20, fun w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv => ?_⟩
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hStep7, hAt7, hdF, hfWF, htokF, hvltF,
      hCapF, hTokF, hVltF, hLegsF⟩ := hAllW w hwPos (rHW1.symm ▸ rLW1.symm ▸ hwCap)
    (rHW1.symm ▸ rLW1.symm ▸ hwIm) (rHW1.symm ▸ rLW1.symm ▸ hwNoOv) (rLW1.symm ▸ hwTotCap)
    (rLW1.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, ⟨hOp23, hLosersSeq, hStep10, hStep7⟩,
    hAt7, hdF, hfWF, htokF, hvltF, by rw [hCapF, rHW1, rLW1], hTokF, hVltF, hLegsF⟩

#print axioms winner_mode4_lpGrow_op23_op7_direct_chain
#print axioms winner_mode4_lpGrow_op23_losers_op10_op7_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Chain."

end Percolator.Verify.AbstractWinnerMode4Chain
