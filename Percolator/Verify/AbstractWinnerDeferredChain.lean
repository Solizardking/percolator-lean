import Percolator.Verify.AbstractWinnerDeferredSuffix
import LeanSVM.Verify.Hygiene

/-!
Issue #172 Headline Chain (`winner_deferred_multiLeg_op23_losers_op10_op7_chain`):
Both Long (`takerIsLong = 1`) and Short (`takerIsLong = 0`) takers close one leg against compiled
`OracleAmmMatcher.entrypoint` (`mode = 1`) when the market is temporarily underfunded (`posPnl > 0`
deferred), arbitrary intervening permissionless Op 10 loser refreshes (`CompiledTxSeq`) fund the
market ONLY at `cPre10`, Op 10 realizes exact `posPnl` into `capital` and frees the flat slot,
and Op 7 withdraws ANY partial `w > 0` passing the remaining-legs IM gate with sibling legs intact.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerDeferredChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerDeferredSuffix
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.AbstractLiveWinnerSeq
open Percolator.Verify.AbstractWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawIx)
open Percolator.Verify.AbstractWithdrawOpenMultiLeg (withdrawMultiMetas)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne)

/-- Structured compiled trace for deferred winner realization (Issue #172):
    callee-linked Op 23 (`mode = 1`, both taker sides, leaving `posPnl > 0` deferred) ->
    arbitrary permissionless Op 10 loser refreshes (`CompiledTxSeq`) ->
    permissionless Op 10 `RefreshLeg` on the winner -> PDA-signed Op 7 `WithdrawCollateral`. -/
structure WinnerDeferredMultiLegTrace
    (K : WinnerFrontedKeys) (trailKeys : List Pubkey) (losers : List (Pubkey × UInt64))
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cPre10 cRealized cFinal : Chain) : Prop where
  op23CalleeLinked : Op23CalleeLinkedStep K ix23 c0 cClose
  loserRefreshes : CompiledTxSeq K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard (refreshLosersSteps K.dexKey K.mktKey losers) cClose cPre10
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cPre10 cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cRealized cFinal

/-- **Issue #172 Headline Theorem (Multi-Leg, BOTH Long & Short Takers, Temporarily Underfunded
    Op 23 -> Intervening Loser Refreshes -> Funded Op 10 -> Partial Op 7 SPL Withdrawal)**. -/
theorem winner_deferred_multiLeg_op23_losers_op10_op7_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct}
    {losers : List (Pubkey × UInt64)} {DPre10 : Dex} {MPre10 : Market}
    {ix23 : ByteArray} {px fq : UInt64} (P : Op23ClosePre K c0 d0 m0 fW0 fLp0 ix23 px fq)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (hLosersDisj : ∀ k ∈ losers.map Prod.fst,
      k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.lpPflKey, K.matcherCtxKey, K.tokWKey, K.mintKey, K.vaultKey] ∧
      k ∉ trailKeys)
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hFirst : ∀ j < (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS).toNat,
      (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ P.H.M.marketId)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0
      (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS) trailKeys mktAcct)
    (hFlat1 :
      let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
      let L1 := postTradeTakerLeg P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
        P.tail.offer.takerIsLong
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧ L1.side = SIDE_FLAT ∧
      L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧ 0 < L1.posPnl.toNat)
    (hLosers : SolventLosersReady K.pid K.dexKey K.mktKey c0
      (postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS)
      (postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq) losers DPre10 MPre10)
    (hFunded10 : PoolOrFrontFunded MPre10)
    (hFits10 : PayoutFits DPre10 MPre10
      (postTradeTakerHdr P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot P.tail.offer.takerIsLong)
      (postTradeTakerLeg P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot P.tail.offer.takerIsLong).posPnl)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let side := P.tail.offer.takerIsLong
    let slotT := if side = 1 then P.H.slotL else P.H.slotS
    let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
    let H1 := postTradeTakerHdr P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot side
    let L1 := postTradeTakerLeg P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot side
    let D2 := AbstractLiveWinnerRealize.realizeD DPre10 MPre10 L1.posPnl
    let M2 := AbstractLiveWinnerRealize.realizeM MPre10 L1.posPnl
    let freeCap := H1.capital + L1.posPnl
    ∃ cClose cPre10 cRealized m1 fW1 mPre10 m2 fW2,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cPre10 ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cPre10 cRealized ∧
      tokW0.splOwner = K.ownerWKey ∧ cClose.accts K.mktKey = some m1 ∧
      cClose.accts K.pflWKey = some fW1 ∧ Market.readBytes m1.data = M1 ∧
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).posPnl = L1.posPnl ∧ 0 < L1.posPnl.toNat ∧
      cPre10.accts K.mktKey = some mPre10 ∧ cPre10.accts K.pflWKey = some fW1 ∧
      Market.readBytes mPre10.data = MPre10 ∧ PoolOrFrontFunded (Market.readBytes mPre10.data) ∧
      cRealized.accts K.mktKey = some m2 ∧ cRealized.accts K.pflWKey = some fW2 ∧
      Market.readBytes m2.data = M2 ∧ (PortfolioHeader.readBytes fW2.data).capital = freeCap ∧
      portfolioLayout.readSlotBytes fW2.data slotT.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ slotT.toNat →
        portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64, 0 < w.toNat → w.toNat ≤ freeCap.toNat →
        H1.totalIm.toNat ≤ (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D2.totalCapital.toNat → w.toNat ≤ D2.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          WinnerDeferredMultiLegTrace K trailKeys losers isOffCurve isProgPda allowedSigners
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
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K P.b P.front P.syscall
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, om1, ofW1, _, sd1, sm1, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_both_sides_commit_step P.b P.hNd P.hc0 P.hIxSz P.hd0 P.hfW0 P.hfLp0 P.hm0
      P.hSz P.hMcSz P.hLen P.hOp P.front P.syscall P.hCpiFrame P.mcRet P.tail P.hMode P.hSide
      P.hMkt P.hQuoteOk P.H
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, mM1Mag, mM1Dex, mM1St, mM1Id,
      mH1LMag, mH1LDex, mH1LOwn, mH1SMag, mH1SDex, mH1SOwn⟩ :=
    postTrade_meta_eq P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
  have hH1Meta :
      let H1 := postTradeTakerHdr P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
        P.tail.offer.takerIsLong
      H1.magic = MAGIC_PORTFOLIO ∧ H1.dex = K.dexKey ∧ H1.owner = K.ownerWKey := by
    have hH0 := P.hH0Meta
    rcases P.hSide with h1 | h0
    · simp only [postTradeTakerHdr, h1, ↓reduceIte] at hH0 ⊢
      exact ⟨mH1LMag.trans hH0.1, mH1LDex.trans hH0.2.1, mH1LOwn.trans hH0.2.2⟩
    · simp only [postTradeTakerHdr, h0, show (0 : UInt8) ≠ 1 by decide, ↓reduceIte] at hH0 ⊢
      exact ⟨mH1SMag.trans hH0.1, mH1SDex.trans hH0.2.1, mH1SOwn.trans hH0.2.2⟩
  have hSlotLt : (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS).toNat < 8 := by
    split
    · exact P.H.hiL
    · exact P.H.hiS
  have hLosers1 : SolventLosersReady K.pid K.dexKey K.mktKey c1
      (Dex.readBytes d1.data) (Market.readBytes m1.data) losers DPre10 MPre10 := by
    rw [rD1, rM1]
    exact solventLosers_congr_chain hLosers fun k hk => by
      have hNd := (hLosersDisj k hk).1
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
      exact hFr1 k hNd.1 hNd.2.2.1 hNd.2.2.2.1 hNd.2.2.2.2.1 hNd.2.1
  obtain ⟨cPre, c2, mPre, m2, fW2, hLosersSeq, hStep10, hAtLos, hAt10, hmPre, hfWPre, rmPre,
      hFundedPre, hm2, hfW2, rM2, rHW2, rLW2, hSib20, hAllW⟩ :=
    deferred_losers_op10_op7_suffix (c0 := c0) K
      { hDistinct := P.hDistinct, hTrailNd := hTrailNd, hTrailDisj := hTrailDisj
        hLosersDisj := fun k hk => ⟨by
          have h := (hLosersDisj k hk).1
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
          exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, (hLosersDisj k hk).2⟩
        hc1 := hc1, hSlot1 := rfl, hd1 := hd1, hm1 := hm1, hfW1 := hfW1
        htok1 := (hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0
        hmnt1 := (hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0
        hvlt1 := (hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0
        hmkt1 := fun r hr => by
          have hNot := hTrailDisj trailKeys[r] (List.getElem_mem hr)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
          exact (hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans
            (hOpenSibs.2.2.1 r hr)
        hOwn1 := ⟨od1.trans P.hOwn.1, om1.trans P.hOwn.2.1, ofW1.trans P.hOwn.2.2⟩
        hSz1 := ⟨sd1.trans P.hSz.1, sm1.trans P.hSz.2.2.2, sfW1.trans P.hSz.2.1⟩
        hDMeta1 := ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans P.hD0Meta.1),
          (congrArg Dex.quoteMint rD1).trans (mD1Mint.trans P.hD0Meta.2.1),
          (congrArg Dex.vaultPda rD1).trans (mD1Vlt.trans P.hD0Meta.2.2.1),
          (congrArg Dex.decimals rD1).trans (mD1Dec.trans P.hD0Meta.2.2.2.1),
          (congrArg Dex.vaultBump rD1).trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)⟩
        hMMeta1 := ⟨(congrArg Market.magic rM1).trans (mM1Mag.trans P.hM0Meta.1),
          (congrArg Market.dex rM1).trans (mM1Dex.trans P.hM0Meta.2.1),
          (congrArg Market.status rM1).trans (mM1St.trans P.hM0Meta.2.2)⟩
        hHMeta1 := ⟨(congrArg PortfolioHeader.magic rHW1).trans hH1Meta.1,
          (congrArg PortfolioHeader.dex rHW1).trans hH1Meta.2.1,
          (congrArg PortfolioHeader.owner rHW1).trans hH1Meta.2.2⟩
        hIdxLt := hSlotLt
        hFirst := fun j hj => by
          rw [congrArg Market.marketId rM1, mM1Id]
          exact hFirst j hj
        hFlat1 := by
          dsimp only
          rw [rLW1, rM1]
          exact ⟨hFlat1.1, hFlat1.2.1, hFlat1.2.2.1, hFlat1.2.2.2.1, hFlat1.2.2.2.2.1,
            hFlat1.2.2.2.2.2.1, hFlat1.2.2.2.2.2.2.1, hFlat1.2.2.2.2.2.2.2.1⟩
        hSib1 := hSib1, hOpenSibs := hOpenSibs, hSpl := hSpl, hLosers := hLosers1, hFunded10 := hFunded10
        hFits10 := by
          rw [rHW1, rLW1]
          exact hFits10 } sigW
  refine ⟨c1, cPre, c2, m1, fW1, mPre, m2, fW2, hAtLos, hAt10, hSpl.destOwner, hm1, hfW1, rM1,
    (congrArg Leg.side rLW1).trans hFlat1.2.2.2.1, congrArg Leg.posPnl rLW1, hFlat1.2.2.2.2.2.2.2.2,
    hmPre, hfWPre, rmPre, hFundedPre, hm2, hfW2, by rw [rM2, rLW1],
    by rw [rHW2, rHW1, rLW1], rLW2, hSib20, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hStep7, hAt7, hdF, hfWF, htokF, hvltF,
      hCapF, hTokF, hVltF, hLegsF⟩ :=
    hAllW w hwPos
      (by
        rw [rHW1, rLW1]
        exact hwCap)
      (by
        rw [rHW1, rLW1]
        exact hwIm)
      (by
        rw [rHW1, rLW1]
        exact hwNoOv)
      (by
        rw [rLW1]
        exact hwTotCap)
      (by
        rw [rLW1]
        exact hwVltBal)
      hwSplBal hwSplNoOv
  exact ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal,
    ⟨⟨P.f, P.sM, P.sC, cs, cs', t1, P.front, hProg, hMarshal, hAmmEntry, P.syscall, hDisp1, hEntry1, rfl⟩,
      hLosersSeq, hStep10, hStep7⟩,
    hAt7, hdF, hfWF, htokF, hvltF, by rw [hCapF, rHW1, rLW1], hTokF, hVltF, hLegsF⟩

#print axioms winner_deferred_multiLeg_op23_losers_op10_op7_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerDeferredChain."

end Percolator.Verify.AbstractWinnerDeferredChain
