import Percolator.Verify.AbstractWinnerFrontedChain
import LeanSVM.Verify.Hygiene

/-!
Issue #168 Headline 3-tx Multi-Leg Theorem (`winner_fronted_multiLeg_op23_op10_op7_chain`):
Long taker (`takerIsLong = 1`) closes ONE leg against compiled `OracleAmmMatcher.entrypoint`
on a fronting-enabled market, realizes deferred profit via permissionless Op 10 fronting
(`fromIns > 0`), and withdraws **ANY** partial `w > 0` passing the exact remaining-legs IM gate
through compiled Op 7 while all open sibling legs remain intact.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedMultiLegChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerFrontedChain
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne)

/-- **Issue #168 Headline Theorem (3-tx Multi-Leg, Long Taker Deferred Fronting, Partial Withdrawal)**. -/
theorem winner_fronted_multiLeg_op23_op10_op7_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct} {ix23 : ByteArray} {px fq : UInt64}
    (P : Op23ClosePre K c0 d0 m0 fW0 fLp0 ix23 px fq)
    (hLong : P.tail.offer.takerIsLong = 1)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hFirst : ∀ j < P.H.slotL.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ P.H.M.marketId)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0 P.H.slotL trailKeys mktAcct)
    (hPost1 :
      let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
      let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
      let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
      let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧
      L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
      0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧ M1.realizedPool.toNat < L1.posPnl.toNat ∧
      M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
      PayoutFits D1 M1 H1 L1.posPnl)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
    let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
    let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
    let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
    let D2 := AbstractLiveWinnerRealize.realizeD D1 M1 L1.posPnl
    let fromIns := L1.posPnl - minU L1.posPnl M1.realizedPool
    let freeCap := H1.capital + L1.posPnl
    ∃ cClose cRealized m1 fW1 m2 fW2,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧ (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      0 < (Market.readBytes m1.data).maxFrontBps.toNat ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotL.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotL.toNat).posPnl = L1.posPnl ∧
      0 < L1.posPnl.toNat ∧
      cRealized.accts K.mktKey = some m2 ∧ cRealized.accts K.pflWKey = some fW2 ∧
      0 < fromIns.toNat ∧ (Market.readBytes m2.data).insFronted = M1.insFronted + fromIns ∧
      0 < (Market.readBytes m2.data).insFronted.toNat ∧
      (PortfolioHeader.readBytes fW2.data).capital = freeCap ∧
      portfolioLayout.readSlotBytes fW2.data P.H.slotL.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ P.H.slotL.toNat →
        portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64,
        0 < w.toNat → w.toNat ≤ freeCap.toNat →
        H1.totalIm.toNat ≤ (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D2.totalCapital.toNat → w.toNat ≤ D2.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          WinnerFrontedMultiLegTrace K trailKeys isOffCurve isProgPda allowedSigners
            allowedInboundPdas matcherIxGuard ix23 w c0 cClose cRealized cFinal ∧
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
            cRealized cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = freeCap - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW2.data j.toNat) := by
  dsimp only
  obtain ⟨c1, c2, m1, fW1, d2, m2, fW2, hOp23, hStep10, hc2, hSlot2, hm1, hfW1, rM1, hM1Act, hMb1,
      hSide1, hPnl1, hd2, hm2, hfW2, hOwn2, hSz2, rD2', rHW2', rLW2, hSibAll,
      hFromInsPos, hInsFrEq, hInsFrPos, hFrAll⟩ :=
    op23_op10_fronted_prefix K P hLong hFirst hPost1
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne P.hDistinct (i := i) (j := j) hi hj hne
  have hH0 : P.H.HL.magic = MAGIC_PORTFOLIO ∧ P.H.HL.dex = K.dexKey ∧ P.H.HL.owner = K.ownerWKey := by
    have h := P.hH0Meta
    simpa only [hLong, ↓reduceIte] using h
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, _, _, _, _, mH1Mag, mH1Dex, mH1Own, _, _, _⟩ :=
    postTrade_meta_eq P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
  refine ⟨c1, c2, m1, fW1, m2, fW2, hStep10.toAT, hSpl.destOwner,
    hm1, hfW1, rM1, hM1Act, hMb1, hSide1, hPnl1, hPost1.2.2.2.2.2.2.2.2.1,
    hm2, hfW2, hFromInsPos, hInsFrEq, hInsFrPos, congrArg PortfolioHeader.capital rHW2',
    rLW2, hSibAll, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hAt7, hd3, hfW3, htok3, hvlt3, hCap3, hTok3, hVlt3, hLegs3⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := c2) (d0 := d0) (d := d2) (fW0 := fW0) (fW := fW2)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := P.H.slotL) (w := w) P.hDistinct hTrailNd hTrailDisj hc2 hSlot2 hd2 hfW2
      ((hFrAll K.tokWKey (kn 8 0) (kn 8 1) (kn 8 2) (kn 8 4) (kn 8 6)).trans htok0)
      ((hFrAll K.mintKey (kn 9 0) (kn 9 1) (kn 9 2) (kn 9 4) (kn 9 6)).trans hmnt0)
      ((hFrAll K.vaultKey (kn 10 0) (kn 10 1) (kn 10 2) (kn 10 4) (kn 10 6)).trans hvlt0)
      (fun r hr => by
        have hNot := hTrailDisj trailKeys[r] (List.getElem_mem hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFrAll _ hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1).trans
          (hOpenSibs.2.2.1 r hr))
      hOwn2 hSz2
      ⟨(congrArg Dex.magic rD2').trans (mD1Mag.trans P.hD0Meta.1),
        (congrArg Dex.quoteMint rD2').trans (mD1Mint.trans P.hD0Meta.2.1),
        (congrArg Dex.vaultPda rD2').trans (mD1Vlt.trans P.hD0Meta.2.2.1),
        (congrArg Dex.decimals rD2').trans (mD1Dec.trans P.hD0Meta.2.2.2.1),
        (congrArg Dex.vaultBump rD2').trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW2').trans (mH1Mag.trans hH0.1),
        (congrArg PortfolioHeader.dex rHW2').trans (mH1Dex.trans hH0.2.1),
        (congrArg PortfolioHeader.owner rHW2').trans (mH1Own.trans hH0.2.2)⟩
      rLW2 hSibAll hOpenSibs hSpl sigW hwPos (rHW2'.symm ▸ hwCap) (rHW2'.symm ▸ hwIm)
      (rHW2'.symm ▸ hwNoOv) (rD2'.symm ▸ hwTotCap) (rD2'.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨c3, d3, fW3, tokW3, vlt3, ⟨hOp23, hStep10, hStep7⟩, hAt7, hd3, hfW3, htok3, hvlt3,
    hCap3.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW2')), hTok3, hVlt3, hLegs3⟩

#print axioms winner_fronted_multiLeg_op23_op10_op7_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedMultiLegChain."

end Percolator.Verify.AbstractWinnerFrontedMultiLegChain
