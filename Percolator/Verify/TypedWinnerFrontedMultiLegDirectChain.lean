import Percolator.Verify.TypedWinnerFrontedMultiLegSetup
import LeanSVM.Verify.Hygiene

/-!
2-transaction fronting-enabled multi-leg winner-to-wallet theorem (Issue #168):
When Op 23 (`mode = 1`, BOTH `takerIsLong = 1` and `takerIsLong = 0`) directly realizes the
winning PnL through insurance fronting inside `tradeCore` (the natural execution path for a
winning Short closing second after the Long LP's loss replenishes fronting capacity) and frees
the closed slot to `zeroLeg`, **ANY** partial withdrawal `w > 0` satisfying the exact
remaining-legs IM gate succeeds directly in Op 7 with trailing fresh-priced market accounts!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegDirectChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core
open Percolator.Verify.TypedWinnerFrontedMultiLegOp23
open Percolator.Verify.TypedWinnerFrontedMultiLegSetup
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne)

/-- **Issue #168 Direct 2-tx Theorem (Multi-Leg, Both Taker Sides, Direct Fronted Realization in
    Op 23 → Partial Op 7 Withdrawal)**:
    Closes ONE leg against compiled `OracleAmmMatcher.entrypoint` (`mode = 1`, BOTH
    `takerIsLong = 1` and `0`) on a fronting-enabled market (`maxFrontBps > 0`) where Op 23
    directly realizes the winning PnL and frees the closed slot to `zeroLeg` (e.g., short taker
    `takerIsLong = 0` settling second after Long LP's loss replenishes fronting capacity), and
    proves that **ANY** partial withdrawal `w > 0` passing the exact remaining-legs IM gate
    succeeds in Op 7 while all remaining active legs stay open and margined. -/
theorem winner_fronted_multiLeg_op23_op7_direct_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct}
    {ix23 : ByteArray} {sM sC : SvmState} {f : MatcherFront} {px fq : UInt64}
    (b : TxSlotBundle c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] ix23 K.pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
      K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (hc0 : ChainDataBounded c0) (hIxSz : ix23.size ≤ PACKET_DATA_SIZE)
    (hd0 : c0.accts K.dexKey = some d0) (hm0 : c0.accts K.mktKey = some m0)
    (hfW0 : c0.accts K.pflWKey = some fW0) (hfLp0 : c0.accts K.lpPflKey = some fLp0)
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hOwn : d0.owner = K.pid ∧ m0.owner = K.pid ∧ fW0.owner = K.pid)
    (hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
      fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat)
    (hMcSz : AmmOff.size.toNat ≤ (b.acct ⟨5, by decide⟩).data.size)
    (hLen : 1 ≤ ix23.size) (hOp : byteArrayRead ix23 0 = IxOp.tradeWithMatcher)
    (front : matcherFront ACC_MEM_LO (b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCpiFrame : MemStackOr sM sC (dirtyData b [⟨5, by decide⟩]))
    (mcRet : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hMode : tail.offer.mode = 1)
    (hSide : tail.offer.takerIsLong = 1 ∨ tail.offer.takerIsLong = 0)
    (hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 tail.offer.takerIsLong)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      tail.offer.argsBuf tail.sCore)
    (hD0Meta : H.D.magic = MAGIC_DEX ∧ H.D.quoteMint = K.mintKey ∧ H.D.vaultPda = K.vaultKey ∧
      H.D.decimals = (Dex.readBytes d0.data).decimals ∧
      H.D.vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hH0Meta :
      let H0 := if tail.offer.takerIsLong = 1 then H.HL else H.HS
      H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = K.dexKey ∧ H0.owner = K.ownerWKey)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0
      (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) trailKeys mktAcct)
    (hFreed :
      postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot tail.offer.takerIsLong = zeroLeg)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let side := tail.offer.takerIsLong
    let slotT := if side = 1 then H.slotL else H.slotS
    let D1 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
    let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
    let H1 := postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot side
    ∃ cClose m1 fW1,
      tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧
      (PortfolioHeader.readBytes fW1.data).capital = H1.capital ∧
      portfolioLayout.readSlotBytes fW1.data slotT.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ slotT.toNat →
        portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64,
        0 < w.toNat → w.toNat ≤ H1.capital.toNat →
        H1.totalIm.toNat ≤ (H1.capital.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (H1.capital.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D1.totalCapital.toNat → w.toNat ≤ D1.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          WinnerFrontedMultiLegDirectTrace K trailKeys isOffCurve isProgPda allowedSigners
            allowedInboundPdas matcherIxGuard ix23 w c0 cClose cFinal ∧
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
            cClose cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = H1.capital - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧
          vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW1.data j.toNat) := by
  dsimp only
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K b front syscall
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, _, ofW1, _, sd1, _, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_both_sides_commit_step b hNd hc0 hIxSz hd0 hfW0 hfLp0 hm0 hSz hMcSz hLen hOp
      front syscall hCpiFrame mcRet tail hMode hSide hMkt hQuoteOk H
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, _, _, _, _,
      mH1LMag, mH1LDex, mH1LOwn⟩ := postTrade_meta_eq H.D H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
  obtain ⟨mH1SMag, mH1SDex, mH1SOwn⟩ :=
    postTradeHdrS_meta_eq H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
  have hH1Meta :
      let H1 := postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot tail.offer.takerIsLong
      H1.magic = MAGIC_PORTFOLIO ∧ H1.dex = K.dexKey ∧ H1.owner = K.ownerWKey := by
    rcases hSide with h1 | h0
    · simp only [postTradeTakerHdr, h1, ↓reduceIte] at hH0Meta ⊢
      exact ⟨mH1LMag.trans hH0Meta.1, mH1LDex.trans hH0Meta.2.1, mH1LOwn.trans hH0Meta.2.2⟩
    · have hNe : (0 : UInt8) ≠ 1 := by decide
      simp only [postTradeTakerHdr, h0, hNe, ↓reduceIte] at hH0Meta ⊢
      exact ⟨mH1SMag.trans hH0Meta.1, mH1SDex.trans hH0Meta.2.1, mH1SOwn.trans hH0Meta.2.2⟩
  have hZero1 : portfolioLayout.readSlotBytes fW1.data
      (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS).toNat = zeroLeg :=
    rLW1.trans hFreed
  refine ⟨c1, m1, fW1, hSpl.destOwner, hm1, hfW1, rM1, congrArg PortfolioHeader.capital rHW1,
    hZero1, hSib1, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hAt7, hd3, hfW3, htok3, hvlt3, hCap3, hTok3, hVlt3, hLegs3⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := c1) (d0 := d0) (d := d1) (fW0 := fW0) (fW := fW1)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) (w := w)
      hDistinct hTrailNd hTrailDisj hc1 rfl hd1 hfW1
      ((hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0)
      ((hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0)
      ((hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0)
      (fun r hr => by
        have hNot := hTrailDisj trailKeys[r] (List.getElem_mem hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans
          (hOpenSibs.2.2.1 r hr))
      ⟨od1.trans hOwn.1, ofW1.trans hOwn.2.2⟩ ⟨sd1.trans hSz.1, sfW1.trans hSz.2.1⟩
      ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans hD0Meta.1),
        (congrArg Dex.quoteMint rD1).trans (mD1Mint.trans hD0Meta.2.1),
        (congrArg Dex.vaultPda rD1).trans (mD1Vlt.trans hD0Meta.2.2.1),
        (congrArg Dex.decimals rD1).trans (mD1Dec.trans hD0Meta.2.2.2.1),
        (congrArg Dex.vaultBump rD1).trans (mD1Bmp.trans hD0Meta.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW1).trans hH1Meta.1,
        (congrArg PortfolioHeader.dex rHW1).trans hH1Meta.2.1,
        (congrArg PortfolioHeader.owner rHW1).trans hH1Meta.2.2⟩
      hZero1 hSib1 hOpenSibs hSpl sigW hwPos (rHW1.symm ▸ hwCap) (rHW1.symm ▸ hwIm)
      (rHW1.symm ▸ hwNoOv) (rD1.symm ▸ hwTotCap) (rD1.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨c3, d3, fW3, tokW3, vlt3,
    ⟨⟨f, sM, sC, cs, cs', t1, front, hProg, hMarshal, hAmmEntry, syscall, hDisp1, hEntry1, rfl⟩,
      hStep7⟩,
    hAt7, hd3, hfW3, htok3, hvlt3,
    hCap3.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW1)),
    hTok3, hVlt3, hLegs3⟩

#print axioms winner_fronted_multiLeg_op23_op7_direct_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegDirectChain."

end Percolator.Verify.TypedWinnerFrontedMultiLegDirectChain
