import Percolator.Verify.TypedWinnerFrontedMultiLegSetup
import LeanSVM.Verify.Hygiene

/-!
Generalized fronting-enabled multi-leg winner-to-wallet theorems (Issue #168):
  1. `winner_fronted_multiLeg_op23_op10_op7_chain`: 3-tx chain (Op 23 AMM close in `mode = 1`
     for BOTH `takerIsLong = 1` and `0` → permissionless Op 10 fronted realization → Op 7
     multi-leg partial withdrawal for ANY `w > 0` passing the exact remaining-legs IM gate).
  2. `winner_fronted_multiLeg_op23_op7_direct_chain`: 2-tx chain (Op 23 AMM close in `mode = 1`
     for BOTH `takerIsLong = 1` and `0` when Op 23 itself realizes via fronting and frees the
     closed leg to `zeroLeg` → Op 7 multi-leg partial withdrawal for ANY `w > 0` passing the
     exact remaining-legs IM gate).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegChain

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
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerFlat
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne nodup_of_map)

/-- **Issue #168 Headline Theorem (3-tx Multi-Leg, Both Taker Sides, Partial Withdrawal)**:
    Closes ONE leg against compiled `OracleAmmMatcher.entrypoint` (`mode = 1`, BOTH
    `takerIsLong = 1` and `0`) on a fronting-enabled market (`maxFrontBps > 0`), realizes the
    deferred profit strictly through the fronted branch of permissionless Op 10 (`fromIns > 0`),
    and proves that **ANY** partial withdrawal `w > 0` satisfying the exact remaining-legs IM
    check in `handleWithdrawCollateral` succeeds through compiled Op 7 with trailing fresh-priced
    market accounts, crediting exact `w` to the trader's SPL wallet, updating `capital` to
    `H1.capital + L1.posPnl - w`, and preserving every remaining open leg! -/
theorem winner_fronted_multiLeg_op23_op10_op7_chain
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
    (hM0Meta : H.M.magic = MAGIC_MARKET ∧ H.M.dex = K.dexKey ∧ H.M.status = STATUS_ACTIVE)
    (hH0Meta :
      let H0 := if tail.offer.takerIsLong = 1 then H.HL else H.HS
      H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = K.dexKey ∧ H0.owner = K.ownerWKey)
    (hFirst :
      let slotT := if tail.offer.takerIsLong = 1 then H.slotL else H.slotS
      ∀ j < slotT.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
        (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ H.M.marketId)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0
      (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) trailKeys mktAcct)
    (hPost1 :
      let D1 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
      let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
      let H1 := postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot tail.offer.takerIsLong
      let L1 := postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot tail.offer.takerIsLong
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧
      L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
      0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
      M1.realizedPool.toNat < L1.posPnl.toNat ∧
      M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
      PayoutFits D1 M1 H1 L1.posPnl)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let side := tail.offer.takerIsLong
    let slotT := if side = 1 then H.slotL else H.slotS
    let D1 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
    let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
    let H1 := postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot side
    let L1 := postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot side
    let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
    let fromIns := L1.posPnl - minU L1.posPnl M1.realizedPool
    let freeCap := H1.capital + L1.posPnl
    ∃ cClose cRealized m1 fW1 m2 fW2,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧
      (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      0 < (Market.readBytes m1.data).maxFrontBps.toNat ∧
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).posPnl = L1.posPnl ∧
      0 < L1.posPnl.toNat ∧
      cRealized.accts K.mktKey = some m2 ∧ cRealized.accts K.pflWKey = some fW2 ∧
      0 < fromIns.toNat ∧
      (Market.readBytes m2.data).insFronted = M1.insFronted + fromIns ∧
      0 < (Market.readBytes m2.data).insFronted.toNat ∧
      (PortfolioHeader.readBytes fW2.data).capital = freeCap ∧
      portfolioLayout.readSlotBytes fW2.data slotT.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ slotT.toNat →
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
          tokWFinal.splAmount = tokW0.splAmount + w ∧
          vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW2.data j.toNat) := by
  dsimp only
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K b front syscall
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, om1, ofW1, _, sd1, sm1, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_both_sides_commit_step b hNd hc0 hIxSz hd0 hfW0 hfLp0 hm0 hSz hMcSz hLen hOp
      front syscall hCpiFrame mcRet tail hMode hSide hMkt hQuoteOk H
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  have hDist10 : [K.dexKey, K.mktKey, K.pflWKey].Nodup :=
    nodup_of_map hDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]) (by simp)
  have hB10 : AgaveTxBounds c1 (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx :=
    agaveTxBounds_of_chainDataBounded c1 _ _ _ hc1 (by simp [op17Metas, MAX_TX_ACCOUNTS]) (by decide)
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, mM1Mag, mM1Dex, mM1St, mM1Id,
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
  have hSlotLt : (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS).toNat < 8 := by
    rcases hSide with h1 | h0
    · simp only [h1, ↓reduceIte]
      exact H.hiL
    · have hNe : (0 : UInt8) ≠ 1 := by decide
      simp only [h0, hNe, ↓reduceIte]
      exact H.hiS
  have hM1Act : (Market.readBytes m1.data).status = STATUS_ACTIVE :=
    (congrArg Market.status rM1).trans (mM1St.trans hM0Meta.2.2)
  have hFunded1 : PoolOrFrontFunded (Market.readBytes m1.data) :=
    rM1 ▸ Or.inr ⟨hPost1.2.2.2.2.2.2.2.2.2.1, hPost1.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t2, hDisp2, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, _, ofW2, sd2, sm2, sfW2,
      rD2, rM2, rHW2, rLW2, hSib2⟩, hFr2⟩ :=
    op10_refreshWinner_flat_funded_constructive c1 K.pid K.dexKey K.mktKey K.pflWKey d1 m1 fW1
      hB10 hDist10 hd1 hm1 hfW1 ⟨od1.trans hOwn.1, om1.trans hOwn.2.1, ofW1.trans hOwn.2.2⟩
      ⟨sd1.trans hSz.1, sm1.trans hSz.2.2.2, sfW1.trans hSz.2.1⟩
      ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans hD0Meta.1),
        (congrArg Market.magic rM1).trans (mM1Mag.trans hM0Meta.1),
        (congrArg PortfolioHeader.magic rHW1).trans hH1Meta.1⟩
      ⟨(congrArg Market.dex rM1).trans (mM1Dex.trans hM0Meta.2.1),
        (congrArg PortfolioHeader.dex rHW1).trans hH1Meta.2.1⟩
      hM1Act (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) hSlotLt
      (fun j hj => by
        rw [hSib1 j (Nat.lt_trans hj hSlotLt) (Nat.ne_of_lt hj), congrArg Market.marketId rM1, mM1Id]
        exact hFirst j hj)
      (by
        dsimp only
        rw [rLW1, rM1]
        exact ⟨hPost1.1, hPost1.2.1, hPost1.2.2.1, hPost1.2.2.2.1, hPost1.2.2.2.2.1,
          hPost1.2.2.2.2.2.1, hPost1.2.2.2.2.2.2.1, hPost1.2.2.2.2.2.2.2.1⟩)
      hFunded1 (rD1 ▸ rM1 ▸ rHW1 ▸ rLW1 ▸ hPost1.2.2.2.2.2.2.2.2.2.2.2.2)
  let c2 := commitTx c1 (op17Metas K.dexKey K.mktKey K.pflWKey) [] t2
  have hStep10 := CompiledTxStep.ofPermissionless (op := IxOp.refreshLeg) (isOffCurve := isOffCurve)
    (isProgPda := isProgPda) (allowedSigners := allowedSigners)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    hB10 hDisp2 rfl (by decide) (by decide)
  have hc2 : ChainDataBounded c2 :=
    cdb_update3_local hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have rD2' : Dex.readBytes d2.data = TypedLiveWinnerRealize.realizeD
      (postTradeDex H.D H.M H.HL H.HS H.LL H.LS)
      (postTradeMkt H.M H.HL H.HS H.LL H.LS fq)
      (postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot tail.offer.takerIsLong).posPnl := by
    rw [rD2, rD1, rM1, rLW1]
  have rHW2' : PortfolioHeader.readBytes fW2.data =
      { postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot tail.offer.takerIsLong with
        capital := (postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
          tail.offer.takerIsLong).capital + (postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq
          tail.sCore.slot tail.offer.takerIsLong).posPnl } := by
    rw [rHW2, rHW1, rLW1]
  have hSibAll : ∀ j, j < 8 → j ≠ (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS).toNat →
      portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j :=
    fun j hj hne => (hSib2 j hj hne).trans (hSib1 j hj hne)
  obtain ⟨hFromInsPos, hInsFrPos0⟩ := fronted_slice_pos
    hPost1.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.2
  have hInsFrEq : (Market.readBytes m2.data).insFronted =
      (postTradeMkt H.M H.HL H.HS H.LL H.LS fq).insFronted +
        ((postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot tail.offer.takerIsLong).posPnl -
        minU (postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot tail.offer.takerIsLong).posPnl
          (postTradeMkt H.M H.HL H.HS H.LL H.LS fq).realizedPool) := by
    rw [rM2, rM1, rLW1]
    rfl
  refine ⟨c1, c2, m1, fW1, m2, fW2, hStep10.toAT, hSpl.destOwner,
    hm1, hfW1, rM1, hM1Act, rM1 ▸ hPost1.2.2.2.2.2.2.2.2.2.1,
    rLW1 ▸ hPost1.2.2.2.1, congrArg Leg.posPnl rLW1, hPost1.2.2.2.2.2.2.2.2.1,
    hm2, hfW2, hFromInsPos, hInsFrEq, hInsFrEq.symm ▸ hInsFrPos0,
    congrArg PortfolioHeader.capital rHW2', rLW2, hSibAll, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hAt7, hd3, hfW3, htok3, hvlt3, hCap3, hTok3, hVlt3, hLegs3⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := c2) (d0 := d0) (d := d2) (fW0 := fW0) (fW := fW2)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) (w := w)
      hDistinct hTrailNd hTrailDisj hc2 rfl hd2 hfW2
      ((hFr2 K.tokWKey (kn 8 0) (kn 8 1) (kn 8 2)).trans
        ((hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0))
      ((hFr2 K.mintKey (kn 9 0) (kn 9 1) (kn 9 2)).trans
        ((hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0))
      ((hFr2 K.vaultKey (kn 10 0) (kn 10 1) (kn 10 2)).trans
        ((hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0))
      (fun r hr => by
        have hNot := hTrailDisj trailKeys[r] (List.getElem_mem hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFr2 _ hNot.1 hNot.2.1 hNot.2.2.1).trans
          ((hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans
            (hOpenSibs.2.2.1 r hr)))
      ⟨od2, ofW2⟩ ⟨sd2.trans (sd1.trans hSz.1), sfW2.trans (sfW1.trans hSz.2.1)⟩
      ⟨(congrArg Dex.magic rD2').trans (mD1Mag.trans hD0Meta.1),
        (congrArg Dex.quoteMint rD2').trans (mD1Mint.trans hD0Meta.2.1),
        (congrArg Dex.vaultPda rD2').trans (mD1Vlt.trans hD0Meta.2.2.1),
        (congrArg Dex.decimals rD2').trans (mD1Dec.trans hD0Meta.2.2.2.1),
        (congrArg Dex.vaultBump rD2').trans (mD1Bmp.trans hD0Meta.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW2').trans hH1Meta.1,
        (congrArg PortfolioHeader.dex rHW2').trans hH1Meta.2.1,
        (congrArg PortfolioHeader.owner rHW2').trans hH1Meta.2.2⟩
      rLW2 hSibAll hOpenSibs hSpl sigW hwPos (rHW2'.symm ▸ hwCap) (rHW2'.symm ▸ hwIm)
      (rHW2'.symm ▸ hwNoOv) (rD2'.symm ▸ hwTotCap) (rD2'.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨c3, d3, fW3, tokW3, vlt3,
    ⟨⟨f, sM, sC, cs, cs', t1, front, hProg, hMarshal, hAmmEntry, syscall, hDisp1, hEntry1, rfl⟩,
      hStep10, hStep7⟩,
    hAt7, hd3, hfW3, htok3, hvlt3,
    hCap3.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW2')),
    hTok3, hVlt3, hLegs3⟩

#print axioms winner_fronted_multiLeg_op23_op10_op7_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegChain."

end Percolator.Verify.TypedWinnerFrontedMultiLegChain
