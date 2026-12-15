import Percolator.Verify.AbstractWinnerFrontedDirectChain
import LeanSVM.Verify.Hygiene

/-!
Headline 3-tx fronting-enabled winner-to-wallet theorem (`winner_fronted_op23_op10_op7_exact_chain`,
Issue #162) and shared `op23_op10_fronted_prefix` lemma for Issue #168.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerFlat
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawMetas withdrawIx withdrawIx_size withdrawIx_op
  withdrawIx_amount op7_withdraw_constructive)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne nodup_of_map)

/-- Shared 2-tx prefix: callee-linked Op 23 AMM close (`mode = 1`, `takerIsLong = 1`) →
    permissionless fronted Op 10 `RefreshLeg`, yielding post-realization chain `cRealized`. -/
theorem op23_op10_fronted_prefix
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 : ChainAcct} {ix23 : ByteArray} {px fq : UInt64}
    (P : Op23ClosePre K c0 d0 m0 fW0 fLp0 ix23 px fq)
    (hLong : P.tail.offer.takerIsLong = 1)
    (hFirst : ∀ j < P.H.slotL.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ P.H.M.marketId)
    (hPost1 :
      let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
      let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
      let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
      let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧
      L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
      0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧ M1.realizedPool.toNat < L1.posPnl.toNat ∧
      M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
      PayoutFits D1 M1 H1 L1.posPnl) :
    let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
    let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
    let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
    let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
    let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
    let fromIns := L1.posPnl - minU L1.posPnl M1.realizedPool
    ∃ cClose cRealized m1 fW1 d2 m2 fW2,
      Op23CalleeLinkedStep K ix23 c0 cClose ∧
      CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cClose cRealized ∧
      ChainDataBounded cRealized ∧ cRealized.slot = c0.slot ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧ (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      0 < (Market.readBytes m1.data).maxFrontBps.toNat ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotL.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data P.H.slotL.toNat).posPnl = L1.posPnl ∧
      cRealized.accts K.dexKey = some d2 ∧ cRealized.accts K.mktKey = some m2 ∧
      cRealized.accts K.pflWKey = some fW2 ∧
      (d2.owner = K.pid ∧ fW2.owner = K.pid) ∧
      (d2.data.size = Dex.size.toNat ∧ fW2.data.size = portfolioLayout.totalSize.toNat) ∧
      Dex.readBytes d2.data = D2 ∧
      PortfolioHeader.readBytes fW2.data = { H1 with capital := H1.capital + L1.posPnl } ∧
      portfolioLayout.readSlotBytes fW2.data P.H.slotL.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ P.H.slotL.toNat →
        portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      0 < fromIns.toNat ∧ (Market.readBytes m2.data).insFronted = M1.insFronted + fromIns ∧
      0 < (Market.readBytes m2.data).insFronted.toNat ∧
      (∀ k, k ≠ K.dexKey → k ≠ K.mktKey → k ≠ K.pflWKey → k ≠ K.lpPflKey → k ≠ K.matcherCtxKey →
        cRealized.accts k = c0.accts k) := by
  dsimp only
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K P.b P.front P.syscall
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, om1, ofW1, _, sd1, sm1, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_both_sides_commit_step P.b P.hNd P.hc0 P.hIxSz P.hd0 P.hfW0 P.hfLp0 P.hm0
      P.hSz P.hMcSz P.hLen P.hOp P.front P.syscall P.hCpiFrame P.mcRet P.tail P.hMode (Or.inl hLong)
      P.hMkt P.hQuoteOk P.H
  simp only [postTradeTakerHdr, postTradeTakerLeg, hLong, ↓reduceIte] at rHW1 rLW1 hSib1
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  have hDist10 : [K.dexKey, K.mktKey, K.pflWKey].Nodup :=
    nodup_of_map P.hDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]) (by simp)
  have hB10 : AgaveTxBounds c1 (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx :=
    agaveTxBounds_of_chainDataBounded c1 _ _ _ hc1 (by simp [op17Metas, MAX_TX_ACCOUNTS]) (by decide)
  obtain ⟨mD1Mag, _, _, _, _, mM1Mag, mM1Dex, mM1St, mM1Id, mH1Mag, mH1Dex, _, _, _, _⟩ :=
    postTrade_meta_eq P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
  have hH0 : P.H.HL.magic = MAGIC_PORTFOLIO ∧ P.H.HL.dex = K.dexKey ∧ P.H.HL.owner = K.ownerWKey := by
    have h := P.hH0Meta
    simpa only [hLong, ↓reduceIte] using h
  have hM1Act : (Market.readBytes m1.data).status = STATUS_ACTIVE :=
    (congrArg Market.status rM1).trans (mM1St.trans P.hM0Meta.2.2)
  have hFunded1 : PoolOrFrontFunded (Market.readBytes m1.data) :=
    rM1 ▸ Or.inr ⟨hPost1.2.2.2.2.2.2.2.2.2.1, hPost1.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t2, hDisp2, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, _, ofW2, sd2, sm2, sfW2,
      rD2, rM2, rHW2, rLW2, hSib2⟩, hFr2⟩ :=
    op10_refreshWinner_flat_funded_constructive c1 K.pid K.dexKey K.mktKey K.pflWKey d1 m1 fW1
      hB10 hDist10 hd1 hm1 hfW1 ⟨od1.trans P.hOwn.1, om1.trans P.hOwn.2.1, ofW1.trans P.hOwn.2.2⟩
      ⟨sd1.trans P.hSz.1, sm1.trans P.hSz.2.2.2, sfW1.trans P.hSz.2.1⟩
      ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans P.hD0Meta.1),
        (congrArg Market.magic rM1).trans (mM1Mag.trans P.hM0Meta.1),
        (congrArg PortfolioHeader.magic rHW1).trans (mH1Mag.trans hH0.1)⟩
      ⟨(congrArg Market.dex rM1).trans (mM1Dex.trans P.hM0Meta.2.1),
        (congrArg PortfolioHeader.dex rHW1).trans (mH1Dex.trans hH0.2.1)⟩
      hM1Act P.H.slotL P.H.hiL
      (fun j hj => by
        rw [hSib1 j (Nat.lt_trans hj P.H.hiL) (Nat.ne_of_lt hj), congrArg Market.marketId rM1, mM1Id]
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
  obtain ⟨hFromInsPos, hInsFrPos0⟩ := fronted_slice_pos
    hPost1.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.2
  have hInsFrEq : (Market.readBytes m2.data).insFronted =
      (postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq).insFronted +
        ((postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot).posPnl -
        minU (postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot).posPnl
          (postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq).realizedPool) := by
    rw [rM2, rM1, rLW1]
    rfl
  exact ⟨c1, c2, m1, fW1, d2, m2, fW2,
    ⟨P.f, P.sM, P.sC, cs, cs', t1, P.front, hProg, hMarshal, hAmmEntry, P.syscall, hDisp1, hEntry1, rfl⟩,
    hStep10, cdb_update3_local hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2, rfl,
    hm1, hfW1, rM1, hM1Act, rM1 ▸ hPost1.2.2.2.2.2.2.2.2.2.1, rLW1 ▸ hPost1.2.2.2.1,
    congrArg Leg.posPnl rLW1, hd2, hm2, hfW2,
    ⟨od2, ofW2⟩,
    ⟨sd2.trans (sd1.trans P.hSz.1), sfW2.trans (sfW1.trans P.hSz.2.1)⟩,
    by rw [rD2, rD1, rM1, rLW1], by rw [rHW2, rHW1, rLW1], rLW2,
    fun j hj hne => (hSib2 j hj hne).trans (hSib1 j hj hne),
    hFromInsPos, hInsFrEq, hInsFrEq.symm ▸ hInsFrPos0,
    fun k h0 h1 h2 h3 h4 => (hFr2 k h0 h1 h2).trans (hFr1 k h0 h2 h3 h4 h1)⟩

/-- **Issue #162 Headline Theorem (Fronting-Enabled Callee-Linked Op 23 AMM Close → Op 10 Fronted
    Realize → Full-Profit Op 7 SPL Wallet Withdrawal)**. -/
theorem winner_fronted_op23_op10_op7_exact_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {ix23 : ByteArray} {px fq : UInt64}
    (P : Op23ClosePre K c0 d0 m0 fW0 fLp0 ix23 px fq)
    (hLong : P.tail.offer.takerIsLong = 1)
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hFirst : ∀ j < P.H.slotL.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ P.H.M.marketId)
    (hOtherFlat : ∀ j, j < 8 → j ≠ P.H.slotL.toNat →
      (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).side = SIDE_FLAT)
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
    (hWdr :
      let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
      let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
      let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
      let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
      let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
      let payout := H1.capital + L1.posPnl
      H1.totalIm.toNat ≤ H1.totalLockedMm.toNat ∧
      payout.toNat ≤ D2.totalCapital.toNat ∧ payout.toNat ≤ D2.vaultBalance.toNat ∧
      payout.toNat ≤ vlt0.splAmount.toNat ∧ tokW0.splAmount.toNat + payout.toNat < 2 ^ 64)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
    let H1 := postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
    let L1 := postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
    let fromIns := L1.posPnl - minU L1.posPnl M1.realizedPool
    let payout := H1.capital + L1.posPnl
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        ix23 payout c0 cClose cRealized cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal ∧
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
      (PortfolioHeader.readBytes fW2.data).capital = payout ∧
      portfolioLayout.readSlotBytes fW2.data P.H.slotL.toNat = zeroLeg ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = tokW0.splAmount + payout ∧ vltFinal.splAmount = vlt0.splAmount - payout := by
  dsimp only
  let payout := (postTradeHdrL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot).capital +
    (postTradeLegL P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot).posPnl
  have hPayoutPos : 0 < payout.toNat := by
    have hCapOv := hPost1.2.2.2.2.2.2.2.2.2.2.2.2.capital
    have hPnlPos := hPost1.2.2.2.2.2.2.2.2.1
    rw [show payout.toNat = _ from u64_add_toNat_noWrap hCapOv]
    omega
  obtain ⟨c1, c2, m1, fW1, d2, m2, fW2, hOp23, hStep10, hc2, _, hm1, hfW1, rM1, hM1Act, hMb1,
      hSide1, hPnl1, hd2, hm2, hfW2, hOwn2, hSz2, rD2', rHW2', rLW2, hSibAll,
      hFromInsPos, hInsFrEq, hInsFrPos, hFrAll⟩ :=
    op23_op10_fronted_prefix K P hLong hFirst hPost1
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne P.hDistinct (i := i) (j := j) hi hj hne
  have hH0 : P.H.HL.magic = MAGIC_PORTFOLIO ∧ P.H.HL.dex = K.dexKey ∧ P.H.HL.owner = K.ownerWKey := by
    have h := P.hH0Meta
    simpa only [hLong, ↓reduceIte] using h
  have hDist7 : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey].Nodup :=
    nodup_of_map P.hDistinct (idxs := [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩,
      ⟨8, by simp⟩, ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩]) (by simp)
  have hB7 : AgaveTxBounds c2 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey) [K.ownerWKey] (withdrawIx payout) :=
    agaveTxBounds_of_chainDataBounded c2 _ _ _ hc2 (by simp [withdrawMetas, MAX_TX_ACCOUNTS])
      (by simp [withdrawIx_size, PACKET_DATA_SIZE])
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, _, _, _, _, mH1Mag, mH1Dex, mH1Own, _, _, _⟩ :=
    postTrade_meta_eq P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot
  obtain ⟨t3, hDisp3, hSt3, _, d3, fW3, vlt3, tokW3, hd3, hfW3, hvlt3, htok3,
      _, _, _, _, _, _, _, _, _, _, hCap3, hVlt3, hTok3⟩ :=
    op7_withdraw_constructive c2 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey d2 fW2 tokW0 mnt0 vlt0 (withdrawIx payout) payout hB7 hDist7
      hd2 hfW2 ((hFrAll K.tokWKey (kn 8 0) (kn 8 1) (kn 8 2) (kn 8 4) (kn 8 6)).trans htok0)
      ((hFrAll K.mintKey (kn 9 0) (kn 9 1) (kn 9 2) (kn 9 4) (kn 9 6)).trans hmnt0)
      ((hFrAll K.vaultKey (kn 10 0) (kn 10 1) (kn 10 2) (kn 10 4) (kn 10 6)).trans hvlt0)
      (withdrawIx_op payout) (by simp [withdrawIx_size]) (withdrawIx_amount payout) hPayoutPos
      hOwn2 hSz2
      ⟨(congrArg Dex.magic rD2').trans (mD1Mag.trans P.hD0Meta.1),
        (congrArg PortfolioHeader.magic rHW2').trans (mH1Mag.trans hH0.1)⟩
      ⟨(congrArg PortfolioHeader.dex rHW2').trans (mH1Dex.trans hH0.2.1),
        (congrArg PortfolioHeader.owner rHW2').trans (mH1Own.trans hH0.2.2)⟩
      hSpl.tokId ((congrArg Dex.quoteMint rD2').trans (mD1Mint.trans P.hD0Meta.2.1))
      ((congrArg Dex.vaultPda rD2').trans (mD1Vlt.trans P.hD0Meta.2.2.1))
      (fun j hj => by
        change (portfolioLayout.readSlotBytes fW2.data j.toNat).active = 0 ∨
          (portfolioLayout.readSlotBytes fW2.data j.toNat).side = SIDE_FLAT
        by_cases he : j.toNat = P.H.slotL.toNat
        · exact Or.inl (by
            rw [he, rLW2]
            rfl)
        · rw [hSibAll j.toNat hj he]
          exact hOtherFlat j.toNat hj he)
      (show payout.toNat ≤ (PortfolioHeader.readBytes fW2.data).capital.toNat from rHW2'.symm ▸ Nat.le_refl _)
      (show ((PortfolioHeader.readBytes fW2.data).capital.toNat - payout.toNat) +
        (PortfolioHeader.readBytes fW2.data).totalLockedMm.toNat < 2 ^ 64 from
        rHW2'.symm ▸ (Nat.sub_self payout.toNat ▸ Nat.zero_add _ ▸ UInt64.toNat_lt _))
      (show (PortfolioHeader.readBytes fW2.data).totalIm.toNat ≤
        ((PortfolioHeader.readBytes fW2.data).capital.toNat - payout.toNat) +
          (PortfolioHeader.readBytes fW2.data).totalLockedMm.toNat from
        rHW2'.symm ▸ (Nat.sub_self payout.toNat ▸ Nat.zero_add _ ▸ hWdr.1))
      (show payout.toNat ≤ (Dex.readBytes d2.data).totalCapital.toNat from rD2'.symm ▸ hWdr.2.1)
      (show payout.toNat ≤ (Dex.readBytes d2.data).vaultBalance.toNat from rD2'.symm ▸ hWdr.2.2.1)
      hSpl.splOwn hSpl.splSz hSpl.mintInit
      (hSpl.mintDec.trans ((congrArg Dex.decimals rD2').trans (mD1Dec.trans P.hD0Meta.2.2.2.1)).symm)
      hSpl.vaultSt hSpl.destSt hSpl.vaultMint hSpl.destMint hSpl.vaultNN hSpl.destNN hSpl.vaultAuth
      hWdr.2.2.2.1 hWdr.2.2.2.2
      (((congrArg Dex.vaultBump rD2').trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)).symm ▸ hSpl.pda)
      hSpl.offCurve hSpl.vaultDelegate
  let c3 := commitTx c2 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
    K.vaultKey K.tokProgKey) [K.ownerWKey] t3
  have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
      [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral c2 c3 :=
    ⟨hSt3 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW,
      hB7, by simp [withdrawIx_size], withdrawIx_op payout, ⟨t3, hDisp3, rfl⟩⟩
  exact ⟨c1, c2, c3, m1, fW1, m2, fW2, d3, fW3, tokW3, vlt3, ⟨hOp23, hStep10, hStep7⟩,
    hStep10.toAT, hStep7.toAT, hSpl.destOwner, hm1, hfW1, rM1, hM1Act, hMb1, hSide1, hPnl1,
    hPost1.2.2.2.2.2.2.2.2.1, hm2, hfW2, hFromInsPos, hInsFrEq, hInsFrPos,
    congrArg PortfolioHeader.capital rHW2', rLW2, hd3, hfW3, htok3, hvlt3,
    (hCap3.trans (congrArg (· - payout) (congrArg PortfolioHeader.capital rHW2'))).trans (UInt64.sub_self _),
    hTok3, hVlt3⟩

#print axioms winner_fronted_op23_op10_op7_exact_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedChain."

end Percolator.Verify.AbstractWinnerFrontedChain
