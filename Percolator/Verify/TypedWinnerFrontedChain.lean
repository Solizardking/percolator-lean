import Percolator.Verify.TypedWinnerFrontedSetup
import Percolator.Verify.TypedWinnerPayoutSetup
import LeanSVM.Verify.Hygiene

/-!
End-to-end 3-transaction fronting-enabled winner-to-wallet theorem (Issue #162, reopens #144):
  1. Op 23 `TradeWithMatcher` against compiled `OracleAmmMatcher.entrypoint` (`mode = 1`,
     `takerIsLong = 1`) on a market with `maxFrontBps > 0` (e.g. `5000`) and `insFronted ≥ 0`
     (NO `maxFrontBps = 0` or `insFronted = 0` restriction!), closing the winning Long leg on a
     possibly multi-leg portfolio and leaving deferred `posPnl > 0` while the Short LP's loss
     replenishes fronting capacity.
  2. Op 10 `RefreshLeg` (permissionless, `signers = []`) realizing the winning PnL strictly through
     the **fronted branch** (`PoolOrFrontFunded`, `M1.maxFrontBps > 0`, `M1.insFronted` increases
     by `fromIns = pp - minU pp M1.realizedPool > 0`), crediting `capital += pp` and freeing the
     closed leg slot to `zeroLeg`.
  3. Op 7 `WithdrawCollateral` (PDA-signed SPL Token `TransferChecked` CPI) crediting exact
     `payout` into the trader's SPL token wallet on `commitTx`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledDeltas Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerFlat
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawMetas withdrawIx withdrawIx_size withdrawIx_op
  withdrawIx_amount op7_withdraw_constructive)
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne nodup_of_map)

/-- **Issue #162 Headline Theorem (Fronting-Enabled Callee-Linked Op 23 AMM Close → Op 10 Fronted
    Realize → Full-Profit Op 7 SPL Wallet Withdrawal)**:
    Allows arbitrary `maxFrontBps > 0` and `insFronted > 0` (NO `maxFrontBps = 0` or
    `insFronted = 0` restriction!), binds Tx 1 to the real callee-linked handler
    `oracleAmmCpiHandler K.matcherProgKey c0.slot` (deriving `OracleAmmMatcher.entrypoint` on the
    exact marshaled CPI invocation), chains `Core.dispatch` + `commitTx` across Op 23,
    permissionless Op 10 (fronted branch), and PDA-signed Op 7, and drains the **full** post-trade
    profit equation `payout = H1.capital + L1.posPnl` (`capital → 0`) into the trader-owned SPL
    token wallet (`tokW0.splOwner = K.ownerWKey`, `tokWFinal.splAmount = tokW0.splAmount + payout`). -/
theorem winner_fronted_op23_op10_op7_exact_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {ix23 : ByteArray} {sM sC : SvmState} {f : MatcherFront} {px fq : UInt64}
    (b : TxSlotBundle c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] ix23 K.pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
      K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup)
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
    (hMode : tail.offer.mode = 1) (hSide : tail.offer.takerIsLong = 1)
    (hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 1)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore)
    (hD0Meta : H.D.magic = MAGIC_DEX ∧ H.D.quoteMint = K.mintKey ∧ H.D.vaultPda = K.vaultKey ∧
      H.D.decimals = (Dex.readBytes d0.data).decimals ∧
      H.D.vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hM0Meta : H.M.magic = MAGIC_MARKET ∧ H.M.dex = K.dexKey ∧ H.M.status = STATUS_ACTIVE)
    (hH0Meta : H.HL.magic = MAGIC_PORTFOLIO ∧ H.HL.dex = K.dexKey ∧ H.HL.owner = K.ownerWKey)
    (hFirst : ∀ j < H.slotL.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ H.M.marketId)
    (hOtherFlat : ∀ j, j < 8 → j ≠ H.slotL.toNat →
      (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW0.data j).side = SIDE_FLAT)
    (hPost1 :
      let D1 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
      let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
      let H1 := postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
      let L1 := postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot
      L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = K.mktKey ∧
      L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
      0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
      M1.realizedPool.toNat < L1.posPnl.toNat ∧
      M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
      PayoutFits D1 M1 H1 L1.posPnl)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (hWdr :
      let D1 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
      let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
      let H1 := postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
      let L1 := postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot
      let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
      let payout := H1.capital + L1.posPnl
      H1.totalIm.toNat ≤ H1.totalLockedMm.toNat ∧
      payout.toNat ≤ D2.totalCapital.toNat ∧ payout.toNat ≤ D2.vaultBalance.toNat ∧
      payout.toNat ≤ vlt0.splAmount.toNat ∧ tokW0.splAmount.toNat + payout.toNat < 2 ^ 64)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let M1 := postTradeMkt H.M H.HL H.HS H.LL H.LS fq
    let H1 := postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
    let L1 := postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot
    let fromIns := L1.posPnl - minU L1.posPnl M1.realizedPool
    let payout := H1.capital + L1.posPnl
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        ix23 payout c0 cClose cRealized cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal ∧
      tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧
      (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      0 < (Market.readBytes m1.data).maxFrontBps.toNat ∧
      (portfolioLayout.readSlotBytes fW1.data H.slotL.toNat).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data H.slotL.toNat).posPnl = L1.posPnl ∧
      0 < L1.posPnl.toNat ∧
      cRealized.accts K.mktKey = some m2 ∧ cRealized.accts K.pflWKey = some fW2 ∧
      0 < fromIns.toNat ∧
      (Market.readBytes m2.data).insFronted = M1.insFronted + fromIns ∧
      0 < (Market.readBytes m2.data).insFronted.toNat ∧
      (PortfolioHeader.readBytes fW2.data).capital = payout ∧
      portfolioLayout.readSlotBytes fW2.data H.slotL.toNat = zeroLeg ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = tokW0.splAmount + payout ∧
      vltFinal.splAmount = vlt0.splAmount - payout := by
  dsimp only
  let payout := (postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot).capital +
    (postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot).posPnl
  have hPayoutPos : 0 < payout.toNat := by
    have hCapOv := hPost1.2.2.2.2.2.2.2.2.2.2.2.2.capital
    have hPnlPos := hPost1.2.2.2.2.2.2.2.2.1
    rw [show payout.toNat = _ from u64_add_toNat_noWrap hCapOv]
    omega
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K b front syscall
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, om1, ofW1, _, sd1, sm1, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_commit_step b hNd hc0 hIxSz hd0 hfW0 hfLp0 hm0 hSz hMcSz hLen hOp
      front syscall hCpiFrame mcRet tail hMode hSide hMkt hQuoteOk H
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  have hDist10 : [K.dexKey, K.mktKey, K.pflWKey].Nodup :=
    nodup_of_map hDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]) (by simp)
  have hB10 : AgaveTxBounds c1 (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx :=
    agaveTxBounds_of_chainDataBounded c1 _ _ _ hc1 (by simp [op17Metas, MAX_TX_ACCOUNTS]) (by decide)
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, mM1Mag, mM1Dex, mM1St, mM1Id,
      mH1Mag, mH1Dex, mH1Own⟩ := postTrade_meta_eq H.D H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot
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
        (congrArg PortfolioHeader.magic rHW1).trans (mH1Mag.trans hH0Meta.1)⟩
      ⟨(congrArg Market.dex rM1).trans (mM1Dex.trans hM0Meta.2.1),
        (congrArg PortfolioHeader.dex rHW1).trans (mH1Dex.trans hH0Meta.2.1)⟩
      hM1Act H.slotL H.hiL
      (fun j hj => by
        rw [hSib1 j (Nat.lt_trans hj H.hiL) (Nat.ne_of_lt hj), congrArg Market.marketId rM1, mM1Id]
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
  have htok2 : c2.accts K.tokWKey = some tokW0 :=
    (hFr2 K.tokWKey (kn 8 0) (kn 8 1) (kn 8 2)).trans
      ((hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0)
  have hmnt2 : c2.accts K.mintKey = some mnt0 :=
    (hFr2 K.mintKey (kn 9 0) (kn 9 1) (kn 9 2)).trans
      ((hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0)
  have hvlt2 : c2.accts K.vaultKey = some vlt0 :=
    (hFr2 K.vaultKey (kn 10 0) (kn 10 1) (kn 10 2)).trans
      ((hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0)
  have hDist7 : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey].Nodup :=
    nodup_of_map hDistinct (idxs := [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩,
      ⟨8, by simp⟩, ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩]) (by simp)
  have hB7 : AgaveTxBounds c2 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey) [K.ownerWKey] (withdrawIx payout) :=
    agaveTxBounds_of_chainDataBounded c2 _ _ _ hc2 (by simp [withdrawMetas, MAX_TX_ACCOUNTS])
      (by simp [withdrawIx_size, PACKET_DATA_SIZE])
  have rD2' : Dex.readBytes d2.data = TypedLiveWinnerRealize.realizeD
      (postTradeDex H.D H.M H.HL H.HS H.LL H.LS)
      (postTradeMkt H.M H.HL H.HS H.LL H.LS fq)
      (postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot).posPnl := by
    rw [rD2, rD1, rM1, rLW1]
  have rHW2' : PortfolioHeader.readBytes fW2.data =
      { postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot with
        capital := (postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot).capital +
          (postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot).posPnl } := by
    rw [rHW2, rHW1, rLW1]
  obtain ⟨t3, hDisp3, hSt3, _, d3, fW3, vlt3, tokW3, hd3, hfW3, hvlt3, htok3,
      _, _, _, _, _, _, _, _, _, _, hCap3, hVlt3, hTok3⟩ :=
    op7_withdraw_constructive c2 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey d2 fW2 tokW0 mnt0 vlt0 (withdrawIx payout) payout hB7 hDist7
      hd2 hfW2 htok2 hmnt2 hvlt2 (withdrawIx_op payout) (by simp [withdrawIx_size])
      (withdrawIx_amount payout) hPayoutPos ⟨od2, ofW2⟩
      ⟨sd2.trans (sd1.trans hSz.1), sfW2.trans (sfW1.trans hSz.2.1)⟩
      ⟨(congrArg Dex.magic rD2').trans (mD1Mag.trans hD0Meta.1),
        (congrArg PortfolioHeader.magic rHW2').trans (mH1Mag.trans hH0Meta.1)⟩
      ⟨(congrArg PortfolioHeader.dex rHW2').trans (mH1Dex.trans hH0Meta.2.1),
        (congrArg PortfolioHeader.owner rHW2').trans (mH1Own.trans hH0Meta.2.2)⟩
      hSpl.tokId ((congrArg Dex.quoteMint rD2').trans (mD1Mint.trans hD0Meta.2.1))
      ((congrArg Dex.vaultPda rD2').trans (mD1Vlt.trans hD0Meta.2.2.1))
      (fun j hj => by
        change (portfolioLayout.readSlotBytes fW2.data j.toNat).active = 0 ∨
          (portfolioLayout.readSlotBytes fW2.data j.toNat).side = SIDE_FLAT
        by_cases he : j.toNat = H.slotL.toNat
        · left
          rw [he, rLW2]
          rfl
        · rw [hSib2 j.toNat hj he, hSib1 j.toNat hj he]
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
      (hSpl.mintDec.trans ((congrArg Dex.decimals rD2').trans (mD1Dec.trans hD0Meta.2.2.2.1)).symm)
      hSpl.vaultSt hSpl.destSt hSpl.vaultMint hSpl.destMint hSpl.vaultNN hSpl.destNN hSpl.vaultAuth
      hWdr.2.2.2.1 hWdr.2.2.2.2
      (((congrArg Dex.vaultBump rD2').trans (mD1Bmp.trans hD0Meta.2.2.2.2)).symm ▸ hSpl.pda)
      hSpl.offCurve hSpl.vaultDelegate
  let c3 := commitTx c2 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
    K.vaultKey K.tokProgKey) [K.ownerWKey] t3
  have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
        K.tokProgKey) [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral c2 c3 :=
    ⟨hSt3 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW,
      hB7, by simp [withdrawIx_size], withdrawIx_op payout, ⟨t3, hDisp3, rfl⟩⟩
  obtain ⟨hFromInsPos, hInsFrPos0⟩ := fronted_slice_pos
    hPost1.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.1 hPost1.2.2.2.2.2.2.2.2.2.2.2.2
  have hInsFrEq : (Market.readBytes m2.data).insFronted =
      (postTradeMkt H.M H.HL H.HS H.LL H.LS fq).insFronted +
        ((postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot).posPnl -
        minU (postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot).posPnl
          (postTradeMkt H.M H.HL H.HS H.LL H.LS fq).realizedPool) := by
    rw [rM2, rM1, rLW1]
    rfl
  have hCapZero : (PortfolioHeader.readBytes fW3.data).capital = 0 :=
    (hCap3.trans (congrArg (· - payout) (congrArg PortfolioHeader.capital rHW2'))).trans (UInt64.sub_self _)
  refine ⟨c1, c2, c3, m1, fW1, m2, fW2, d3, fW3, tokW3, vlt3,
    ⟨⟨f, sM, sC, cs, cs', t1, front, hProg, hMarshal, hAmmEntry, syscall, hDisp1, hEntry1, rfl⟩,
      hStep10, hStep7⟩,
    hStep10.toAT, hStep7.toAT, hSpl.destOwner,
    hm1, hfW1, rM1, hM1Act, rM1 ▸ hPost1.2.2.2.2.2.2.2.2.2.1,
    rLW1 ▸ hPost1.2.2.2.1, congrArg Leg.posPnl rLW1, hPost1.2.2.2.2.2.2.2.2.1,
    hm2, hfW2, hFromInsPos, hInsFrEq, hInsFrEq.symm ▸ hInsFrPos0,
    congrArg PortfolioHeader.capital rHW2', rLW2,
    hd3, hfW3, htok3, hvlt3, hCapZero, hTok3, hVlt3⟩

#print axioms winner_fronted_op23_op10_op7_exact_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedChain."

end Percolator.Verify.TypedWinnerFrontedChain
