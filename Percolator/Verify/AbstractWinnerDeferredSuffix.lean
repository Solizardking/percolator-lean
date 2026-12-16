import Percolator.Verify.AbstractWinnerFrontedDirectChain
import Percolator.Verify.AbstractLiveWinnerSeq
import LeanSVM.Verify.Hygiene

/-!
Shared deferred-realization suffix (`deferred_losers_op10_op7_suffix`) for Issues #172 and #173:
from ANY post-Op-23 chain `cClose` with a flattened deferred winner slot (`posPnl > 0`, without
requiring `M1` to be funded at `cClose`), executes arbitrary intervening permissionless Op 10 loser
refreshes (`CompiledTxSeq`) until `MPre10` becomes funded (`PoolOrFrontFunded MPre10`), realizes exact
`posPnl` into `capital` via Op 10 (`RefreshLeg`), and withdraws ANY partial `w > 0` via Op 7.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerDeferredSuffix

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractLiqMultiFinalA (solventD solventM)
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.AbstractLiveWinnerFlat Percolator.Verify.AbstractLiveWinnerSeq
open Percolator.Verify.AbstractWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawIx)
open Percolator.Verify.AbstractWithdrawOpenMultiLeg (withdrawMultiMetas)
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne nodup_of_map)

/-- Transports `SolventLosersReady` across any chain agreement on `losers.map Prod.fst`. -/
theorem solventLosers_congr_chain {pid dexKey mktKey : Pubkey} {c c' : Chain}
    {D Dend : Dex} {M Mend : Market} {losers : List (Pubkey × UInt64)}
    (h : SolventLosersReady pid dexKey mktKey c D M losers Dend Mend)
    (hEq : ∀ k ∈ losers.map Prod.fst, c'.accts k = c.accts k) :
    SolventLosersReady pid dexKey mktKey c' D M losers Dend Mend := by
  induction h with
  | nil D M => exact .nil D M
  | cons hNeD hNeM hFresh hLookup hOwn hSz hRec hLoss hBurnAll _ ih =>
    exact .cons hNeD hNeM hFresh ((hEq _ (by simp)).trans hLookup) hOwn hSz hRec hLoss hBurnAll
      (ih fun k hk => hEq k (by simp [hk]))

/-- Dex and Market metadata preservation across `SolventLosersReady`. -/
theorem solventLosers_meta_eq {pid dexKey mktKey : Pubkey} {c : Chain}
    {D Dend : Dex} {M Mend : Market} {losers : List (Pubkey × UInt64)}
    (h : SolventLosersReady pid dexKey mktKey c D M losers Dend Mend) :
    Dend.magic = D.magic ∧ Dend.quoteMint = D.quoteMint ∧ Dend.vaultPda = D.vaultPda ∧
    Dend.decimals = D.decimals ∧ Dend.vaultBump = D.vaultBump ∧
    Mend.magic = M.magic ∧ Mend.dex = M.dex ∧ Mend.status = M.status ∧
    Mend.marketId = M.marketId := by
  have stepD (D0 : Dex) (H0 : PortfolioHeader) (L0 : Leg) (M0 : Market) :
      let D' := solventD D0 H0 L0 M0
      D'.magic = D0.magic ∧ D'.quoteMint = D0.quoteMint ∧ D'.vaultPda = D0.vaultPda ∧
      D'.decimals = D0.decimals ∧ D'.vaultBump = D0.vaultBump := by
    unfold solventD AbstractWindDownLosingLeg.waterfallD AbstractWindDownLosingLeg.creditedD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have stepM (H0 : PortfolioHeader) (L0 : Leg) (M0 : Market) :
      let M' := solventM H0 L0 M0
      M'.magic = M0.magic ∧ M'.dex = M0.dex ∧ M'.status = M0.status ∧ M'.marketId = M0.marketId := by
    unfold solventM AbstractWindDownLosingLeg.waterfallM AbstractWindDownLosingLeg.creditedM
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1.trans (stepD _ _ _ _).1, ih.2.1.trans (stepD _ _ _ _).2.1,
      ih.2.2.1.trans (stepD _ _ _ _).2.2.1, ih.2.2.2.1.trans (stepD _ _ _ _).2.2.2.1,
      ih.2.2.2.2.1.trans (stepD _ _ _ _).2.2.2.2,
      ih.2.2.2.2.2.1.trans (stepM _ _ _).1, ih.2.2.2.2.2.2.1.trans (stepM _ _ _).2.1,
      ih.2.2.2.2.2.2.2.1.trans (stepM _ _ _).2.2.1,
      ih.2.2.2.2.2.2.2.2.trans (stepM _ _ _).2.2.2⟩

/-- Post-Op-23 pre-state bundle for `deferred_losers_op10_op7_suffix` (shared by #172 and #173). -/
structure DeferredSuffixPre (K : WinnerFrontedKeys) (c0 cClose : Chain)
    (d0 d1 m1 fW0 fW1 tokW0 mnt0 vlt0 : ChainAcct) (trailKeys : List Pubkey)
    (mktAcct : Nat → ChainAcct) (losers : List (Pubkey × UInt64))
    (DPre10 : Dex) (MPre10 : Market) (slotT : UInt64) : Prop where
  hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
    K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup
  hTrailNd : trailKeys.Nodup
  hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
    K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey]
  hLosersDisj : ∀ k ∈ losers.map Prod.fst,
    k ∉ [K.pflWKey, K.tokWKey, K.mintKey, K.vaultKey] ∧ k ∉ trailKeys
  hc1 : ChainDataBounded cClose
  hSlot1 : cClose.slot = c0.slot
  hd1 : cClose.accts K.dexKey = some d1
  hm1 : cClose.accts K.mktKey = some m1
  hfW1 : cClose.accts K.pflWKey = some fW1
  htok1 : cClose.accts K.tokWKey = some tokW0
  hmnt1 : cClose.accts K.mintKey = some mnt0
  hvlt1 : cClose.accts K.vaultKey = some vlt0
  hmkt1 : ∀ r (hr : r < trailKeys.length), cClose.accts trailKeys[r] = some (mktAcct r)
  hOwn1 : d1.owner = K.pid ∧ m1.owner = K.pid ∧ fW1.owner = K.pid
  hSz1 : d1.data.size = Dex.size.toNat ∧ m1.data.size = Market.size.toNat ∧
    fW1.data.size = portfolioLayout.totalSize.toNat
  hDMeta1 : (Dex.readBytes d1.data).magic = MAGIC_DEX ∧
    (Dex.readBytes d1.data).quoteMint = K.mintKey ∧ (Dex.readBytes d1.data).vaultPda = K.vaultKey ∧
    (Dex.readBytes d1.data).decimals = (Dex.readBytes d0.data).decimals ∧
    (Dex.readBytes d1.data).vaultBump = (Dex.readBytes d0.data).vaultBump
  hMMeta1 : (Market.readBytes m1.data).magic = MAGIC_MARKET ∧
    (Market.readBytes m1.data).dex = K.dexKey ∧ (Market.readBytes m1.data).status = STATUS_ACTIVE
  hHMeta1 : (PortfolioHeader.readBytes fW1.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes fW1.data).dex = K.dexKey ∧
    (PortfolioHeader.readBytes fW1.data).owner = K.ownerWKey
  hIdxLt : slotT.toNat < 8
  hFirst : ∀ j < slotT.toNat, (portfolioLayout.readSlotBytes fW0.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes fW0.data j).marketId ≠ (Market.readBytes m1.data).marketId
  hFlat1 : let L1 := portfolioLayout.readSlotBytes fW1.data slotT.toNat
    L1.active ≠ 0 ∧ L1.marketId = (Market.readBytes m1.data).marketId ∧ L1.market = K.mktKey ∧
    L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0
  hSib1 : ∀ j, j < 8 → j ≠ slotT.toNat →
    portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j
  hOpenSibs : OpenSiblingLegsPre c0 K fW0 slotT trailKeys mktAcct
  hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0
  hLosers : SolventLosersReady K.pid K.dexKey K.mktKey cClose
    (Dex.readBytes d1.data) (Market.readBytes m1.data) losers DPre10 MPre10
  hFunded10 : PoolOrFrontFunded MPre10
  hFits10 : PayoutFits DPre10 MPre10 (PortfolioHeader.readBytes fW1.data)
    (portfolioLayout.readSlotBytes fW1.data slotT.toNat).posPnl

/-- Shared deferred suffix (`cClose -> loser refreshes -> Op 10 -> Op 7`), without assuming `M1`
    is funded at `cClose`. Funding `PoolOrFrontFunded MPre10` is required ONLY at `cPre10`. -/
theorem deferred_losers_op10_op7_suffix
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 cClose : Chain} {d0 d1 m1 fW0 fW1 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct}
    {losers : List (Pubkey × UInt64)} {DPre10 : Dex} {MPre10 : Market} {slotT : UInt64}
    (S : DeferredSuffixPre K c0 cClose d0 d1 m1 fW0 fW1 tokW0 mnt0 vlt0 trailKeys mktAcct
      losers DPre10 MPre10 slotT)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let H1 := PortfolioHeader.readBytes fW1.data
    let L1 := portfolioLayout.readSlotBytes fW1.data slotT.toNat
    let D2 := AbstractLiveWinnerRealize.realizeD DPre10 MPre10 L1.posPnl
    let M2 := AbstractLiveWinnerRealize.realizeM MPre10 L1.posPnl
    let freeCap := H1.capital + L1.posPnl
    ∃ cPre10 cRealized mPre10 m2 fW2,
      CompiledTxSeq K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps K.dexKey K.mktKey losers) cClose cPre10 ∧
      CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cPre10 cRealized ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cPre10 ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cPre10 cRealized ∧
      cPre10.accts K.mktKey = some mPre10 ∧ cPre10.accts K.pflWKey = some fW1 ∧
      Market.readBytes mPre10.data = MPre10 ∧ PoolOrFrontFunded (Market.readBytes mPre10.data) ∧
      cRealized.accts K.mktKey = some m2 ∧ cRealized.accts K.pflWKey = some fW2 ∧
      Market.readBytes m2.data = M2 ∧ PortfolioHeader.readBytes fW2.data = { H1 with capital := freeCap } ∧
      portfolioLayout.readSlotBytes fW2.data slotT.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ slotT.toNat →
        portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      ∀ w : UInt64, 0 < w.toNat → w.toNat ≤ freeCap.toNat →
        H1.totalIm.toNat ≤ (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat →
        (freeCap.toNat - w.toNat) + H1.totalLockedMm.toNat < 2 ^ 64 →
        w.toNat ≤ D2.totalCapital.toNat → w.toNat ≤ D2.vaultBalance.toNat →
        w.toNat ≤ vlt0.splAmount.toNat → tokW0.splAmount.toNat + w.toNat < 2 ^ 64 →
        ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
          CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
            matcherIxGuard (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
              K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w)
            IxOp.withdrawCollateral cRealized cFinal ∧
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
            cRealized cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = freeCap - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW2.data j.toNat) := by
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne S.hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨cPre, dPre, mPre, hLosersSeq, hcPre, hSlotPre, hdPre, hmPre, odPre, omPre,
      sdPre, smPre, rdPre, rmPre, hFrPre⟩ :=
    refresh_losers_exact_trace K.pid K.dexKey K.mktKey (kn 0 1) S.hLosers S.hc1 S.hd1 S.hm1
      ⟨S.hOwn1.1, S.hOwn1.2.1⟩ ⟨S.hSz1.1, S.hSz1.2.1⟩ rfl rfl
  have notInL {k : Pubkey} (hk : k ∈ [K.pflWKey, K.tokWKey, K.mintKey, K.vaultKey]) :
      k ∉ losers.map Prod.fst := fun hm => (S.hLosersDisj k hm).1 hk
  have hfWPre : cPre.accts K.pflWKey = some fW1 :=
    (hFrPre K.pflWKey (kn 2 0) (kn 2 1) (notInL (by simp))).trans S.hfW1
  have hLosMeta := solventLosers_meta_eq S.hLosers
  have hDist10 : [K.dexKey, K.mktKey, K.pflWKey].Nodup :=
    nodup_of_map S.hDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]) (by simp)
  have hB10 : AgaveTxBounds cPre (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx :=
    agaveTxBounds_of_chainDataBounded cPre _ _ _ hcPre (by simp [op17Metas, MAX_TX_ACCOUNTS]) (by decide)
  obtain ⟨t2, hDisp2, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, _, ofW2, sd2, sm2, sfW2,
      rD2, rM2, rHW2, rLW2, hSib2⟩, hFr2⟩ :=
    op10_refreshWinner_flat_funded_constructive cPre K.pid K.dexKey K.mktKey K.pflWKey dPre mPre fW1
      hB10 hDist10 hdPre hmPre hfWPre ⟨odPre, omPre, S.hOwn1.2.2⟩ ⟨sdPre, smPre, S.hSz1.2.2⟩
      ⟨(congrArg Dex.magic rdPre).trans (hLosMeta.1.trans S.hDMeta1.1),
        (congrArg Market.magic rmPre).trans (hLosMeta.2.2.2.2.2.1.trans S.hMMeta1.1), S.hHMeta1.1⟩
      ⟨(congrArg Market.dex rmPre).trans (hLosMeta.2.2.2.2.2.2.1.trans S.hMMeta1.2.1), S.hHMeta1.2.1⟩
      ((congrArg Market.status rmPre).trans (hLosMeta.2.2.2.2.2.2.2.1.trans S.hMMeta1.2.2))
      slotT S.hIdxLt
      (fun j hj => by
        rw [S.hSib1 j (Nat.lt_trans hj S.hIdxLt) (Nat.ne_of_lt hj),
          congrArg Market.marketId rmPre, hLosMeta.2.2.2.2.2.2.2.2]
        exact S.hFirst j hj)
      (by
        dsimp only
        rw [rmPre, hLosMeta.2.2.2.2.2.2.2.2]
        exact S.hFlat1)
      (rmPre ▸ S.hFunded10) (rdPre ▸ rmPre ▸ S.hFits10)
  let c2 := commitTx cPre (op17Metas K.dexKey K.mktKey K.pflWKey) [] t2
  have hStep10 := CompiledTxStep.ofPermissionless (op := IxOp.refreshLeg) (isOffCurve := isOffCurve)
    (isProgPda := isProgPda) (allowedSigners := allowedSigners)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    hB10 hDisp2 rfl (by decide) (by decide)
  have hc2 : ChainDataBounded c2 := cdb_update3_local hcPre hdPre hmPre hfWPre hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hD2Eq : Dex.readBytes d2.data = AbstractLiveWinnerRealize.realizeD DPre10 MPre10
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).posPnl := by simpa only [rdPre, rmPre] using rD2
  have hM2Eq : Market.readBytes m2.data = AbstractLiveWinnerRealize.realizeM MPre10
      (portfolioLayout.readSlotBytes fW1.data slotT.toNat).posPnl := by simpa only [rmPre] using rM2
  have hSib20 : ∀ j, j < 8 → j ≠ slotT.toNat →
      portfolioLayout.readSlotBytes fW2.data j = portfolioLayout.readSlotBytes fW0.data j :=
    fun j hj hne => (hSib2 j hj hne).trans (S.hSib1 j hj hne)
  refine ⟨cPre, c2, mPre, m2, fW2, hLosersSeq, hStep10, hLosersSeq.toAT, hStep10.toAT,
    hmPre, hfWPre, rmPre, rmPre ▸ S.hFunded10, hm2, hfW2, hM2Eq, rHW2, rLW2, hSib20, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  have hFrAll : ∀ k, k ≠ K.dexKey → k ≠ K.mktKey → k ≠ K.pflWKey → k ∉ losers.map Prod.fst →
      c2.accts k = cClose.accts k := fun k h0 h1 h2 h3 => (hFr2 k h0 h1 h2).trans (hFrPre k h0 h1 h3)
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hStep7, hAt7, hdF, hfWF, htokF, hvltF,
      hCapF, hTokF, hVltF, hLegsF⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := c2) (d0 := d0) (d := d2) (fW0 := fW0) (fW := fW2)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := slotT) (w := w) S.hDistinct S.hTrailNd S.hTrailDisj hc2 (hSlotPre.trans S.hSlot1) hd2 hfW2
      ((hFrAll K.tokWKey (kn 8 0) (kn 8 1) (kn 8 2) (notInL (by simp))).trans S.htok1)
      ((hFrAll K.mintKey (kn 9 0) (kn 9 1) (kn 9 2) (notInL (by simp))).trans S.hmnt1)
      ((hFrAll K.vaultKey (kn 10 0) (kn 10 1) (kn 10 2) (notInL (by simp))).trans S.hvlt1)
      (fun r hr => by
        have hkMem := List.getElem_mem hr
        have hNot := S.hTrailDisj trailKeys[r] hkMem
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFrAll _ hNot.1 hNot.2.1 hNot.2.2.1 fun hm => (S.hLosersDisj _ hm).2 hkMem).trans (S.hmkt1 r hr))
      ⟨od2, ofW2⟩ ⟨sd2.trans sdPre, sfW2.trans S.hSz1.2.2⟩
      ⟨(congrArg Dex.magic hD2Eq).trans (hLosMeta.1.trans S.hDMeta1.1),
        (congrArg Dex.quoteMint hD2Eq).trans (hLosMeta.2.1.trans S.hDMeta1.2.1),
        (congrArg Dex.vaultPda hD2Eq).trans (hLosMeta.2.2.1.trans S.hDMeta1.2.2.1),
        (congrArg Dex.decimals hD2Eq).trans (hLosMeta.2.2.2.1.trans S.hDMeta1.2.2.2.1),
        (congrArg Dex.vaultBump hD2Eq).trans (hLosMeta.2.2.2.2.1.trans S.hDMeta1.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW2).trans S.hHMeta1.1,
        (congrArg PortfolioHeader.dex rHW2).trans S.hHMeta1.2.1,
        (congrArg PortfolioHeader.owner rHW2).trans S.hHMeta1.2.2⟩
      rLW2 hSib20 S.hOpenSibs S.hSpl sigW hwPos (rHW2.symm ▸ hwCap) (rHW2.symm ▸ hwIm)
      (rHW2.symm ▸ hwNoOv) (hD2Eq.symm ▸ hwTotCap) (hD2Eq.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hStep7, hAt7, hdF, hfWF, htokF, hvltF,
    hCapF.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW2)), hTokF, hVltF, hLegsF⟩

#print axioms solventLosers_meta_eq
#print axioms deferred_losers_op10_op7_suffix
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerDeferredSuffix."

end Percolator.Verify.AbstractWinnerDeferredSuffix
