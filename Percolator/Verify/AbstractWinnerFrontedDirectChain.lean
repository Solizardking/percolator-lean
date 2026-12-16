import Percolator.Verify.AbstractWinnerFrontedSetup
import Percolator.Verify.TypedWinnerPayoutSetup
import LeanSVM.Verify.Hygiene

/-!
Bundled Op 23 pre-state (`Op23ClosePre`), shared multi-leg Op 7 partial-withdrawal step
(`op7_multiLeg_step_from_realized`), and the Issue #168 Direct 2-tx theorem
(`winner_fronted_multiLeg_op23_op7_direct_chain`) for BOTH taker sides (`takerIsLong = 1` and `0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedDirectChain

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractOp23SettledOracleAmmHyps
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.TypedOutageExit (AT withdrawIx withdrawIx_size withdrawIx_op withdrawIx_amount)
open Percolator.Verify.AbstractWithdrawOpenMultiLeg
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_getElem_ne nodup_of_map)

/-- Complete Op 23 pre-state bundle for callee-linked `OracleAmmMatcher` close (`mode = 1`). -/
structure Op23ClosePre (K : WinnerFrontedKeys) (c0 : Chain)
    (d0 m0 fW0 fLp0 : ChainAcct) (ix23 : ByteArray) (px fq : UInt64) where
  sM : SvmState
  sC : SvmState
  f : MatcherFront
  b : TxSlotBundle c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] ix23 K.pid 8
  hNd : ∀ i : Fin 8, b.nonDup i = true
  hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
    K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup
  hc0 : ChainDataBounded c0
  hIxSz : ix23.size ≤ PACKET_DATA_SIZE
  hd0 : c0.accts K.dexKey = some d0
  hm0 : c0.accts K.mktKey = some m0
  hfW0 : c0.accts K.pflWKey = some fW0
  hfLp0 : c0.accts K.lpPflKey = some fLp0
  hOwn : d0.owner = K.pid ∧ m0.owner = K.pid ∧ fW0.owner = K.pid
  hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
    fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat
  hMcSz : AmmOff.size.toNat ≤ (b.acct ⟨5, by decide⟩).data.size
  hLen : 1 ≤ ix23.size
  hOp : byteArrayRead ix23 0 = IxOp.tradeWithMatcher
  front : matcherFront ACC_MEM_LO (b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) = .ok f sM
  syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC
  hCpiFrame : MemStackOr sM sC (dirtyData b [⟨5, by decide⟩])
  mcRet : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
    sC.readU32 (f.mcData + AmmOff.status) = 0 ∧ sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
    sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
    sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq
  tail : SettledMatcherTailReady f sC px fq
  hMode : tail.offer.mode = 1
  hSide : tail.offer.takerIsLong = 1 ∨ tail.offer.takerIsLong = 0
  hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6
  hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
    fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 tail.offer.takerIsLong
  H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
    (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
    (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
    tail.offer.argsBuf tail.sCore
  hD0Meta : H.D.magic = MAGIC_DEX ∧ H.D.quoteMint = K.mintKey ∧ H.D.vaultPda = K.vaultKey ∧
    H.D.decimals = (Dex.readBytes d0.data).decimals ∧
    H.D.vaultBump = (Dex.readBytes d0.data).vaultBump
  hM0Meta : H.M.magic = MAGIC_MARKET ∧ H.M.dex = K.dexKey ∧ H.M.status = STATUS_ACTIVE
  hH0Meta :
    let H0 := if tail.offer.takerIsLong = 1 then H.HL else H.HS
    H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = K.dexKey ∧ H0.owner = K.ownerWKey

/-- Shared Op 7 multi-leg partial withdrawal step from a post-realization chain `c` with closed
    slot `slotT` freed to `zeroLeg` and sibling legs preserved from `fW0`. -/
theorem op7_multiLeg_step_from_realized
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 c : Chain} {d0 d fW0 fW tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct} {slotT w : UInt64}
    (hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
      K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (hc : ChainDataBounded c) (hSlotEq : c.slot = c0.slot)
    (hd : c.accts K.dexKey = some d) (hfW : c.accts K.pflWKey = some fW)
    (htok : c.accts K.tokWKey = some tokW0) (hmnt : c.accts K.mintKey = some mnt0)
    (hvlt : c.accts K.vaultKey = some vlt0)
    (hmkt : ∀ r (hr : r < trailKeys.length), c.accts trailKeys[r] = some (mktAcct r))
    (hOwn : d.owner = K.pid ∧ fW.owner = K.pid)
    (hSz : d.data.size = Dex.size.toNat ∧ fW.data.size = portfolioLayout.totalSize.toNat)
    (hDMeta : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Dex.readBytes d.data).quoteMint = K.mintKey ∧ (Dex.readBytes d.data).vaultPda = K.vaultKey ∧
      (Dex.readBytes d.data).decimals = (Dex.readBytes d0.data).decimals ∧
      (Dex.readBytes d.data).vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hHMeta : (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fW.data).dex = K.dexKey ∧
      (PortfolioHeader.readBytes fW.data).owner = K.ownerWKey)
    (hZero : portfolioLayout.readSlotBytes fW.data slotT.toNat = zeroLeg)
    (hSib : ∀ j, j < 8 → j ≠ slotT.toNat →
      portfolioLayout.readSlotBytes fW.data j = portfolioLayout.readSlotBytes fW0.data j)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0 slotT trailKeys mktAcct)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (hwPos : 0 < w.toNat) (hwCap : w.toNat ≤ (PortfolioHeader.readBytes fW.data).capital.toNat)
    (hwIm : (PortfolioHeader.readBytes fW.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes fW.data).capital.toNat - w.toNat) +
        (PortfolioHeader.readBytes fW.data).totalLockedMm.toNat)
    (hwNoOv : ((PortfolioHeader.readBytes fW.data).capital.toNat - w.toNat) +
      (PortfolioHeader.readBytes fW.data).totalLockedMm.toNat < 2 ^ 64)
    (hwTotCap : w.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hwVltBal : w.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (hwSplBal : w.toNat ≤ vlt0.splAmount.toNat) (hwSplNoOv : tokW0.splAmount.toNat + w.toNat < 2 ^ 64) :
    ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
      CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
          K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral c cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = (PortfolioHeader.readBytes fW.data).capital - w ∧
      tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
      (∀ j : UInt64, j.toNat < 8 →
        portfolioLayout.readSlotBytes fWFinal.data j.toNat =
          portfolioLayout.readSlotBytes fW.data j.toNat) := by
  have hDist7 : (K.dexKey :: K.pflWKey :: K.ownerWKey :: K.tokWKey :: K.mintKey ::
      K.vaultKey :: K.tokProgKey :: trailKeys).Nodup := by
    have hBase : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
        K.tokProgKey].Nodup := nodup_of_map hDistinct
      (idxs := [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨8, by simp⟩, ⟨9, by simp⟩, ⟨10, by simp⟩,
        ⟨11, by simp⟩]) (by simp)
    change ([K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey] ++ trailKeys).Nodup
    refine List.nodup_append.mpr ⟨hBase, hTrailNd, fun a ha b hb hab => ?_⟩
    subst hab
    refine hTrailDisj a hb ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  have hB7 : AgaveTxBounds c (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w) :=
    agaveTxBounds_of_chainDataBounded c _ _ _ hc (by
      have h8 := hOpenSibs.2.1
      simp only [withdrawMultiMetas, TypedOutageExit.withdrawMetas, List.length_append, List.length_map,
        List.length_cons, List.length_nil, MAX_TX_ACCOUNTS]
      omega) (by simp [withdrawIx_size, PACKET_DATA_SIZE])
  obtain ⟨t3, hDisp3, _, hSt3, _, d3, fW3, vlt3, tokW3, hd3, hfW3, hvlt3, htok3,
      _, _, _, _, _, _, _, _, _, _, hCap3, hVlt3, hTok3, hLegs3⟩ :=
    op7_withdraw_open_multiLeg_live_constructive c K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey
      K.mintKey K.vaultKey K.tokProgKey trailKeys d fW tokW0 mnt0 vlt0 mktAcct (withdrawIx w) w
      hB7 hDist7 hd hfW htok hmnt hvlt hmkt (withdrawIx_op w) (by simp [withdrawIx_size])
      (withdrawIx_amount w) hwPos hOwn hOpenSibs.2.2.2.1 hOpenSibs.2.2.2.2.1
      hOpenSibs.2.2.2.2.2.1 hOpenSibs.1 hOpenSibs.2.1 hSz ⟨hDMeta.1, hHMeta.1⟩
      ⟨hHMeta.2.1, hHMeta.2.2⟩ hSpl.tokId hDMeta.2.1 hDMeta.2.2.1
      (fun i => by
        by_cases he : i.val = slotT.toNat
        · left
          rw [he, hZero]
          rfl
        · rw [hSib i.val i.isLt he, hSlotEq]
          exact hOpenSibs.2.2.2.2.2.2 i he)
      hwCap hwNoOv hwIm hwTotCap hwVltBal hSpl.splOwn hSpl.splSz hSpl.mintInit
      (hSpl.mintDec.trans hDMeta.2.2.2.1.symm)
      hSpl.vaultSt hSpl.destSt hSpl.vaultMint hSpl.destMint hSpl.vaultNN hSpl.destNN hSpl.vaultAuth
      hwSplBal hwSplNoOv (hDMeta.2.2.2.2.symm ▸ hSpl.pda) hSpl.offCurve hSpl.vaultDelegate
  let c3 := commitTx c (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
    K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] t3
  have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
        K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral c c3 :=
    ⟨hSt3 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW,
      hB7, by simp [withdrawIx_size], withdrawIx_op w, ⟨t3, hDisp3, rfl⟩⟩
  exact ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hStep7.toAT, hd3, hfW3, htok3, hvlt3,
    hCap3, hTok3, hVlt3, hLegs3⟩

/-- **Issue #168 Direct 2-tx Theorem (Multi-Leg, Both Taker Sides, Direct Fronted Realization in
    Op 23 → Partial Op 7 Withdrawal)**:
    Closes ONE leg against compiled `OracleAmmMatcher.entrypoint` (`mode = 1`, BOTH
    `takerIsLong = 1` and `0`) on a fronting-enabled market where Op 23 directly realizes via
    fronting and frees the closed slot to `zeroLeg`, then proves **ANY** partial withdrawal `w > 0`
    passing the exact remaining-legs IM gate succeeds in Op 7 while sibling legs stay open. -/
theorem winner_fronted_multiLeg_op23_op7_direct_chain
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct} {ix23 : ByteArray} {px fq : UInt64}
    (P : Op23ClosePre K c0 d0 m0 fW0 fLp0 ix23 px fq)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (htok0 : c0.accts K.tokWKey = some tokW0) (hmnt0 : c0.accts K.mintKey = some mnt0)
    (hvlt0 : c0.accts K.vaultKey = some vlt0)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0
      (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS) trailKeys mktAcct)
    (hFreed :
      postTradeTakerLeg P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq P.tail.sCore.slot
        P.tail.offer.takerIsLong = zeroLeg)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey) :
    let side := P.tail.offer.takerIsLong
    let slotT := if side = 1 then P.H.slotL else P.H.slotS
    let D1 := postTradeDex P.H.D P.H.M P.H.HL P.H.HS P.H.LL P.H.LS
    let M1 := postTradeMkt P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq
    let H1 := postTradeTakerHdr P.H.M P.H.HL P.H.HS P.H.LL P.H.LS fq px P.tail.sCore.slot side
    ∃ cClose m1 fW1,
      tokW0.splOwner = K.ownerWKey ∧
      cClose.accts K.mktKey = some m1 ∧ cClose.accts K.pflWKey = some fW1 ∧
      Market.readBytes m1.data = M1 ∧ (PortfolioHeader.readBytes fW1.data).capital = H1.capital ∧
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
          AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cFinal ∧
          cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
          cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
          (PortfolioHeader.readBytes fWFinal.data).capital = H1.capital - w ∧
          tokWFinal.splAmount = tokW0.splAmount + w ∧ vltFinal.splAmount = vlt0.splAmount - w ∧
          (∀ j : UInt64, j.toNat < 8 →
            portfolioLayout.readSlotBytes fWFinal.data j.toNat =
              portfolioLayout.readSlotBytes fW1.data j.toNat) := by
  dsimp only
  obtain ⟨hProg, cs, cs', hMarshal, hAmmEntry, _⟩ := op23_callee_linked_amm_entry K P.b P.front P.syscall
  have kn (i j : Nat) (hi : i < 12 := by decide) (hj : j < 12 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne P.hDistinct (i := i) (j := j) hi hj hne
  obtain ⟨t1, _, hDisp1, hEntry1, hc1, ⟨d1, m1, fW1, _, hd1, hm1, hfW1, _,
      od1, _, ofW1, _, sd1, _, sfW1, _, rD1, rM1, rHW1, rLW1, hSib1, _⟩, hFr1⟩ :=
    op23_oracleAmm_close_both_sides_commit_step P.b P.hNd P.hc0 P.hIxSz P.hd0 P.hfW0 P.hfLp0 P.hm0
      P.hSz P.hMcSz P.hLen P.hOp P.front P.syscall P.hCpiFrame P.mcRet P.tail P.hMode P.hSide
      P.hMkt P.hQuoteOk P.H
  let c1 := commitTx c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] t1
  obtain ⟨mD1Mag, mD1Mint, mD1Vlt, mD1Dec, mD1Bmp, _, _, _, _,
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
  have hZero1 : portfolioLayout.readSlotBytes fW1.data
      (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS).toNat = zeroLeg := rLW1.trans hFreed
  refine ⟨c1, m1, fW1, hSpl.destOwner, hm1, hfW1, rM1, congrArg PortfolioHeader.capital rHW1,
    hZero1, hSib1, ?_⟩
  intro w hwPos hwCap hwIm hwNoOv hwTotCap hwVltBal hwSplBal hwSplNoOv
  obtain ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hAt7, hd3, hfW3, htok3, hvlt3, hCap3, hTok3, hVlt3, hLegs3⟩ :=
    op7_multiLeg_step_from_realized K (c0 := c0) (c := c1) (d0 := d0) (d := d1) (fW0 := fW0) (fW := fW1)
      (tokW0 := tokW0) (mnt0 := mnt0) (vlt0 := vlt0) (trailKeys := trailKeys) (mktAcct := mktAcct)
      (slotT := if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS) (w := w)
      P.hDistinct hTrailNd hTrailDisj hc1 rfl hd1 hfW1
      ((hFr1 K.tokWKey (kn 8 0) (kn 8 2) (kn 8 4) (kn 8 6) (kn 8 1)).trans htok0)
      ((hFr1 K.mintKey (kn 9 0) (kn 9 2) (kn 9 4) (kn 9 6) (kn 9 1)).trans hmnt0)
      ((hFr1 K.vaultKey (kn 10 0) (kn 10 2) (kn 10 4) (kn 10 6) (kn 10 1)).trans hvlt0)
      (fun r hr => by
        have hNot := hTrailDisj trailKeys[r] (List.getElem_mem hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact (hFr1 _ hNot.1 hNot.2.2.1 hNot.2.2.2.2.1 hNot.2.2.2.2.2.2.1 hNot.2.1).trans
          (hOpenSibs.2.2.1 r hr))
      ⟨od1.trans P.hOwn.1, ofW1.trans P.hOwn.2.2⟩ ⟨sd1.trans P.hSz.1, sfW1.trans P.hSz.2.1⟩
      ⟨(congrArg Dex.magic rD1).trans (mD1Mag.trans P.hD0Meta.1),
        (congrArg Dex.quoteMint rD1).trans (mD1Mint.trans P.hD0Meta.2.1),
        (congrArg Dex.vaultPda rD1).trans (mD1Vlt.trans P.hD0Meta.2.2.1),
        (congrArg Dex.decimals rD1).trans (mD1Dec.trans P.hD0Meta.2.2.2.1),
        (congrArg Dex.vaultBump rD1).trans (mD1Bmp.trans P.hD0Meta.2.2.2.2)⟩
      ⟨(congrArg PortfolioHeader.magic rHW1).trans hH1Meta.1,
        (congrArg PortfolioHeader.dex rHW1).trans hH1Meta.2.1,
        (congrArg PortfolioHeader.owner rHW1).trans hH1Meta.2.2⟩
      hZero1 hSib1 hOpenSibs hSpl sigW hwPos (rHW1.symm ▸ hwCap) (rHW1.symm ▸ hwIm)
      (rHW1.symm ▸ hwNoOv) (rD1.symm ▸ hwTotCap) (rD1.symm ▸ hwVltBal) hwSplBal hwSplNoOv
  exact ⟨c3, d3, fW3, tokW3, vlt3,
    ⟨⟨P.f, P.sM, P.sC, cs, cs', t1, P.front, hProg, hMarshal, hAmmEntry, P.syscall, hDisp1, hEntry1, rfl⟩,
      hStep7⟩,
    hAt7, hd3, hfW3, htok3, hvlt3,
    hCap3.trans (congrArg (· - w) (congrArg PortfolioHeader.capital rHW1)), hTok3, hVlt3, hLegs3⟩

#print axioms op7_multiLeg_step_from_realized
#print axioms winner_fronted_multiLeg_op23_op7_direct_chain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedDirectChain."

end Percolator.Verify.AbstractWinnerFrontedDirectChain
