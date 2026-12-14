import Percolator.Verify.TypedWinnerFrontedMultiLegChain
import Percolator.Verify.TypedWinnerFrontedMultiLegVals
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg non-vacuity compiled witness for Percolator Issue #168 (`takerIsLong = 1`):
Alice holds a 2-leg cross portfolio (Long BTC in slot 0 + Short ETH in slot 1) on fronting-enabled
markets (`maxFrontBps = 5000`, `insFronted = 10_000 > 0`, `minMm = 1000`, `maxStaleness = 1000`):
  1. Op 23 AMM close (`mode = 1`, `takerIsLong = 1`, `execPrice = 1_000_000`, `fillQty = 1_000_000`):
     Long BTC closes with deferred `posPnl = 5_000 > 0`, Short LP's loss repays `insFronted` from
     `10_000 → 5_000`, and Short ETH in slot 1 remains untouched.
  2. Permissionless Op 10 `RefreshLeg` (`signers = []`): realizes `5_000` strictly through the
     **fronted branch** (`fromIns = 5_000 > 0`, `M2.insFronted = 10_000 > 0`), crediting
     `capital = 255_000` and freeing slot 0 to `zeroLeg`, while Short ETH stays open.
  3. PDA-signed Op 7 `WithdrawCollateral` with trailing fresh ETH market `[mEthMktKey]`:
     - **ANY** `w` with `0 < w ≤ 205_000` (exact remaining-legs IM ceiling: `totalIm = 100_000`,
       `totalLockedMm = 50_000`, `freeCap = 255_000`) succeeds!
     - Concrete partial withdrawal `w = 150_000` credits exact `150_000` SPL tokens (`500_000 → 650_000`),
       leaves nonzero remaining `capital = 105_000 > 0`, and keeps Short ETH open with `cachedIm = 100_000`!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedWinnerFrontedSetup Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core
open Percolator.Verify.TypedWinnerFrontedMultiLegSetup
open Percolator.Verify.TypedWinnerFrontedMultiLegChain
open Percolator.Verify.TypedWinnerFrontedMultiLegFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegStep
open Percolator.Verify.TypedWinnerFrontedMultiLegVals

private theorem mNonDup8 : ∀ i : Fin 8, mBundle.nonDup i = true := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel : mBundle.nonDup ⟨0, by decide⟩ = true)
  | 1, _ => exact (by decide +kernel : mBundle.nonDup ⟨1, by decide⟩ = true)
  | 2, _ => exact (by decide +kernel : mBundle.nonDup ⟨2, by decide⟩ = true)
  | 3, _ => exact (by decide +kernel : mBundle.nonDup ⟨3, by decide⟩ = true)
  | 4, _ => exact (by decide +kernel : mBundle.nonDup ⟨4, by decide⟩ = true)
  | 5, _ => exact (by decide +kernel : mBundle.nonDup ⟨5, by decide⟩ = true)
  | 6, _ => exact (by decide +kernel : mBundle.nonDup ⟨6, by decide⟩ = true)
  | 7, _ => exact (by decide +kernel : mBundle.nonDup ⟨7, by decide⟩ = true)

theorem mOpenSibs : OpenSiblingLegsPre mChain0 fKeys mPflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) := by
  have h1 :
      let l := portfolioLayout.readSlotBytes mPflWAcct.data 1
      let M := Market.readBytes mEthMktAcct.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mEthMktKey ∧
      l.lastRefreshSlot = mChain0.slot ∧ l.bankruptMark = 0 ∧
      l.cachedMm.toNat ≤ l.lockedMm.toNat ∧
      l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ mChain0.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if mChain0.slot ≥ M.lastOracleSlot then mChain0.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
      Or.inl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    · unfold newMarginNat effNat
      decide +kernel
    · unfold newMarginNat effNat
      decide +kernel
    · unfold LiveMarginFits effNat marginReqNat adlDustNat
      decide +kernel
  have h2 : (portfolioLayout.readSlotBytes mPflWAcct.data 2).active = 0 := by decide +kernel
  have h3 : (portfolioLayout.readSlotBytes mPflWAcct.data 3).active = 0 := by decide +kernel
  have h4 : (portfolioLayout.readSlotBytes mPflWAcct.data 4).active = 0 := by decide +kernel
  have h5 : (portfolioLayout.readSlotBytes mPflWAcct.data 5).active = 0 := by decide +kernel
  have h6 : (portfolioLayout.readSlotBytes mPflWAcct.data 6).active = 0 := by decide +kernel
  have h7 : (portfolioLayout.readSlotBytes mPflWAcct.data 7).active = 0 := by decide +kernel
  refine ⟨by decide, by decide, ?_, fun _ _ => rfl,
    fun _ _ => (by decide +kernel : mEthMktAcct.data.size = Market.size.toNat),
    fun _ _ => (by decide +kernel : (Market.readBytes mEthMktAcct.data).magic = MAGIC_MARKET), ?_⟩
  · intro r hr
    have hr0 : r = 0 := by
      simp at hr
      omega
    subst hr0
    rfl
  · intro ⟨n, hn⟩ hNe
    dsimp only at hNe
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hCases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨⟨0, by decide⟩, h1⟩)
    · exact Or.inl h2
    · exact Or.inl h3
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inl h6
    · exact Or.inl h7

theorem mPost1 :
    let D1 := postTradeDex mD0Val mM0Val mHL0Val mHS0Val mLL0Val mLS0Val
    let M1 := postTradeMkt mM0Val mHL0Val mHS0Val mLL0Val mLS0Val 1000000
    let H1 := postTradeTakerHdr mM0Val mHL0Val mHS0Val mLL0Val mLS0Val 1000000 1000000 100 1
    let L1 := postTradeTakerLeg mM0Val mHL0Val mHS0Val mLL0Val mLS0Val 1000000 100 1
    L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = fKeys.mktKey ∧
    L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
    0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
    M1.realizedPool.toNat < L1.posPnl.toNat ∧
    M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
    PayoutFits D1 M1 H1 L1.posPnl := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
      by decide, by decide, by decide, by decide⟩⟩

/-- **Issue #168 Concrete Compiled 2-Leg Witness (`takerIsLong = 1`, Partial Withdrawal)**:
    Alice holds 2 active legs (Long BTC + Short ETH) with non-degenerate `minMm = 1000`,
    `maxStaleness = 1000`, `maxFrontBps = 5000`, `insFronted = 10_000`. She closes Long BTC
    vs AMM (Op 23), realizes `5_000` via Op 10 fronting (`fromIns = 5_000`), and withdraws
    **ANY** `w` with `0 < w ≤ 205_000` via Op 7 (instantiated concretely at partial `w = 150_000`,
    leaving `capital = 105_000 > 0`, `tokWFinal = 650_000`, `vltFinal = 530_000`, and Short ETH
    still open with `cachedIm = 100_000 > 0`, `lockedMm = 50_000 > 0`)! -/
theorem winner_fronted_multiLeg_long_partial_withdraw_witness :
    concreteTypedWorld.Inv mChain0 ∧
    (PortfolioHeader.readBytes mPflWAcct.data).legCount = 2 ∧
    (Market.readBytes fMktAcct.data).minMm = 1000 ∧
    (Market.readBytes mEthMktAcct.data).minMm = 1000 ∧
    (Market.readBytes mEthMktAcct.data).maxStaleness = 1000 ∧
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedMultiLegTrace fKeys [mEthMktKey] ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        fOp23Ix 150000 mChain0 cClose cRealized cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cClose cRealized ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cRealized cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).insFronted = 5000 ∧
      (portfolioLayout.readSlotBytes fW1.data 0).posPnl = 5000 ∧
      cRealized.accts fKeys.mktKey = some m2 ∧ cRealized.accts fKeys.pflWKey = some fW2 ∧
      (Market.readBytes m2.data).insFronted = 10000 ∧
      (PortfolioHeader.readBytes fW2.data).capital = 255000 ∧
      portfolioLayout.readSlotBytes fW2.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 105000 ∧
      tokWFinal.splAmount = 650000 ∧
      vltFinal.splAmount = 530000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_SHORT ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).cachedIm = 100000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).lockedMm = 50000 := by
  have hFrontB : TypedReduceOnlyMultiLegDispatch.matcherFront ACC_MEM_LO
      (mBundle.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey mChain0.slot)) = .ok mFront mStateM := by
    change TypedReduceOnlyMultiLegDispatch.matcherFront ACC_MEM_LO
      (serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi) = _
    rw [mSerialize_eq_fast]
    exact mFront_ok
  have hTrailDisj : ∀ k ∈ [mEthMktKey], k ∉ [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey,
      fKeys.ownerWKey, fKeys.lpPflKey, fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey,
      fKeys.tokWKey, fKeys.mintKey, fKeys.vaultKey, fKeys.tokProgKey] := by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    decide +kernel
  let H : TypedOp23SettledHyps.SettledMultiHyps 752 1 mFront.dData
      (AccountView.dataPtr mTailReady.offer.mkt)
      (TypedMatcherBatchLoop.offerLongPfl mFront.takerData mFront.lpData 1 mTailReady.offer.takerIsLong)
      (TypedMatcherBatchLoop.offerShortPfl mFront.takerData mFront.lpData 1 mTailReady.offer.takerIsLong)
      mTailReady.offer.argsBuf mTailReady.sCore := mCoreHyps
  have hChain := winner_fronted_multiLeg_op23_op10_op7_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
    (matcherIxGuard := fun _ => True)
    (d0 := mDexAcct) (m0 := fMktAcct) (fW0 := mPflWAcct) (fLp0 := fLpPflAcct)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := mVaultAcct)
    (trailKeys := [mEthMktKey]) (mktAcct := fun _ => mEthMktAcct)
    fKeys mBundle mNonDup8 mDistinct12 (by decide) hTrailDisj mChain0_cdb (by decide)
    rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide)
    hFrontB mCpi_ok mCpiFrame mMcRet mTailReady
    mPtrs_eq.2.2.2.2.2.1 (Or.inl mPtrs_eq.2.2.2.2.2.2.1) mPtrs_eq.2.2.2.2.1
    (by
      change 0 < (1000000 : UInt64).toNat ∧ (1000000 : UInt64).toNat ≤ MAX_PRICE.toNat ∧
        0 < (1000000 : UInt64).toNat ∧ (1000000 : UInt64).toNat ≤ mOffer0.maxQty.toNat ∧
        TypedMatcherBatchLoop.offerLimitOk 1000000 mOffer0.limitPrice 1 mOffer0.takerIsLong
      rw [mPtrs_eq.2.2.2.2.2.2.2.1, mPtrs_eq.2.2.2.2.2.2.2.2, mPtrs_eq.2.2.2.2.2.2.1]
      unfold TypedMatcherBatchLoop.offerLimitOk
      decide)
    H
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, rfl⟩
    (by
      change let H0 := if mOffer0.takerIsLong = 1 then mHL0Val else mHS0Val
        H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = fKeys.dexKey ∧ H0.owner = fKeys.ownerWKey
      rw [mPtrs_eq.2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, rfl⟩)
    (by
      change let slotT := if mOffer0.takerIsLong = 1 then (0 : UInt64) else 0
        ∀ j < slotT.toNat, (portfolioLayout.readSlotBytes mPflWAcct.data j).active = 0 ∨
          (portfolioLayout.readSlotBytes mPflWAcct.data j).marketId ≠ mM0Val.marketId
      rw [mPtrs_eq.2.2.2.2.2.2.1]
      exact fun _ hj => absurd hj (Nat.not_lt_zero _))
    (by
      change OpenSiblingLegsPre mChain0 fKeys mPflWAcct
        (if mOffer0.takerIsLong = 1 then 0 else 0) [mEthMktKey] (fun _ => mEthMktAcct)
      rw [mPtrs_eq.2.2.2.2.2.2.1]
      exact mOpenSibs)
    (by
      change let D1 := postTradeDex mD0Val mM0Val mHL0Val mHS0Val mLL0Val mLS0Val
        let M1 := postTradeMkt mM0Val mHL0Val mHS0Val mLL0Val mLS0Val 1000000
        let H1 := postTradeTakerHdr mM0Val mHL0Val mHS0Val mLL0Val mLS0Val
          1000000 1000000 mStateCore.slot mOffer0.takerIsLong
        let L1 := postTradeTakerLeg mM0Val mHL0Val mHS0Val mLL0Val mLS0Val
          1000000 mStateCore.slot mOffer0.takerIsLong
        L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = fKeys.mktKey ∧
        L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
        0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
        M1.realizedPool.toNat < L1.posPnl.toNat ∧
        M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
        PayoutFits D1 M1 H1 L1.posPnl
      rw [mStateCore_slot, mPtrs_eq.2.2.2.2.2.2.1]
      exact mPost1)
    mSplPre
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, mOwnerW_onCurve⟩
  obtain ⟨cClose, cRealized, m1, fW1, m2, fW2, hAt1, _, hm1, hfW1, hM1Eq, _, _, _, hPnl1, _,
    hm2, hfW2, _, hIns2, _, hCap2, hZero2, hSib2, hAllW⟩ := hChain
  have hS : mTailReady.sCore.slot = 100 := mStateCore_slot
  have hT : mTailReady.offer.takerIsLong = 1 := mPtrs_eq.2.2.2.2.2.2.1
  have hD : H.D = mD0Val := rfl
  have hM : H.M = mM0Val := rfl
  have hHL : H.HL = mHL0Val := rfl
  have hHS : H.HS = mHS0Val := rfl
  have hLL : H.LL = mLL0Val := rfl
  have hLS : H.LS = mLS0Val := rfl
  have hSL : H.slotL = 0 := rfl
  have hSS : H.slotS = 0 := rfl
  simp only [hD, hM, hHL, hHS, hLL, hLS, hSL, hSS] at hM1Eq hPnl1 hIns2 hCap2 hZero2 hSib2 hAllW
  simp only [hS, hT] at hM1Eq hPnl1 hIns2 hCap2 hZero2 hSib2 hAllW
  have hVlt0 : mVaultAcct.splAmount = 680000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt2, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ :=
    hAllW 150000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        rw [hVlt0]
        decide)
      (by
        rw [hTok0]
        decide)
  have hEthLeg : portfolioLayout.readSlotBytes fWFinal.data 1 =
      portfolioLayout.readSlotBytes mPflWAcct.data 1 :=
    (hLegsF 1 (by decide)).trans (hSib2 1 (by decide) (by decide))
  exact ⟨mChain0_inv, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, hm1, hfW1, (congrArg Market.insFronted hM1Eq).trans (by decide), hPnl1,
    hm2, hfW2, hIns2, hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF,
    hTokF.trans (by
      rw [hTok0]
      decide),
    hVltF.trans (by
      rw [hVlt0]
      decide),
    (congrArg Leg.active hEthLeg).trans (by decide +kernel),
    (congrArg Leg.side hEthLeg).trans (by decide +kernel),
    (congrArg Leg.cachedIm hEthLeg).trans (by decide +kernel),
    (congrArg Leg.lockedMm hEthLeg).trans (by decide +kernel)⟩

#print axioms winner_fronted_multiLeg_long_partial_withdraw_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegWitness."

end Percolator.Verify.TypedWinnerFrontedMultiLegWitness
