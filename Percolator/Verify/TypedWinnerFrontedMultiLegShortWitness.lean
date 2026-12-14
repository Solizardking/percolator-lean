import Percolator.Verify.TypedWinnerFrontedMultiLegDirectChain
import Percolator.Verify.TypedWinnerFrontedMultiLegShortVals
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg short-taker non-vacuity compiled witness for Percolator Issue #168 (`takerIsLong = 0`):
Alice holds a 2-leg cross portfolio (Short BTC in slot 0 + Long ETH in slot 1) on fronting-enabled
markets (`maxFrontBps = 5000`, `insFronted = 10_000 > 0`, `minMm = 1000`, `maxStaleness = 1000`):
  1. Op 23 AMM close (`mode = 1`, `takerIsLong = 0`, `execPrice = 1_000_000`, `fillQty = 1_000_000`):
     Long LP settles first, repaying `insFronted` from `10_000 → 5_000`. Short Alice settles second,
     directly realizing `+5_000` via the **fronted branch** (`insFronted: 5_000 → 10_000`,
     `cumFronted: 10_000 → 15_000`), crediting `capital = 255_000` and freeing slot 0 to `zeroLeg`,
     while Long ETH in slot 1 remains untouched.
  2. PDA-signed Op 7 `WithdrawCollateral` with trailing fresh ETH market `[mEthMktKey]`:
     Concrete partial withdrawal `w = 150_000` credits exact `150_000` SPL tokens (`500_000 → 650_000`),
     leaves nonzero remaining `capital = 105_000 > 0`, and keeps Long ETH open with `cachedIm = 100_000`!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegShortWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedWinnerFrontedSetup Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core
open Percolator.Verify.TypedWinnerFrontedMultiLegSetup
open Percolator.Verify.TypedWinnerFrontedMultiLegDirectChain
open Percolator.Verify.TypedWinnerFrontedMultiLegFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegVals (mSplPre mD0Val mHL0Val mHS0Val mLL0Val mLS0Val)
open Percolator.Verify.TypedWinnerFrontedMultiLegShortStep
open Percolator.Verify.TypedWinnerFrontedMultiLegShortVals

private theorem sNonDup8 : ∀ i : Fin 8, sBundle.nonDup i = true := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel : sBundle.nonDup ⟨0, by decide⟩ = true)
  | 1, _ => exact (by decide +kernel : sBundle.nonDup ⟨1, by decide⟩ = true)
  | 2, _ => exact (by decide +kernel : sBundle.nonDup ⟨2, by decide⟩ = true)
  | 3, _ => exact (by decide +kernel : sBundle.nonDup ⟨3, by decide⟩ = true)
  | 4, _ => exact (by decide +kernel : sBundle.nonDup ⟨4, by decide⟩ = true)
  | 5, _ => exact (by decide +kernel : sBundle.nonDup ⟨5, by decide⟩ = true)
  | 6, _ => exact (by decide +kernel : sBundle.nonDup ⟨6, by decide⟩ = true)
  | 7, _ => exact (by decide +kernel : sBundle.nonDup ⟨7, by decide⟩ = true)

theorem sOpenSibs : OpenSiblingLegsPre sChain0 fKeys sPflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) := by
  have h1 :
      let l := portfolioLayout.readSlotBytes sPflWAcct.data 1
      let M := Market.readBytes mEthMktAcct.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mEthMktKey ∧
      l.lastRefreshSlot = sChain0.slot ∧ l.bankruptMark = 0 ∧
      l.cachedMm.toNat ≤ l.lockedMm.toNat ∧
      l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ sChain0.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if sChain0.slot ≥ M.lastOracleSlot then sChain0.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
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
  have h2 : (portfolioLayout.readSlotBytes sPflWAcct.data 2).active = 0 := by decide +kernel
  have h3 : (portfolioLayout.readSlotBytes sPflWAcct.data 3).active = 0 := by decide +kernel
  have h4 : (portfolioLayout.readSlotBytes sPflWAcct.data 4).active = 0 := by decide +kernel
  have h5 : (portfolioLayout.readSlotBytes sPflWAcct.data 5).active = 0 := by decide +kernel
  have h6 : (portfolioLayout.readSlotBytes sPflWAcct.data 6).active = 0 := by decide +kernel
  have h7 : (portfolioLayout.readSlotBytes sPflWAcct.data 7).active = 0 := by decide +kernel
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

theorem sChain0_inv : concreteTypedWorld.Inv sChain0 := by
  refine ⟨mDexAcct, mVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    (by
      unfold DexBucketsConserved
      decide +kernel), rfl,
    (by
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro k a ha hMkt _
    change sAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel),
        fun h => absurd h (by decide +kernel)⟩
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel),
        fun h => absurd h (by decide +kernel)⟩
  · intro k a ha hPfl _
    change sAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)

/-- **Issue #168 Concrete Compiled 2-Leg Short-Taker Witness (`takerIsLong = 0`, Partial Withdrawal)**:
    Alice holds 2 active legs (Short BTC + Long ETH) with non-degenerate `minMm = 1000`,
    `maxStaleness = 1000`, `maxFrontBps = 5000`, `insFronted = 10_000`. She closes Short BTC
    vs Long LP (Op 23 `takerIsLong = 0`), directly realizing `+5_000` via fronting (`cumFronted:
    10_000 → 15_000`, `insFronted = 10_000`, `capital = 255_000`, slot 0 freed to `zeroLeg`),
    and withdraws partial `w = 150_000` via Op 7 while Long ETH stays open and margined! -/
theorem winner_fronted_multiLeg_short_partial_withdraw_witness :
    concreteTypedWorld.Inv sChain0 ∧
    (PortfolioHeader.readBytes sPflWAcct.data).legCount = 2 ∧
    ∃ cClose cFinal m1 fW1 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedMultiLegDirectTrace fKeys [mEthMktKey] ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        sOp23Ix 150000 sChain0 cClose cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cClose cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).insFronted = 10000 ∧
      (Market.readBytes m1.data).cumFronted = 15000 ∧
      (PortfolioHeader.readBytes fW1.data).capital = 255000 ∧
      portfolioLayout.readSlotBytes fW1.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 105000 ∧
      tokWFinal.splAmount = 650000 ∧
      vltFinal.splAmount = 530000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_LONG ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).cachedIm = 100000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).lockedMm = 50000 := by
  have hFrontB : TypedReduceOnlyMultiLegDispatch.matcherFront ACC_MEM_LO
      (sBundle.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey sChain0.slot)) = .ok sFront sStateM := by
    change TypedReduceOnlyMultiLegDispatch.matcherFront ACC_MEM_LO
      (serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi) = _
    rw [sSerialize_eq_fast]
    exact sFront_ok
  have hTrailDisj : ∀ k ∈ [mEthMktKey], k ∉ [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey,
      fKeys.ownerWKey, fKeys.lpPflKey, fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey,
      fKeys.tokWKey, fKeys.mintKey, fKeys.vaultKey, fKeys.tokProgKey] := by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    decide +kernel
  let H : TypedOp23SettledHyps.SettledMultiHyps 752 1 sFront.dData
      (AccountView.dataPtr sTailReady.offer.mkt)
      (TypedMatcherBatchLoop.offerLongPfl sFront.takerData sFront.lpData 1 sTailReady.offer.takerIsLong)
      (TypedMatcherBatchLoop.offerShortPfl sFront.takerData sFront.lpData 1 sTailReady.offer.takerIsLong)
      sTailReady.offer.argsBuf sTailReady.sCore := sCoreHyps
  have hChain := winner_fronted_multiLeg_op23_op7_direct_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
    (matcherIxGuard := fun _ => True)
    (d0 := mDexAcct) (m0 := sMktAcct) (fW0 := sPflWAcct) (fLp0 := sLpPflAcct)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := mVaultAcct)
    (trailKeys := [mEthMktKey]) (mktAcct := fun _ => mEthMktAcct)
    fKeys sBundle sNonDup8 mDistinct12 (by decide) hTrailDisj sChain0_cdb (by decide)
    rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide)
    hFrontB sCpi_ok sCpiFrame sMcRet sTailReady
    sPtrs_eq.2.2.2.2.2.1 (Or.inr sPtrs_eq.2.2.2.2.2.2.1) sPtrs_eq.2.2.2.2.1
    (by
      change 0 < (1000000 : UInt64).toNat ∧ (1000000 : UInt64).toNat ≤ MAX_PRICE.toNat ∧
        0 < (1000000 : UInt64).toNat ∧ (1000000 : UInt64).toNat ≤ sOffer0.maxQty.toNat ∧
        TypedMatcherBatchLoop.offerLimitOk 1000000 sOffer0.limitPrice 1 sOffer0.takerIsLong
      rw [sPtrs_eq.2.2.2.2.2.2.2.1, sPtrs_eq.2.2.2.2.2.2.2.2, sPtrs_eq.2.2.2.2.2.2.1]
      unfold TypedMatcherBatchLoop.offerLimitOk
      decide)
    H
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
    (by
      change let H0 := if sOffer0.takerIsLong = 1 then mHS0Val else mHL0Val
        H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = fKeys.dexKey ∧ H0.owner = fKeys.ownerWKey
      rw [sPtrs_eq.2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, rfl⟩)
    (by
      change OpenSiblingLegsPre sChain0 fKeys sPflWAcct
        (if sOffer0.takerIsLong = 1 then 0 else 0) [mEthMktKey] (fun _ => mEthMktAcct)
      rw [sPtrs_eq.2.2.2.2.2.2.1]
      exact sOpenSibs)
    (by
      change postTradeTakerLeg sM0Val mHS0Val mHL0Val mLL0Val mLS0Val
        1000000 sStateCore.slot sOffer0.takerIsLong = zeroLeg
      rw [sStateCore_slot, sPtrs_eq.2.2.2.2.2.2.1]
      decide)
    mSplPre
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, mOwnerW_onCurve⟩
  obtain ⟨cClose, m1, fW1, _, hm1, hfW1, hM1Eq, hCap1, hZero1, hSib1, hAllW⟩ := hChain
  have hS : sTailReady.sCore.slot = 100 := sStateCore_slot
  have hT : sTailReady.offer.takerIsLong = 0 := sPtrs_eq.2.2.2.2.2.2.1
  have hD : H.D = mD0Val := rfl
  have hM : H.M = sM0Val := rfl
  have hHL : H.HL = mHS0Val := rfl
  have hHS : H.HS = mHL0Val := rfl
  have hLL : H.LL = mLL0Val := rfl
  have hLS : H.LS = mLS0Val := rfl
  have hSL : H.slotL = 0 := rfl
  have hSS : H.slotS = 0 := rfl
  simp only [hD, hM, hHL, hHS, hLL, hLS, hSL, hSS] at hM1Eq hCap1 hZero1 hSib1 hAllW
  simp only [hS, hT] at hM1Eq hCap1 hZero1 hSib1 hAllW
  have hVlt0 : mVaultAcct.splAmount = 680000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ :=
    hAllW 150000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        rw [hVlt0]
        decide)
      (by
        rw [hTok0]
        decide)
  have hEthLeg : portfolioLayout.readSlotBytes fWFinal.data 1 =
      portfolioLayout.readSlotBytes sPflWAcct.data 1 :=
    (hLegsF 1 (by decide)).trans (hSib1 1 (by decide) (by decide))
  exact ⟨sChain0_inv, by decide +kernel,
    cClose, cFinal, m1, fW1, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt, hm1, hfW1,
    (congrArg Market.insFronted hM1Eq).trans (by decide),
    (congrArg Market.cumFronted hM1Eq).trans (by decide),
    hCap1, hZero1, hdF, hfWF, htokF, hvltF, hCapF,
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

#print axioms winner_fronted_multiLeg_short_partial_withdraw_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegShortWitness."

end Percolator.Verify.TypedWinnerFrontedMultiLegShortWitness
