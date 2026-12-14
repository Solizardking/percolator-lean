import Percolator.Verify.TypedWinnerFrontedChain
import Percolator.Verify.TypedWinnerFrontedWitnessHyps
import LeanSVM.Verify.Hygiene

/-!
Concrete non-vacuity compiled witness for Percolator Issue #162 (reopens #144):
executes real compiled `OracleAmmMatcher.entrypoint` + `Core.dispatch` + `commitTx` across
3 transactions with `maxFrontBps = 5000` and `insFronted = 10_000 > 0`:
  1. Op 23 AMM close (`execPrice = 999_500`, `fillQty = 1_000_000`): Long settles with deferred
     `posPnl = 5_000 > 0`, Short LP's loss repays `insFronted` from `10_000` down to `5_000 > 0`.
  2. Permissionless Op 10 `RefreshLeg` (`signers = []`): realizes `5_000` strictly through the
     **fronted branch** (`fromIns = 5_000 > 0`, `M2.insFronted = 10_000 > 0`), crediting
     `capital = 254_500` (`+4_500` net profit above `250_000` principal) and freeing slot 0.
  3. PDA-signed Op 7 `WithdrawCollateral` (signed by on-curve RFC 8032 Ed25519 key `fOwnerWKey`):
     credits `254_500` SPL tokens to trader's wallet (`500_000 → 754_500`) from vault (`620_000 → 365_500`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWinnerFrontedChain
open Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedWitnessStep
open Percolator.Verify.TypedWinnerFrontedWitnessVals
open Percolator.Verify.TypedWinnerFrontedWitnessHyps

/-- On-curve RFC 8032 Ed25519 trader signer verification (`¬ ConcreteIsOffCurvePda fOwnerWKey`). -/
theorem fOwnerW_onCurve : ¬ ConcreteIsOffCurvePda fOwnerWKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

private theorem fNonDup8 : ∀ i : Fin 8, fBundle.nonDup i = true := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel : fBundle.nonDup ⟨0, by decide⟩ = true)
  | 1, _ => exact (by decide +kernel : fBundle.nonDup ⟨1, by decide⟩ = true)
  | 2, _ => exact (by decide +kernel : fBundle.nonDup ⟨2, by decide⟩ = true)
  | 3, _ => exact (by decide +kernel : fBundle.nonDup ⟨3, by decide⟩ = true)
  | 4, _ => exact (by decide +kernel : fBundle.nonDup ⟨4, by decide⟩ = true)
  | 5, _ => exact (by decide +kernel : fBundle.nonDup ⟨5, by decide⟩ = true)
  | 6, _ => exact (by decide +kernel : fBundle.nonDup ⟨6, by decide⟩ = true)
  | 7, _ => exact (by decide +kernel : fBundle.nonDup ⟨7, by decide⟩ = true)

private theorem fOtherFlat_ok :
    ∀ j, j < 8 → j ≠ 0 →
      (portfolioLayout.readSlotBytes fPflWAcct.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fPflWAcct.data j).side = SIDE_FLAT := by
  have h1 : (portfolioLayout.readSlotBytes fPflWAcct.data 1).active = 0 := by decide +kernel
  have h2 : (portfolioLayout.readSlotBytes fPflWAcct.data 2).active = 0 := by decide +kernel
  have h3 : (portfolioLayout.readSlotBytes fPflWAcct.data 3).active = 0 := by decide +kernel
  have h4 : (portfolioLayout.readSlotBytes fPflWAcct.data 4).active = 0 := by decide +kernel
  have h5 : (portfolioLayout.readSlotBytes fPflWAcct.data 5).active = 0 := by decide +kernel
  have h6 : (portfolioLayout.readSlotBytes fPflWAcct.data 6).active = 0 := by decide +kernel
  have h7 : (portfolioLayout.readSlotBytes fPflWAcct.data 7).active = 0 := by decide +kernel
  intro j hj hNe
  have hCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h5
  · exact Or.inl h6
  · exact Or.inl h7

/-- **Issue #162 Concrete Compiled Non-Vacuity Witness**:
    End-to-end real compiled `OracleAmmMatcher.entrypoint` + `Core.dispatch` + `commitTx` execution
    on `concreteTypedWorld` with `maxFrontBps = 5000`, `insFronted = 10_000 > 0`, on-curve RFC 8032
    Ed25519 trader signer `fOwnerWKey`, realizing `5_000` through the insurance-fronted branch
    (`fromIns = 5_000 > 0`) and crediting `254_500` SPL tokens into the trader's wallet
    (`500_000 → 754_500`). -/
theorem winner_fronted_op23_op10_op7_concrete_witness :
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedTrace fKeys ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        fOp23Ix fRealOracleAmmCpi ACC_MEM_LO fAmmState0Val fAmmState1Val 254500
        fChain0 cClose cRealized cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cClose cRealized ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cRealized cFinal ∧
      ¬ ConcreteIsOffCurvePda fOwnerWKey ∧
      (Market.readBytes fMktAcct.data).maxFrontBps = 5000 ∧
      (Market.readBytes fMktAcct.data).insFronted = 10000 ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m1.data).maxFrontBps = 5000 ∧
      (Market.readBytes m1.data).insFronted = 5000 ∧
      (portfolioLayout.readSlotBytes fW1.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data 0).posPnl = 5000 ∧
      cRealized.accts fKeys.mktKey = some m2 ∧ cRealized.accts fKeys.pflWKey = some fW2 ∧
      (Market.readBytes m2.data).insFronted = 10000 ∧
      (PortfolioHeader.readBytes fW2.data).capital = 254500 ∧
      portfolioLayout.readSlotBytes fW2.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 754500 ∧
      vltFinal.splAmount = 365500 := by
  have hChain := winner_fronted_op23_op10_op7_exact_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
    (matcherIxGuard := fun _ => True)
    (d0 := fDexAcct) (m0 := fMktAcct) (fW0 := fPflWAcct) (fLp0 := fLpPflAcct)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := fVaultAcct) (payout := 254500)
    fKeys fBundle fNonDup8 fDistinct12 fChain0_cdb (by decide)
    rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide)
    (fSerialize_eq_fast.symm ▸ fFront_ok) fAmmEntry_ok fCpi_ok fCpiFrame
    fRetAgree_and_hdr.1 fRetAgree_and_hdr.2 fTailReady
    fPtrs_eq.2.2.2.2.2.1 fPtrs_eq.2.2.2.2.2.2.1 fPtrs_eq.2.2.2.2.1
    (by
      change 0 < (999500 : UInt64).toNat ∧ (999500 : UInt64).toNat ≤ MAX_PRICE.toNat ∧
        0 < (1000000 : UInt64).toNat ∧ (1000000 : UInt64).toNat ≤ fOffer0.maxQty.toNat ∧
        TypedMatcherBatchLoop.offerLimitOk 999500 fOffer0.limitPrice 1 1
      rw [fPtrs_eq.2.2.2.2.2.2.2.1, fPtrs_eq.2.2.2.2.2.2.2.2]
      unfold TypedMatcherBatchLoop.offerLimitOk
      decide)
    fCoreHyps
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) fOtherFlat_ok
    (by
      change let D1 := TypedOp23SettledMath.postTradeDex fD0Val fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
        let M1 := TypedOp23SettledMath.postTradeMkt fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000
        let H1 := TypedOp23SettledMath.postTradeHdrL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
          1000000 999500 fStateCore.slot
        let L1 := TypedOp23SettledMath.postTradeLegL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 fStateCore.slot
        L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = fKeys.mktKey ∧
        L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
        0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
        M1.realizedPool.toNat < L1.posPnl.toNat ∧
        M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (TypedLiveRefresh.frontAvail M1).toNat ∧
        TypedLiveRefresh.PayoutFits D1 M1 H1 L1.posPnl
      rw [fStateCore_slot]
      exact fPost1)
    fSplPre
    (by
      change let D1 := TypedOp23SettledMath.postTradeDex fD0Val fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
        let M1 := TypedOp23SettledMath.postTradeMkt fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000
        let H1 := TypedOp23SettledMath.postTradeHdrL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
          1000000 999500 fStateCore.slot
        let L1 := TypedOp23SettledMath.postTradeLegL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 fStateCore.slot
        let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
        let H2 := { H1 with capital := H1.capital + L1.posPnl }
        0 < (254500 : UInt64).toNat ∧ (254500 : UInt64).toNat ≤ H2.capital.toNat ∧
        (H2.capital.toNat - (254500 : UInt64).toNat) + H2.totalLockedMm.toNat < 2 ^ 64 ∧
        H2.totalIm.toNat ≤ (H2.capital.toNat - (254500 : UInt64).toNat) + H2.totalLockedMm.toNat ∧
        (254500 : UInt64).toNat ≤ D2.totalCapital.toNat ∧
        (254500 : UInt64).toNat ≤ D2.vaultBalance.toNat ∧
        (254500 : UInt64).toNat ≤ fVaultAcct.splAmount.toNat ∧
        fTokWAcct.splAmount.toNat + (254500 : UInt64).toNat < 2 ^ 64
      rw [fStateCore_slot]
      exact fWdr)
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  dsimp only [fTailReady, fCoreHyps] at hChain
  rw [fStateCore_slot] at hChain
  obtain ⟨cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, hm1, hfW1, hM1Eq, hAct1, _, hSide1, hPnl1, _, hm2, hfW2, _, hIns2, _,
    hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF, hTokF, hVltF⟩ := hChain
  have hM0Mb : (Market.readBytes fMktAcct.data).maxFrontBps = 5000 := by decide +kernel
  have hM0If : (Market.readBytes fMktAcct.data).insFronted = 10000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  have hVlt0 : fVaultAcct.splAmount = 620000 := by decide +kernel
  exact ⟨cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, fOwnerW_onCurve, hM0Mb, hM0If,
    hm1, hfW1, hAct1, (congrArg Market.maxFrontBps hM1Eq).trans (by decide),
    (congrArg Market.insFronted hM1Eq).trans (by decide), hSide1, hPnl1,
    hm2, hfW2, hIns2, hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF,
    hTokF.trans (by
      rw [hTok0]
      decide),
    hVltF.trans (by
      rw [hVlt0]
      decide)⟩

#print axioms winner_fronted_op23_op10_op7_concrete_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedWitness."

end Percolator.Verify.TypedWinnerFrontedWitness
