import Percolator.Verify.AbstractWinnerDeferredWitnessPre
import LeanSVM.Verify.Hygiene

/-!
Concrete Short-taker (`takerIsLong = 0`) non-vacuity compiled witness for Percolator Issue #172:
Alice holds Short BTC (slot 0) + Long ETH (slot 1) on a fronting-enabled market (`maxFrontBps = 5000`,
`insFronted = 15_000`, `insurance = 5_000` -> `frontAvail = 0`).
1. Op 23 (`mode = 1, takerIsLong = 0`) closes Short BTC vs Long LP (`insFronted: 15_000 -> 10_000`,
   `frontAvail = 0` STILL) -> market is TEMPORARILY UNDERFUNDED (`0 < 5_000 = totalPosPnl`), so
   Op 23 flattens slot 0 leaving `posPnl = 5_000 > 0` DEFERRED (`capital = 250_000`).
2. Permissionless Op 10 loser refresh (`dLoserKey`) repays `insFronted: 10_000 -> 5_000` so
   `frontAvail = 5_000 ≥ totalPosPnl` ONLY in `cPre10` while Alice's portfolio & flat leg stay intact.
3. Permissionless Op 10 on Alice realizes `+5_000` via fronting (`capital = 255_000`, slot 0 = `zeroLeg`).
4. PDA-signed Op 7 withdraws partial `w = 150_000` (`capital = 105_000`, SPL credit `+150_000`)
   while Long ETH stays open and margined (`cachedIm = 100_000`, `lockedMm = 50_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerDeferredWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerLosersSeq
open Percolator.Verify.TypedWithdrawOpenMultiLeg Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.AbstractWinnerFrontedDirectChain Percolator.Verify.AbstractWinnerDeferredSuffix
open Percolator.Verify.AbstractWinnerDeferredChain
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerFrontedHarness
open Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerDeferredWitnessPre

private def dD1Val : Dex := { dD0Val with totalCapital := 895000, totalInsurance := 20000 }
private def dM1Val : Market :=
  { dM0Val with
    realizedPool := 0, insurance := 10000, insFronted := 10000, cumRepaid := 5000,
    totalPosPnl := 5000, activeLegs := 1, oiLong := 1000000, oiShort := 1000000,
    rawBasisLong := 1000000, rawBasisShort := 1000000 }
private def dDPre10Val : Dex := { dD1Val with totalCapital := 890000, totalInsurance := 25000 }
private def dMPre10Val : Market := { dM1Val with insurance := 15000, insFronted := 5000, cumRepaid := 10000 }
private def dLoserHVal : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 3, 50000, fDexKey, dLoserOwnKey, 200000, 50000, 100000, ⟨0, 0, 0, 0⟩⟩
private def dLoserLVal : Leg := fLegVal SIDE_LONG

private theorem dLoserH_eq : PortfolioHeader.readBytes dLoserAcct.data = dLoserHVal := by decide +kernel
private theorem dLoserL_eq : portfolioLayout.readSlotBytes dLoserAcct.data 0 = dLoserLVal := by decide +kernel

private theorem dPostD_eq : postTradeDex dD0Val dM0Val fHS0Val mHL0Val fLL0Val fLS0Val = dD1Val := by
  decide +kernel

private theorem dPostM_eq : postTradeMkt dM0Val fHS0Val mHL0Val fLL0Val fLS0Val 1000000 = dM1Val := by
  decide +kernel

private theorem dSolvD_eq : solventD dD1Val dLoserHVal dLoserLVal dM1Val = dDPre10Val := by decide +kernel
private theorem dSolvM_eq : solventM dLoserHVal dLoserLVal dM1Val = dMPre10Val := by decide +kernel

/-- **Issue #172 Concrete Short-Taker Underfunded Witness (`takerIsLong = 0`)**:
    Underfunded Op 23 (`0 = realizedPool + frontAvail < 5000 = totalPosPnl`) -> loser refresh ->
    funded Op 10 (`frontAvail = 5000`) -> partial Op 7 (`w = 150000`) with Long ETH leg preserved. -/
theorem winner_deferred_short_underfunded_witness :
    (PortfolioHeader.readBytes sPflWAcct.data).legCount = 2 ∧
    ∃ cClose cPre10 cRealized cFinal m1 fW1 mPre10 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerDeferredMultiLegTrace fKeys [mEthMktKey] [(dLoserKey, 0)] ConcreteIsOffCurvePda
        (fun _ => False) concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas
        (fun _ => True) sOp23Ix 150000 dChain0 cClose cPre10 cRealized cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cClose cPre10 ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cPre10 cRealized ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cRealized cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).realizedPool.toNat + (frontAvail (Market.readBytes m1.data)).toNat <
        (Market.readBytes m1.data).totalPosPnl.toNat ∧
      (portfolioLayout.readSlotBytes fW1.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data 0).posPnl = 5000 ∧
      cPre10.accts fKeys.mktKey = some mPre10 ∧ cPre10.accts fKeys.pflWKey = some fW1 ∧
      PoolOrFrontFunded (Market.readBytes mPre10.data) ∧
      cRealized.accts fKeys.mktKey = some m2 ∧ cRealized.accts fKeys.pflWKey = some fW2 ∧
      (Market.readBytes m2.data).insFronted = 10000 ∧
      (PortfolioHeader.readBytes fW2.data).capital = 255000 ∧
      portfolioLayout.readSlotBytes fW2.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 105000 ∧
      tokWFinal.splAmount = 650000 ∧ vltFinal.splAmount = 765000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_LONG ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).cachedIm = 100000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).lockedMm = 50000 := by
  obtain ⟨P, hD, hM, hHL, hHS, hLL, hLS, _, hSS, hSlot, hT⟩ := dOp23Pre
  have hOpenSibs : OpenSiblingLegsPre dChain0 fKeys sPflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) :=
    mkOpenSibs rfl rfl
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, (by
          unfold newMarginNat effNat
          decide +kernel),
        (by
          unfold newMarginNat effNat
          decide +kernel),
        by decide +kernel, Or.inl (by decide +kernel), by decide +kernel, (by
          unfold LiveMarginFits effNat marginReqNat adlDustNat
          decide +kernel), by decide +kernel, by decide +kernel⟩
      (fun j h2 h8 => by
        have hCases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals decide +kernel)
  have hTrailDisj : ∀ k ∈ [mEthMktKey], k ∉ [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey,
      fKeys.ownerWKey, fKeys.lpPflKey, fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey,
      fKeys.tokWKey, fKeys.mintKey, fKeys.vaultKey, fKeys.tokProgKey] := by
    intro k hk
    cases List.mem_singleton.mp hk
    decide +kernel
  have hLosDisj : ∀ k ∈ [(dLoserKey, (0 : UInt64))].map Prod.fst,
      k ∉ [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey, fKeys.lpPflKey, fKeys.matcherCtxKey,
        fKeys.tokWKey, fKeys.mintKey, fKeys.vaultKey] ∧ k ∉ [mEthMktKey] := by
    intro k hk
    cases List.mem_singleton.mp hk
    exact ⟨by decide +kernel, by decide +kernel⟩
  have hRecL : RefreshRecords fKeys.dexKey fKeys.mktKey dD1Val dM1Val dLoserAcct 0 := by
    refine ⟨⟨by decide, by decide, dLoserH_eq ▸ by decide⟩, ⟨by decide, dLoserH_eq ▸ by decide⟩,
      by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      dLoserL_eq ▸ ⟨by decide, by decide, by decide⟩, dLoserL_eq ▸ by decide,
      dLoserL_eq ▸ by decide, dLoserL_eq ▸ ⟨by decide, by decide, by decide, by decide⟩,
      dLoserH_eq ▸ dLoserL_eq ▸ by decide, ?_⟩
    rw [dLoserH_eq, show (0 : UInt64).toNat = 0 from rfl, dLoserL_eq]
    exact ⟨fun _ => ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
        by decide, by decide, by decide, by decide⟩,
      fun _ _ _ _ hPay => by
        cases hPay
        all_goals decide +kernel⟩
  have hLosers : SolventLosersReady fKeys.pid fKeys.dexKey fKeys.mktKey dChain0 dD1Val dM1Val
      [(dLoserKey, 0)] dDPre10Val dMPre10Val :=
    .cons (by decide +kernel) (by decide +kernel) (by simp) rfl rfl (by decide +kernel)
      hRecL (dLoserL_eq ▸ by decide) (dLoserL_eq ▸ by decide)
      (dLoserH_eq ▸ dLoserL_eq ▸ dSolvD_eq ▸ dSolvM_eq ▸ .nil _ _)
  have hSpl : WinnerFrontedSplPre fKeys dDexAcct fTokWAcct fMintAcct dVaultAcct :=
    ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      (by
        have hB : (Dex.readBytes dDexAcct.data).vaultBump = 255 := by decide +kernel
        rw [hB]
        exact concreteTypedWorld.hVaultDerived), concreteTypedWorld.hVaultOff, fun h => absurd h (by decide +kernel)⟩
  have hChain := winner_deferred_multiLeg_op23_losers_op10_op7_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := dVaultAcct) (trailKeys := [mEthMktKey])
    (mktAcct := fun _ => mEthMktAcct) (losers := [(dLoserKey, 0)]) (DPre10 := dDPre10Val)
    (MPre10 := dMPre10Val) fKeys P (by decide) hTrailDisj hLosDisj rfl rfl rfl
    (by
      simp only [hT, hSS]
      intro _ h
      exact absurd h (Nat.not_lt_zero _))
    (by
      rw [show (if P.tail.offer.takerIsLong = 1 then P.H.slotL else P.H.slotS) = 0 by
        simp only [hT, hSS]
        simp]
      exact hOpenSibs)
    (by
      rw [hM, hHL, hHS, hLL, hLS, hSlot, hT]
      decide +kernel)
    (by
      rw [hD, hM, hHL, hHS, hLL, hLS, dPostD_eq, dPostM_eq]
      exact hLosers)
    (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
    (by
      rw [hM, hHL, hHS, hLL, hLS, hSlot, hT]
      exact ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel,
        fun _ => by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
    hSpl ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  simp only [hM, hHL, hHS, hLL, hLS, hSS, hSlot, hT] at hChain
  obtain ⟨cClose, cPre10, cRealized, m1, fW1, mPre10, m2, fW2, hAt1, hAt2, _, hm1, hfW1, hM1Eq,
    hSide1, hPnl1, _, hmPre, hfWPre, _, hFundedPre, hm2, hfW2, hM2Eq, hCap2, hZero2, hSib2, hAllW⟩ := hChain
  have hVlt0 : dVaultAcct.splAmount = 915000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt3, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ := hAllW 150000 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (hVlt0.symm ▸ (by decide : 150000 ≤ (915000 : UInt64).toNat))
    (hTok0.symm ▸ (by decide : (500000 : UInt64).toNat + 150000 < 2 ^ 64))
  have hEthLeg := (hLegsF 1 (by decide)).trans (hSib2 1 (by decide) (by simp))
  exact ⟨by decide +kernel, cClose, cPre10, cRealized, cFinal, m1, fW1, mPre10, m2, fW2,
    dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt1, hAt2, hAt3, hm1, hfW1,
    (by
      rw [hM1Eq]
      decide +kernel),
    hSide1, hPnl1, hmPre, hfWPre, hFundedPre, hm2, hfW2, (congrArg Market.insFronted hM2Eq).trans (by decide +kernel),
    hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF, hTokF.trans (hTok0 ▸ rfl), hVltF.trans (hVlt0 ▸ rfl),
    (congrArg Leg.active hEthLeg).trans (by decide +kernel),
    (congrArg Leg.side hEthLeg).trans (by decide +kernel),
    (congrArg Leg.cachedIm hEthLeg).trans (by decide +kernel),
    (congrArg Leg.lockedMm hEthLeg).trans (by decide +kernel)⟩

#print axioms winner_deferred_short_underfunded_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerDeferredWitness."

end Percolator.Verify.AbstractWinnerDeferredWitness
