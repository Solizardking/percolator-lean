import Percolator.Verify.AbstractWinnerMode4WitnessPre
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg `mode = 4` LP-growing non-vacuity compiled witness for Percolator Issue #173:
Alice holds Long BTC (slot 0) + Long ETH (slot 1) on `concreteTypedWorld` (`fKeys` with real
SHA-256 vault PDA at bump 255). Compiled Op 23 (`mode = 4, takerIsLong = 0`) closes Long BTC vs
unallocated AMM LP via real `OracleAmmMatcher.entrypoint` (`execPrice = 996_800`, `qty = 400_000`,
LP opens Long `rawBasis = 500_000`, Alice's slot 0 freed to `zeroLeg`, `capital = 524_720`).
PDA-signed Op 7 withdraws partial `w = 200_000` (`capital = 324_720`, SPL credit `500_000 -> 700_000`,
vault `21_000_000 -> 20_800_000`) while Long ETH stays open and margined.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Witness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWithdrawOpenMultiLeg
open Percolator.Verify.AbstractOp23LpGrowModel
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedFixture
open Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerMode4Chain
open Percolator.Verify.AbstractWinnerMode4Fixture
open Percolator.Verify.AbstractWinnerMode4WitnessPre

/-- **Issue #173 Concrete `mode = 4` LP-Growing Witness**:
    Compiled `mode = 4` Op 23 closes Alice's Long BTC (slot 0) into unallocated AMM LP
    (`rawBasis = 500_000`), freeing Alice's slot 0 (`zeroLeg`), and PDA-signed Op 7 withdraws
    `w = 200_000` with sibling Long ETH leg intact. -/
theorem winner_mode4_lpGrow_direct_witness :
    ∃ cClose cFinal m1 fW1 fLp1 dFinal fWFinal tokWFinal vltFinal,
      WinnerMode4DirectTrace fKeys [mEthMktKey] ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        m4Op23Ix 200000 m4Chain0 cClose cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        cClose cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      cClose.accts fKeys.lpPflKey = some fLp1 ∧
      (PortfolioHeader.readBytes fW1.data).capital = 524720 ∧
      portfolioLayout.readSlotBytes fW1.data 0 = zeroLeg ∧
      (portfolioLayout.readSlotBytes fLp1.data 0).side = SIDE_LONG ∧
      (portfolioLayout.readSlotBytes fLp1.data 0).rawBasis = 500000 ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 324720 ∧
      tokWFinal.splAmount = 700000 ∧ vltFinal.splAmount = 20800000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_LONG := by
  obtain ⟨P, hD, hM, hHS, hHB, hLS, hLB, hSS, hSB, hSlot⟩ := m4Op23Pre
  have hOpenSibs : OpenSiblingLegsPre m4Chain0 fKeys m4PflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) :=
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
          decide +kernel),
        by decide +kernel, by decide +kernel⟩
      (fun j h2 h8 => by
        have hCases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals decide +kernel)
  have hSpl : WinnerFrontedSplPre fKeys m4DexAcct fTokWAcct fMintAcct m4VaultAcct :=
    ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      (by
        have hB : (Dex.readBytes m4DexAcct.data).vaultBump = 255 := by decide +kernel
        rw [hB]
        exact concreteTypedWorld.hVaultDerived),
      concreteTypedWorld.hVaultOff, fun h => absurd h (by decide +kernel)⟩
  have hChain := winner_mode4_lpGrow_op23_op7_direct_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := m4VaultAcct)
    (trailKeys := [mEthMktKey]) (mktAcct := fun _ => mEthMktAcct) fKeys P
    rfl rfl rfl (hSS ▸ hOpenSibs)
    (hM ▸ hHS ▸ hHB ▸ hLS ▸ hLB ▸ hSlot ▸ (by decide +kernel)) hSpl
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  simp only [hD, hM, hHS, hHB, hLS, hLB, hSS, hSB, hSlot] at hChain
  obtain ⟨cClose, m1, fW1, fLp1, _, hm1, hfW1, hfLp1, _, hCap1, hZero1, hLp0, hSib1, hAllW⟩ := hChain
  have hVlt0 : m4VaultAcct.splAmount = 21000000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ := hAllW 200000 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hVlt0.symm ▸ (by decide : 200000 ≤ (21000000 : UInt64).toNat))
    (hTok0.symm ▸ (by decide : (500000 : UInt64).toNat + 200000 < 2 ^ 64))
  have hEth := (hLegsF 1 (by decide)).trans (hSib1 1 (by decide) (by simp))
  exact ⟨cClose, cFinal, m1, fW1, fLp1, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt,
    hm1, hfW1, hfLp1, hCap1.trans (by decide +kernel), hZero1,
    (congrArg Leg.side hLp0).trans (by decide +kernel),
    (congrArg Leg.rawBasis hLp0).trans (by decide +kernel), hdF, hfWF, htokF, hvltF,
    hCapF.trans (by decide +kernel), hTokF.trans (hTok0 ▸ rfl), hVltF.trans (hVlt0 ▸ rfl),
    (congrArg Leg.active hEth).trans (by decide +kernel),
    (congrArg Leg.side hEth).trans (by decide +kernel)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Witness."

end Percolator.Verify.AbstractWinnerMode4Witness
