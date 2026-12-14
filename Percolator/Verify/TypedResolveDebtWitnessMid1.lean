import Percolator.Verify.TypedResolveDebtWitnessMidB
import Percolator.Verify.TypedTradeOpenCore

/-!
Open-position state invariant `OpenAt px sl c` and `AllActiveNoSatLoss` lemma for `c8..c14`.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessMid1

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture Percolator.Verify.TypedResolveDebtWitnessPfl
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMidB
open Percolator.Verify.TypedTradeOpenCore

/-- Canonical market state after opening `POS_SCALE @ 1000` and rallying mark price to `px` at `sl`. -/
def wMktAt (px sl : UInt64) : Market :=
  { wMktInit with
    insurance := 2000, markPrice := px, lastOracleSlot := sl
    oiLong := POS_SCALE, oiShort := POS_SCALE
    rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE
    activeLegs := 2
    kLong := K_ZERO + (px - 1000) * K_SCALE
    kShort := K_ZERO - (px - 1000) * K_SCALE }

def wHdrWOpen : PortfolioHeader :=
  { zeroPflHdr with
    magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW
    capital := 180, totalLockedMm := 620, totalMm := 620, totalIm := 720 }

def wHdrLOpen : PortfolioHeader :=
  { zeroPflHdr with
    magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerL
    capital := 100, totalLockedMm := 620, totalMm := 620, totalIm := 720 }

def wLegWOpen : Leg :=
  openedLeg { wMktInit with insurance := 2000 } wMkt SIDE_LONG POS_SCALE 620 720 1

def wLegLOpen : Leg :=
  openedLeg { wMktInit with insurance := 2000 } wMkt SIDE_SHORT POS_SCALE 620 720 1

/-- State predicate for `c8..c14` (`1000 ≤ px ≤ 1771`) with open Long W & Short L legs. -/
structure OpenAt (px sl : UInt64) (c : Chain) : Prop where
  slot : c.slot = sl
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).decimals = 0 ∧
    (Dex.readBytes d.data).quoteMint = wMint ∧ (Dex.readBytes d.data).vaultPda = wVlt ∧
    (Dex.readBytes d.data).vaultBalance = 3520 ∧ (Dex.readBytes d.data).totalCapital = 1520 ∧
    (Dex.readBytes d.data).totalInsurance = 2000 ∧ (Dex.readBytes d.data).totalResidual = 0 ∧
    (Dex.readBytes d.data).totalRewards = 0 ∧ (Dex.readBytes d.data).totalBuffer = 0
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = wMktAt px sl
  pflW : ∃ fW, c.accts wPflW = some fW ∧ fW.owner = wPid ∧ fW.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fW.data = wHdrWOpen ∧
    portfolioLayout.readSlotBytes fW.data 0 = wLegWOpen ∧
    ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW.data j = zeroLeg
  pflL : ∃ fL, c.accts wPflL = some fL ∧ fL.owner = wPid ∧ fL.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fL.data = wHdrLOpen ∧
    portfolioLayout.readSlotBytes fL.data 0 = wLegLOpen ∧
    ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg
  vlt : ∃ v, c.accts wVlt = some v ∧ v.owner = splTokenProgId ∧ v.data.size = 165 ∧
    v.splMint = wMint ∧ v.splOwner = wVlt ∧ v.splAmount = 3520 ∧
    v.splState = 1 ∧ v.splDelegateOpt = 0 ∧ byteArrayReadU32 v.data 109 = 0
  onlyPfl : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL
  onlyMkt : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt
  clean : ∀ k, k ≠ wDex → k ≠ wVlt → k ≠ wPayer → k ≠ wMkt → k ≠ wPflW → k ≠ wPflL →
    k ≠ wTokIns → k ≠ wTokW → k ≠ wTokL → c.accts k = wC0.accts k

theorem trace_append {log1 log2 : List DebtStepRec} {c0 c1 c2 : Chain}
    (t1 : DebtChainTrace wW log1 c0 c1) (t2 : DebtChainTrace wW log2 c1 c2) :
    DebtChainTrace wW (log1 ++ log2) c0 c2 := by
  induction t2 with
  | refl _ => simpa only [List.append_nil] using t1
  | step _ hr1 hr2 hs ih =>
    rw [← List.append_assoc]
    exact DebtChainTrace.step (ih t1) hr1 hr2 hs

theorem openAt_noSat {px sl : UInt64} {c : Chain} (hPxLo : 1000 ≤ px.toNat) (hPxHi : px.toNat ≤ 1771)
    (hO : OpenAt px sl c) : AllActiveNoSatLoss wPid c := by
  obtain ⟨m, hm, -, -, hmR⟩ := hO.mkt
  obtain ⟨fW, hfW, -, -, -, hfW0, hfWRest⟩ := hO.pflW
  obtain ⟨fL, hfL, -, -, -, hfL0, hfLRest⟩ := hO.pflL
  intro mk mA pk pA j hma hmi hpa hpi hj hAct _
  have hMkEq := hO.onlyMkt mk mA hma hmi
  subst hMkEq
  rw [hm] at hma
  cases hma
  have hM : mktOf m = wMktAt px sl := hmR
  have hPk := hO.onlyPfl pk pA hpa hpi
  have hKSc : K_SCALE.toNat = 10_000 := rfl
  have hKZ : K_ZERO.toNat = 0x4000000000000000 := rfl
  have hPS : POS_SCALE.toNat = 1_000_000 := rfl
  have hDiff : (px - 1000).toNat = px.toNat - 1000 :=
    UInt64.toNat_sub_of_le px 1000 (UInt64.le_iff_toNat_le.mpr hPxLo)
  have hMul : ((px - 1000) * K_SCALE).toNat = (px.toNat - 1000) * 10_000 := by
    rw [UInt64.toNat_mul, hDiff, hKSc, Nat.mod_eq_of_lt (by omega)]
  by_cases hj0 : j = 0
  · subst hj0
    rcases hPk with rfl | rfl
    · rw [hfW] at hpa
      cases hpa
      have hL : legOf fW 0 = wLegWOpen := hfW0
      rw [hL, hM]
      unfold NoSatLoss TypedChainComposition.kSideOf wLegWOpen openedLeg wMktAt
      dsimp only
      have hKL : (K_ZERO + (px - 1000) * K_SCALE).toNat = K_ZERO.toNat + (px.toNat - 1000) * 10_000 := by
        rw [u64_add_toNat_noWrap (by omega), hMul]
      have hK0 : wMktInit.kLong.toNat = K_ZERO.toNat := rfl
      rw [ite_eq_left rfl, show ((SIDE_LONG == SIDE_LONG) = true) from rfl, ite_eq_left rfl, hKL, hK0]
      have hSub0 : K_ZERO.toNat - (K_ZERO.toNat + (px.toNat - 1000) * 10_000) = 0 := by omega
      rw [hSub0, Nat.mul_zero]
      exact Nat.zero_le _
    · rw [hfL] at hpa
      cases hpa
      have hL : legOf fL 0 = wLegLOpen := hfL0
      rw [hL, hM]
      unfold NoSatLoss TypedChainComposition.kSideOf wLegLOpen openedLeg wMktAt
      dsimp only
      have hKS : (K_ZERO - (px - 1000) * K_SCALE).toNat = K_ZERO.toNat - (px.toNat - 1000) * 10_000 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMul]
      have hK0 : wMktInit.kShort.toNat = K_ZERO.toNat := rfl
      rw [ite_eq_right (by decide : SIDE_SHORT ≠ SIDE_LONG),
        ite_eq_right (by decide : ¬ ((SIDE_SHORT == SIDE_LONG) = true)), hKS, hK0]
      have hD : D = 10_000_000_000 := rfl
      have hMax : UInt64.size - 1 = 2 ^ 64 - 1 := rfl
      rw [hPS, hD, hMax]
      omega
  · rcases hPk with rfl | rfl
    · rw [hfW] at hpa
      cases hpa
      have hZ := hfWRest j hj hj0
      have hEq : (legOf fW j).active = (portfolioLayout.readSlotBytes fW.data j).active := rfl
      rw [hEq, hZ] at hAct
      exact absurd rfl hAct
    · rw [hfL] at hpa
      cases hpa
      have hZ := hfLRest j hj hj0
      have hEq : (legOf fL j).active = (portfolioLayout.readSlotBytes fL.data j).active := rfl
      rw [hEq, hZ] at hAct
      exact absurd rfl hAct

#print axioms openAt_noSat

end Percolator.Verify.TypedResolveDebtWitnessMid1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMid1."
