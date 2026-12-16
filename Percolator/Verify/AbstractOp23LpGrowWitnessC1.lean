import Percolator.Verify.AbstractOp23LpGrowWitnessC2

/-!
Tx 1 (`mode = 1`, `takerIsLong = 1`, `maxQty = 200_000`) prefix check, REAL compiled
`OracleAmmMatcher.entrypoint` verification, and kernel-checked pre-Core facts for Issue #157
Witness C.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowWitnessC1

open LeanSVM LeanSVM.Verify Percolator.Core.Kernels Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractOp23LpGrowWitnessFixture Percolator.Verify.AbstractOp23LpGrowWitnessCommon
open Percolator.Verify.AbstractOp23LpGrowWitnessStep Percolator.Verify.AbstractOp23LpGrowWitnessAmm
open Percolator.Verify.AbstractOp23LpGrowWitnessCSteps

theorem gC1_prefix :
    gPrefixProp gStateCaseC1 gC1Offer 999000 200000 gC1M0 gC1HT gC1HL gC1LT gC1LL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

theorem gC1_amm : gAmmEntryProp gStateCaseC1 999000 200000 := by
  unfold gAmmEntryProp
  decide +kernel

theorem gC1_modeRead :
    (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000).readU8 (gArgsBufV + TradeArgs.modeOff) = 1 := by
  decide +kernel

def gC1ZeroTkAux (sK : SvmState) : Prop :=
  Leg.read sK (legPtrAt gTakerDataV 2) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 3) = zeroLeg ∧
  Leg.read sK (legPtrAt gTakerDataV 4) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 5) = zeroLeg ∧
  Leg.read sK (legPtrAt gTakerDataV 6) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 7) = zeroLeg

theorem gC1_zeroTk : gC1ZeroTkAux (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000) := by
  unfold gC1ZeroTkAux
  decide +kernel

def gC1ZeroLpAux (sK : SvmState) : Prop :=
  Leg.read sK (legPtrAt gLpDataV 1) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 2) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 3) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 4) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 5) = zeroLeg ∧ Leg.read sK (legPtrAt gLpDataV 6) = zeroLeg ∧
  Leg.read sK (legPtrAt gLpDataV 7) = zeroLeg

theorem gC1_zeroLp : gC1ZeroLpAux (gStateCoreOf gStateCaseC1 gC1Offer 999000 200000) := by
  unfold gC1ZeroLpAux
  decide +kernel

theorem tail_zero_c1 {f : UInt64 → Leg}
    (h : f 2 = zeroLeg ∧ f 3 = zeroLeg ∧ f 4 = zeroLeg ∧ f 5 = zeroLeg ∧ f 6 = zeroLeg ∧ f 7 = zeroLeg)
    (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : f j = zeroLeg :=
  AbstractOp23LpGrowWitnessC2Pre.tail_eq_c2 h j hj h0 h1

theorem gC1_mcDisj : ∀ x, inSpan gMcDataV AmmOff.size x →
    ¬ AbstractTradeWire3.QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x := by
  intro x hx hqw
  have hB : gDDataV.toNat + Dex.size.toNat ≤ gMcDataV.toNat ∧
      gMcDataV.toNat + AmmOff.size.toNat ≤ gMkt1DataV.toNat ∧
      gTakerDataV.toNat + PflOff.size.toNat ≤ gMcDataV.toNat ∧
      gLpDataV.toNat + PflOff.size.toNat ≤ gMcDataV.toNat := by decide
  have h1 := hx.1
  have h2 := hx.2
  rcases hqw with h | h | h | h
  all_goals
    have := h.1
    have := h.2
    omega

end Percolator.Verify.AbstractOp23LpGrowWitnessC1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowWitnessC1."
