import Percolator.Verify.TypedOp23SettledWitnessK2Fix
import Percolator.Verify.TypedOp23SettledWitnessOffer

/-!
Concrete `k = 2` prefix extraction (`k2Front_ok`, `k2Cpi_ok`, `k2Setup_ok`, `k2Parse_ok`,
`k2Loop_vals`) and `matcherOfferRead` / `findLegLoop` helpers for the Issue #145 `k = 2` witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2Vals

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedOp23SettledWitnessK2Fix

def k2CtxBufV : Ptr := 12884901312
def k2MktArrV : Ptr := 12884901784
def k2ArgsBufV : Ptr := 12884900976
def k2FreshCtxV : Ptr := 12884901016

def k2Offer0 : MatcherOffer :=
  ⟨2, k2IxPtrV, k2MktArrV, k2McDataV, k2ArgsBufV, k2Mkt1AccV, 1, 1, 1000000, 0⟩
def k2Offer1 : MatcherOffer :=
  ⟨2, k2IxPtrV, k2MktArrV, k2McDataV, k2ArgsBufV, k2Mkt2AccV, 1, 1, 500000, 0⟩

theorem k2Loop_vals :
    k2Front.ctxBuf = k2CtxBufV ∧ k2Front.mktArr = k2MktArrV ∧
    k2StateLoop.stackSp = k2ArgsBufV ∧
    k2StateLoop.readU64 (k2CtxBufV + 32) = k2ArgsBufV ∧
    k2StateLoop.readU64 (k2ArgsBufV + TradeArgs.freshCtxOff) = k2FreshCtxV ∧
    k2StateLoop.readU64 (k2FreshCtxV + 0) = k2PidV ∧
    k2StateLoop.readU64 (k2FreshCtxV + 8) = k2MktArrV ∧
    k2StateLoop.readU64 (k2FreshCtxV + 16) = 2 ∧
    k2StateLoop.readU8 (k2IxPtrV + 2) = 1 ∧ k2StateLoop.readU8 (k2IxPtrV + 3) = 1 ∧
    k2StateLoop.readU64 (k2IxPtrV + 4) = 1000000 ∧ k2StateLoop.readU64 (k2IxPtrV + 12) = 0 ∧
    k2StateLoop.readU8 (k2IxPtrV + 20) = 1 ∧ k2StateLoop.readU8 (k2IxPtrV + 21) = 1 ∧
    k2StateLoop.readU64 (k2IxPtrV + 22) = 500000 ∧ k2StateLoop.readU64 (k2IxPtrV + 30) = 0 ∧
    k2StateLoop.readU64 (k2McDataV + 16) = 1001000 ∧
    k2StateLoop.readU64 (k2McDataV + 24) = 1000000 ∧
    k2StateLoop.readU64 (k2McDataV + 32) = 999000 ∧
    k2StateLoop.readU64 (k2McDataV + 40) = 500000 ∧
    readPubkey k2StateLoop (AccountView.keyPtr k2Mkt1AccV) = k2Mkt1Key ∧
    readPubkey k2StateLoop (AccountView.keyPtr k2Mkt2AccV) = k2Mkt2Key ∧
    readPubkey k2StateLoop (AccountView.ownerPtr k2Mkt2AccV) = k2ProgId ∧
    readPubkey k2StateLoop k2PidV = k2ProgId ∧
    k2StateLoop.readU64 (k2Mkt2AccV + ABI.accDataLenOffset) = Market.size ∧
    ((Leg.read k2StateLoop (legPtrAt k2TakerDataV 2)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2TakerDataV 3)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2TakerDataV 4)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2TakerDataV 5)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2TakerDataV 6)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2TakerDataV 7)).active = 0) ∧
    ((Leg.read k2StateLoop (legPtrAt k2LpDataV 2)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2LpDataV 3)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2LpDataV 4)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2LpDataV 5)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2LpDataV 6)).active = 0 ∧
     (Leg.read k2StateLoop (legPtrAt k2LpDataV 7)).active = 0) ∧
    1 ≤ k2Parsed.2.2.1.len.toNat ∧ k2State0.readU8 k2Parsed.2.2.1.ptr = 23 := by
  decide +kernel

theorem k2K_eq_two : k2Front.k.toNat = 2 := by
  rw [k2Prefix_ok.2.2.2.2.2.2.2.2.2.2.2.1]
  rfl

theorem k2Front_ok : matcherFront ACC_MEM_LO k2State0 = .ok k2Front k2StateM := by
  have hOk := k2Prefix_ok.2.1
  unfold k2Front k2StateM
  change k2FrontStep = _
  cases h : k2FrontStep with
  | ok _ _ => rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem k2Cpi_ok :
    sysInvokeSignedC k2Front.wire.1 k2Front.wire.2.1 k2Front.wire.2.2 0 0 k2StateM = .ok 0 k2StateC := by
  have hOk := k2Prefix_ok.2.2.1
  unfold k2StateC
  change k2CpiStep = _
  cases h : k2CpiStep with
  | ok rc _ =>
    rw [h] at hOk
    have h0 : rc = 0 := beq_iff_eq.mp hOk
    subst h0
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem k2Setup_ok : matcherBackSetup k2Front k2StateC = .ok () k2StateLoop := by
  have hOk := k2Prefix_ok.2.2.2.1
  unfold k2StateLoop
  change k2SetupStep = _
  cases h : k2SetupStep with
  | ok u _ =>
    cases u
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem k2Parse_ok :
    parseIxOnly ACC_MEM_LO k2State0 =
      .ok (k2Parsed.1, k2Parsed.2.1, k2Parsed.2.2.1, k2Parsed.2.2.2) k2State0 := by
  have hOk := k2Prefix_ok.1
  unfold k2Parsed
  change k2ParseStep = _
  cases h : k2ParseStep with
  | ok v s' =>
    have hs : s' = k2State0 := PureM.parseIxOnly ACC_MEM_LO k2State0 v s' h
    subst hs
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem k2Offer0_read : matcherOfferRead k2Front.ctxBuf 0 k2StateLoop = .ok k2Offer0 k2StateLoop := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  have c0 : k2StateLoop.readU64 (k2CtxBufV + 0) = k2IxPtrV := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c8 : k2StateLoop.readU64 (k2CtxBufV + 8) = k2MktArrV :=
    (hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hv.2.1
  have c16 : k2StateLoop.readU64 (k2CtxBufV + 16) = k2McDataV := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c24 : k2StateLoop.readU64 (k2CtxBufV + 24) = 2 := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m0 : k2StateLoop.readU64 (k2MktArrV + 0 * 8) = k2Mkt1AccV :=
    hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i0 : k2StateLoop.readU8 (k2IxPtrV + (2 + (0 : UInt64) * 18)) = 1 := hv.2.2.2.2.2.2.2.2.1
  have i1 : k2StateLoop.readU8 (k2IxPtrV + (2 + (0 : UInt64) * 18 + 1)) = 1 := hv.2.2.2.2.2.2.2.2.2.1
  have i2 : k2StateLoop.readU64 (k2IxPtrV + (2 + (0 : UInt64) * 18 + 2)) = 1000000 := hv.2.2.2.2.2.2.2.2.2.2.1
  have i10 : k2StateLoop.readU64 (k2IxPtrV + (2 + (0 : UInt64) * 18 + 10)) = 0 := hv.2.2.2.2.2.2.2.2.2.2.2.1
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 k2Offer0
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hv.1, c0, c8, c16, c24, hv.2.2.2.1,
    m0, i0, i1, i2, i10]

theorem k2Offer1_read : matcherOfferRead k2Front.ctxBuf 1 k2StateLoop = .ok k2Offer1 k2StateLoop := by
  have hp := k2Prefix_ok
  have hv := k2Loop_vals
  have c0 : k2StateLoop.readU64 (k2CtxBufV + 0) = k2IxPtrV := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c8 : k2StateLoop.readU64 (k2CtxBufV + 8) = k2MktArrV :=
    (hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hv.2.1
  have c16 : k2StateLoop.readU64 (k2CtxBufV + 16) = k2McDataV := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c24 : k2StateLoop.readU64 (k2CtxBufV + 24) = 2 := hv.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m1 : k2StateLoop.readU64 (k2MktArrV + 1 * 8) = k2Mkt2AccV :=
    hv.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i0 : k2StateLoop.readU8 (k2IxPtrV + (2 + (1 : UInt64) * 18)) = 1 := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i1 : k2StateLoop.readU8 (k2IxPtrV + (2 + (1 : UInt64) * 18 + 1)) = 1 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i2 : k2StateLoop.readU64 (k2IxPtrV + (2 + (1 : UInt64) * 18 + 2)) = 500000 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i10 : k2StateLoop.readU64 (k2IxPtrV + (2 + (1 : UInt64) * 18 + 10)) = 0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 k2Offer1
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hv.1, c0, c8, c16, c24, hv.2.2.2.1,
    m1, i0, i1, i2, i10]

theorem k2FindLeg0 {p : Ptr} {L : Leg}
    (hRd : Leg.read k2StateLoop (legPtrAt p 0) = L) (hAct : L.active = 1) (hMid : L.marketId = 1) :
    findLegLoop p 1 0 k2StateLoop = .ok 0 k2StateLoop := by
  unfold findLegLoop
  simp only [show ¬ ((0 : UInt64) ≥ MAX_LEGS) by decide, ↓reduceDIte]
  have hA : k2StateLoop.readU8 (legPtrAt p 0 + Leg.activeOff) = 1 :=
    (congrArg Leg.active hRd).trans hAct
  have hM : k2StateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) = 1 :=
    (congrArg Leg.marketId hRd).trans hMid
  have ha : (k2StateLoop.readU8 (legPtrAt p 0 + Leg.activeOff) != 0) = true := by
    rw [hA]
    rfl
  have hm : (k2StateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) == 1) = true := by
    rw [hM]
    rfl
  refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
  simp only [ha, ↓reduceIte]
  refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
  simp only [hm, ↓reduceIte]
  rfl

theorem k2FindLeg1 {p : Ptr} {L0 L1 : Leg}
    (hRd0 : Leg.read k2StateLoop (legPtrAt p 0) = L0) (hMid0 : L0.marketId = 1)
    (hRd1 : Leg.read k2StateLoop (legPtrAt p 1) = L1) (hAct1 : L1.active = 1) (hMid1 : L1.marketId = 2) :
    findLegLoop p 2 0 k2StateLoop = .ok 1 k2StateLoop := by
  unfold findLegLoop
  simp only [show ¬ ((0 : UInt64) ≥ MAX_LEGS) by decide, ↓reduceDIte]
  have hM0 : k2StateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) = 1 :=
    (congrArg Leg.marketId hRd0).trans hMid0
  have hm0 : (k2StateLoop.readU64 (legPtrAt p 0 + Leg.marketIdOff) == 2) = false := by
    rw [hM0]
    rfl
  have hTail : findLegLoop p 2 1 k2StateLoop = .ok 1 k2StateLoop := by
    unfold findLegLoop
    simp only [show ¬ ((1 : UInt64) ≥ MAX_LEGS) by decide, ↓reduceDIte]
    have hA1 : k2StateLoop.readU8 (legPtrAt p 1 + Leg.activeOff) = 1 :=
      (congrArg Leg.active hRd1).trans hAct1
    have hM1 : k2StateLoop.readU64 (legPtrAt p 1 + Leg.marketIdOff) = 2 :=
      (congrArg Leg.marketId hRd1).trans hMid1
    have ha1 : (k2StateLoop.readU8 (legPtrAt p 1 + Leg.activeOff) != 0) = true := by
      rw [hA1]
      rfl
    have hm1 : (k2StateLoop.readU64 (legPtrAt p 1 + Leg.marketIdOff) == 2) = true := by
      rw [hM1]
      rfl
    refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
    simp only [ha1, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
    simp only [hm1, ↓reduceIte]
    rfl
  refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
  by_cases ha0 : (k2StateLoop.readU8 (legPtrAt p 0 + Leg.activeOff) != 0) = true
  · simp only [ha0, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨_, k2StateLoop, rfl, ?_⟩
    simp only [hm0, Bool.false_eq_true, ↓reduceIte, show (0 : UInt64) + 1 = 1 from rfl]
    exact hTail
  · simp only [ha0, show (0 : UInt64) + 1 = 1 from rfl]
    exact hTail

end Percolator.Verify.TypedOp23SettledWitnessK2Vals

#print axioms Percolator.Verify.TypedOp23SettledWitnessK2Vals.k2Loop_vals
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2Vals."
