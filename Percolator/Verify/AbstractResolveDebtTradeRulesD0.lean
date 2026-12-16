import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRulesC
/-! Split helper for `AbstractResolveDebtTradeRulesD` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtTradeRulesD0
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB AbstractResolveDebtTradeRulesC
theorem ofNat_lt8d {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat_of_lt' (by
    change j < 2 ^ 64
    omega)]
  exact hj

theorem credit_sat_other {mk : Pubkey} {d m pL pS : Ptr} {i : UInt64} {targetSide : UInt8}
    {rawAdd cur : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hi : i.toNat < 8) (room : StackRoom s 40)
    (hAct : (Leg.read s (legPtrAt pL i)).active ≠ 0) (hMk : (Leg.read s (legPtrAt pL i)).market = mk)
    (hPreSide : (Leg.read s (legPtrAt pL i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt pL i)).side = targetSide)
    (hSettled : (Leg.read s (legPtrAt pL i)).side = targetSide →
      (Leg.read s (legPtrAt pL i)).entryK = Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) targetSide)
    (h : creditLegRaw m pL i targetSide rawAdd cur s = .ok () t) :
    StackStep s t 40 ∧
    svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL ∧
    svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS ∧
    svmPflLegs mk t pS = svmPflLegs mk s pS ∧
    OtherMktEq mk s t pL ∧ OtherMktEq mk s t pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  have hPres := creditLegRaw_pres qf.pfL hi targetSide rawAdd cur hAct room h
  have mem : MemStackOr s t (MktPflWall m pL) := hPres.2.2.2.2.2.1.to_memStackOr room.2
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hp =>
      hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)
  obtain ⟨⟨a, hM⟩, _, hMkT, _, hSideT, hEkT, _, hOth⟩ := creditLegRaw_debt qf.pfL hi targetSide rawAdd cur room h
  have hkL : (Market.read t m).kLong = (Market.read s m).kLong := by rw [hM]
  have hkS : (Market.read t m).kShort = (Market.read s m).kShort := by rw [hM]
  have hPreZ : refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL i)) = 0 := by
    rcases hPreSide with hf | hs
    · exact refreshSatExcess_of_flat hf
    · exact refreshSatExcess_of_settled (Or.inr (hs ▸ hSettled hs))
  have hPostZ : refreshSatExcess (Market.read s m) (Leg.read t (legPtrAt pL i)) = 0 := by
    apply refreshSatExcess_of_settled
    refine Or.inr ?_
    rw [hSideT, hEkT]
    by_cases hf : (Leg.read s (legPtrAt pL i)).side = SIDE_FLAT
    · simp only [hf, ↓reduceIte]
    · simp only [hf, ↓reduceIte]
      have hs : (Leg.read s (legPtrAt pL i)).side = targetSide := hPreSide.resolve_left hf
      rw [hs]
      exact hSettled hs
  have hSatL : svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL := by
    have hU := svmPflSat_slot_update (mk := mk) (M0 := Market.read s m) (M1 := Market.read t m) hi hkL hkS hOth
    rw [hPreZ, hPostZ] at hU
    simp only [ite_self] at hU
    omega
  have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
    rw [svmPflSat_eq_of_k hkL hkS]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hLS (UInt64.ofNat j) (ofNat_lt8d hj8)])
  have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hLS (UInt64.ofNat j) (ofNat_lt8d hj8))
  exact ⟨hPres.2.2.2.2.2.2.1, hSatL, hSatS, hLegsS,
    otherMktEq_of_slot_mk hi hOth (Or.inr hMk) (Or.inr (hMkT.trans hMk)), otherMktEq_of_legs hLS, hLS⟩

theorem debit_sat_other {mk : Pubkey} {d m pL pS : Ptr} {i : UInt64} {rawSub cur : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (hi : i.toNat < 8) (room : StackRoom s 40)
    (hLe : rawSub.toNat ≤ (Leg.read s (legPtrAt pL i)).rawBasis.toNat)
    (hAct : (Leg.read s (legPtrAt pL i)).active ≠ 0) (hMk : (Leg.read s (legPtrAt pL i)).market = mk)
    (hSettled : (Leg.read s (legPtrAt pL i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) (Leg.read s (legPtrAt pL i)).side)
    (h : debitLegRaw m pL i rawSub cur s = .ok () t) :
    StackStep s t 40 ∧
    svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL ∧
    svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS ∧
    svmPflLegs mk t pS = svmPflLegs mk s pS ∧
    OtherMktEq mk s t pL ∧ OtherMktEq mk s t pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  have hPres := debitLegRaw_pres qf.pfL hi rawSub cur hAct room h
  have mem : MemStackOr s t (MktPflWall m pL) := hPres.2.2.2.2.2.1.to_memStackOr room.2
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hp =>
      hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)
  obtain ⟨⟨a, hM⟩, _, hMkT, _, hEkT, _, hSideT, hOth⟩ := debitLegRaw_debt qf.pfL hi rawSub cur room hLe h
  have hkL : (Market.read t m).kLong = (Market.read s m).kLong := by rw [hM]
  have hkS : (Market.read t m).kShort = (Market.read s m).kShort := by rw [hM]
  have hPreZ : refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL i)) = 0 :=
    refreshSatExcess_of_settled (Or.inr hSettled)
  have hPostZ : refreshSatExcess (Market.read s m) (Leg.read t (legPtrAt pL i)) = 0 := by
    apply refreshSatExcess_of_settled
    by_cases hRem : (Leg.read s (legPtrAt pL i)).rawBasis - rawSub = 0
    · left
      rw [hSideT, ite_eq_left hRem]
    · right
      rw [hSideT, ite_eq_right hRem, hEkT]
      exact hSettled
  have hSatL : svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL := by
    have hU := svmPflSat_slot_update (mk := mk) (M0 := Market.read s m) (M1 := Market.read t m) hi hkL hkS hOth
    rw [hPreZ, hPostZ] at hU
    simp only [ite_self] at hU
    omega
  have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
    rw [svmPflSat_eq_of_k hkL hkS]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hLS (UInt64.ofNat j) (ofNat_lt8d hj8)])
  have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hLS (UInt64.ofNat j) (ofNat_lt8d hj8))
  exact ⟨hPres.2.2.2.2.2.2.1, hSatL, hSatS, hLegsS,
    otherMktEq_of_slot_mk hi hOth (Or.inr hMk) (Or.inr (hMkT.trans hMk)), otherMktEq_of_legs hLS, hLS⟩

#print axioms credit_sat_other
#print axioms debit_sat_other
end Percolator.Verify.AbstractResolveDebtTradeRulesD0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRulesD0."
