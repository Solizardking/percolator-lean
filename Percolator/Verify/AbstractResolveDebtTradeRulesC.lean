import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRulesB

/-!
# Settle, Free & Open-Commit `TradeDebtStep` Rules (Issue #158)
-/

namespace Percolator.Verify.AbstractResolveDebtTradeRulesC

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB

private theorem ofNat_lt8'' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat_of_lt' (by
    change j < 2 ^ 64
    omega)]
  exact hj

theorem refreshSatExcess_of_settled {M : Market} {l : Leg}
    (h : l.side = SIDE_FLAT ∨ l.entryK = Percolator.Core.Kernels.Specs.kSideOf M l.side) :
    refreshSatExcess M l = 0 := by
  rcases h with hf | he
  · exact refreshSatExcess_of_flat hf
  · unfold refreshSatExcess
    have hEq : l.entryK.toNat = TypedChainComposition.kSideOf M l.side := by
      rw [he]
      unfold Percolator.Core.Kernels.Specs.kSideOf TypedChainComposition.kSideOf
      split
      · rfl
      · rfl
    rw [hEq, Nat.sub_self]
    simp only [Nat.mul_zero, satExcess, TypedAdlSafety.ceilDivN]
    split
    · simp
    · rfl

theorem settle_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {idx cur ret : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hi : idx.toNat < 8) (room : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt pL idx)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt pL idx)).market = mk)
    (h : settleAndRefreshLeg d m pL idx cur false s = .ok ret t) :
    StackStep s t 56 ∧
    TradeDebtStep pid c mk m pL pS s t ∧
    (∀ ext u, TradeDebtState pid c mk m pL pS ext u s →
      LegPosFieldsEq (Leg.read s (legPtrAt pL idx)) (Leg.read t (legPtrAt pL idx)) ∧
      ((Leg.read t (legPtrAt pL idx)).side ≠ SIDE_FLAT →
        0 < (Leg.read t (legPtrAt pL idx)).rawBasis.toNat →
        (Leg.read t (legPtrAt pL idx)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read t m) (Leg.read t (legPtrAt pL idx)).side)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  obtain ⟨st, _⟩ := AbstractPoolBucketTradeRules.settle_rule qf.pfL hi room.1 room.2 h
  have hPres := settleAndRefreshLeg_pres qf.pfL hi cur hAct room h
  have mem : MemStackOr s t (TriWall d m pL) := hPres.2.2.2.2.2.1.to_memStackOr room.2
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hp => by
      rcases hx with hd | hm | hl
      · exact not_inSpan_of_spansDisjoint qf.pfS.dp hp hd
      · exact not_inSpan_of_spansDisjoint qf.pfS.mp hp hm
      · exact not_inSpan_of_spansDisjoint qf.disjLS hp hl
  have hStepAll : ∀ ext u, TradeDebtState pid c mk m pL pS ext u s →
      (Market.read t m).kLong = (Market.read s m).kLong ∧
      (Market.read t m).kShort = (Market.read s m).kShort ∧
      svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS ≤
        svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS ∧
      TradeDebtState pid c mk m pL pS ext
        (u + ((svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS) -
              (svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS))) t ∧
      OtherMktEq mk s t pL ∧ OtherMktEq mk s t pS ∧
      LegPosFieldsEq (Leg.read s (legPtrAt pL idx)) (Leg.read t (legPtrAt pL idx)) ∧
      ((Leg.read t (legPtrAt pL idx)).side ≠ SIDE_FLAT →
        0 < (Leg.read t (legPtrAt pL idx)).rawBasis.toNat →
        (Leg.read t (legPtrAt pL idx)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read t m) (Leg.read t (legPtrAt pL idx)).side) := by
    intro ext u hSt
    have hOk1 : MktDebtOk (Market.read s m) (svmPflLegs mk s pL ++ (svmPflLegs mk s pS ++ ext)) u := by
      simpa only [List.append_assoc] using hSt.1
    obtain ⟨_, hOk2, hMPos, _, hLPos, hSet, hOth, _⟩ :=
      settle_svmPflLegs_step qf.pfL hi room hAct hMk (hSt.2.1 idx hi).1 h hOk1
    have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
      rw [svmPflSat_eq_of_k hMPos.2.2.2.1 hMPos.2.2.2.2.1]
      unfold svmPflSat
      exact congrArg List.sum (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        simp only [hLS (UInt64.ofNat j) (ofNat_lt8'' hj8)])
    have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
      unfold svmPflLegs
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        exact hLS (UInt64.ofNat j) (ofNat_lt8'' hj8))
    have hSetEq : (Leg.read t (legPtrAt pL idx)).side ≠ SIDE_FLAT →
        0 < (Leg.read t (legPtrAt pL idx)).rawBasis.toNat →
        (Leg.read t (legPtrAt pL idx)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read t m) (Leg.read t (legPtrAt pL idx)).side := by
      intro hne hpos
      apply UInt64.toNat_inj.mp
      rw [hSet hne hpos]
      unfold TypedChainComposition.kSideOf Percolator.Core.Kernels.Specs.kSideOf
      split
      · rfl
      · rfl
    have hSatEq : svmPflSat mk (Market.read s m) s pL =
        svmPflSat mk (Market.read t m) t pL +
          refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL idx)) := by
      have hU := svmPflSat_slot_update (mk := mk) (M0 := Market.read s m) (M1 := Market.read t m) hi
        hMPos.2.2.2.1 hMPos.2.2.2.2.1 hOth
      have hPreCond : ((Leg.read s (legPtrAt pL idx)).active != 0 &&
          (Leg.read s (legPtrAt pL idx)).market == mk) = true := by simp [hAct, hMk]
      have hPostCond : ((Leg.read t (legPtrAt pL idx)).active != 0 &&
          (Leg.read t (legPtrAt pL idx)).market == mk) = true := by simp [hLPos.1, hLPos.2.1, hAct, hMk]
      rw [hPreCond, hPostCond] at hU
      simp only [↓reduceIte] at hU
      have hZ : refreshSatExcess (Market.read s m) (Leg.read t (legPtrAt pL idx)) = 0 := by
        by_cases hf : (Leg.read t (legPtrAt pL idx)).side = SIDE_FLAT
        · exact refreshSatExcess_of_flat hf
        · have hpos : 0 < (Leg.read t (legPtrAt pL idx)).rawBasis.toNat := by
            have w0 := hSt.2.1 idx hi
            have hne0 : (Leg.read s (legPtrAt pL idx)).side ≠ SIDE_FLAT := by rwa [← hLPos.2.2.2.1]
            have hrb0 : (Leg.read s (legPtrAt pL idx)).rawBasis ≠ 0 := fun e => hne0 (w0.2.1.mpr e)
            have hrb1 : (Leg.read t (legPtrAt pL idx)).rawBasis ≠ 0 := by rwa [hLPos.2.2.2.2]
            exact Nat.pos_of_ne_zero fun e => hrb1 (UInt64.toNat_inj.mp e)
          rw [← refreshSatExcess_of_k_eq hMPos.2.2.2.1 hMPos.2.2.2.2.1]
          exact refreshSatExcess_of_settled (Or.inr (hSetEq hf hpos))
      rw [hZ] at hU
      omega
    have hDiff : (svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS) -
        (svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS) =
        refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL idx)) := by omega
    refine ⟨hMPos.2.2.2.1, hMPos.2.2.2.2.1, by omega, ?_,
      otherMktEq_of_slot_mk hi hOth (Or.inr hMk) (Or.inr (hLPos.2.1.trans hMk)),
      otherMktEq_of_legs hLS, hLPos, hSetEq⟩
    rw [hDiff]
    refine ⟨?_, fun j hj => ?_, fun j hj => hLS j hj ▸ hSt.2.2 j hj⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOk2
      rw [← hLegsS, ← List.append_assoc] at hOk2
      exact hOk2
    · by_cases hji : j = idx
      · subst j
        have w0 := hSt.2.1 idx hi
        exact ⟨hLPos.2.2.2.1 ▸ w0.1,
          ⟨fun hf => hLPos.2.2.2.2 ▸ w0.2.1.mp (hLPos.2.2.2.1 ▸ hf),
           fun hz => hLPos.2.2.2.1 ▸ w0.2.1.mpr (hLPos.2.2.2.2 ▸ hz)⟩,
          fun ha => hLPos.2.1 ▸ w0.2.2 (hLPos.1 ▸ ha)⟩
      · rw [hOth j hj hji]
        exact hSt.2.1 j hj
  exact ⟨st, ⟨st.2, fun ext u hSt =>
    let r := hStepAll ext u hSt
    ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩⟩,
    fun ext u hSt => (hStepAll ext u hSt).2.2.2.2.2.2, hLS⟩

theorem free_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {idx : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hi : idx.toNat < 8)
    (hMk : (Leg.read s (legPtrAt pL idx)).active = 0 ∨ (Leg.read s (legPtrAt pL idx)).market = mk)
    (h : freeLegIfEmpty pL idx s = .ok () t) :
    StackStep s t 0 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨st, _⟩ := AbstractPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hi h
  obtain ⟨hMkt, hOth, hBr, hSums⟩ := freeLegIfEmpty_debt qf.pfL hi h
  have hSpec := freeLegIfEmpty_spec qf.pfL idx hi s t h
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := fun j hj =>
    Leg.read_eq_of_mem_agree (qf.pfS.leg hj).vl fun x hx =>
      (hSpec.1 x (by
        rintro (hStk | ⟨seg, hSeg, hInS⟩)
        · have h1 : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          have h2 := (qf.pfS.leg hj).vl.1
          unfold inSpan at hx
          omega
        · have hEq := List.mem_singleton.mp hSeg
          rw [hEq] at hInS
          have hInL : inSpan (legPtrAt pL idx) Leg.size x := by simpa only [inFieldSpan, UInt64.add_zero] using hInS
          exact not_inSpan_of_spansDisjoint qf.disjLS
            (legLayout.elemSpan_sub_totalSpan qf.pfS.vp hj ((legLayout_ptr pS j).symm ▸ hx))
            (legLayout.elemSpan_sub_totalSpan qf.pfL.vp hi ((legLayout_ptr pL idx).symm ▸ hInL)))).symm
  rcases hBr with hKeep | ⟨hZero, hSideFl, _⟩
  · have hAllL : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := fun j hj =>
      if e : j = idx then e ▸ hKeep else hOth j hj e
    exact ⟨st, TradeDebtStep.of_pres (hMkt ▸ mktDebtFieldsEq_refl _) hAllL hLS st.2⟩
  · have hSatL : svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL := by
      have hU := svmPflSat_slot_update (mk := mk) (M0 := Market.read s m) (M1 := Market.read t m) hi
        (congrArg Market.kLong hMkt) (congrArg Market.kShort hMkt) hOth
      have hz0 : (if (Leg.read s (legPtrAt pL idx)).active != 0 && (Leg.read s (legPtrAt pL idx)).market == mk then
          refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL idx)) else 0) = 0 := by
        rw [refreshSatExcess_of_flat hSideFl]
        split
        · rfl
        · rfl
      have hz1 : (if (Leg.read t (legPtrAt pL idx)).active != 0 && (Leg.read t (legPtrAt pL idx)).market == mk then
          refreshSatExcess (Market.read s m) (Leg.read t (legPtrAt pL idx)) else 0) = 0 := by
        rw [hZero]
        rfl
      rw [hz0, hz1] at hU
      omega
    have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
      rw [svmPflSat_eq_of_k (congrArg Market.kLong hMkt) (congrArg Market.kShort hMkt)]
      unfold svmPflSat
      exact congrArg List.sum (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        simp only [hLS (UInt64.ofNat j) (ofNat_lt8'' hj8)])
    have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
      unfold svmPflLegs
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        exact hLS (UInt64.ofNat j) (ofNat_lt8'' hj8))
    refine ⟨st, ⟨st.2, fun ext u hSt => ⟨congrArg Market.kLong hMkt, congrArg Market.kShort hMkt, by omega, ?_,
      otherMktEq_of_slot_mk hi hOth hMk (Or.inl (hZero ▸ rfl)),
      otherMktEq_of_legs hLS⟩⟩⟩
    rw [hSatL, hSatS, Nat.sub_self, Nat.add_zero]
    refine ⟨?_, fun j hj => ?_, fun j hj => hLS j hj ▸ hSt.2.2 j hj⟩
    · rw [hMkt, hLegsS]
      have hS0 := hSums mk (Market.read s m)
      refine mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hSt.1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.1)
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.1)
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.2.1)
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.2.2)
    · by_cases hji : j = idx
      · subst j
        rw [hZero]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => (ha rfl).elim⟩
      · rw [hOth j hj hji]
        exact hSt.2.1 j hj

#print axioms settle_debt_step
#print axioms free_debt_step

end Percolator.Verify.AbstractResolveDebtTradeRulesC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRulesC."
