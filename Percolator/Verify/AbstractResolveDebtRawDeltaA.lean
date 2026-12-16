import Percolator.Verify.AbstractResolveDebtLegRaw
import Percolator.Verify.AbstractResolveDebtKernels
import LeanSVM.Verify.Hygiene
/-!
# Shared Raw-Leg Delta Helpers Part A (`findOrAlloc` + `creditLegRaw`, Issue #158)
Proves `findOrAllocLegSlot_satExcess` and `creditLegRaw_svmDelta` for reuse across
`liquidate` (Op 12), `trade` (Op 11), and `tradeWithMatcher` (Op 23).
-/
namespace Percolator.Verify.AbstractResolveDebtRawDeltaA
export Percolator.Verify.AbstractResolveDebtLegSlot (refreshSatExcess_of_k_eq refreshSatExcess_of_flat
  findOrAllocLegSlot_satExcess)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractResolveDebtBase AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractKernelInvPfl
theorem legUnreal_eq_zero_of_settled {M : Market} {L : Leg} {sd : UInt8}
    (_hSd : L.side = sd) (hVal : sd = SIDE_LONG ∨ sd = SIDE_SHORT)
    (hEk : L.entryK = Percolator.Core.Kernels.Specs.kSideOf M sd) :
    legUnreal (if sd = SIDE_LONG then M.kLong.toNat else M.kShort.toNat) L = 0 := by
  unfold legUnreal
  rcases hVal with rfl | rfl
  · simp only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte] at hEk ⊢
    rw [hEk]
    simp [Int.sub_self]
  · have hNe : (SIDE_SHORT == SIDE_LONG) = false := by decide
    have hNeP : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp only [Percolator.Core.Kernels.Specs.kSideOf, hNe, hNeP, Bool.false_eq_true, ↓reduceIte] at hEk ⊢
    rw [hEk]
    simp [Int.sub_self]
theorem creditLegRaw_svmDelta {pid mk : Pubkey} {db : AccountDb} {d m p : Ptr}
    (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (targetSide : UInt8)
    (rawAdd curSlot : UInt64) {s t : SvmState} (room : StackRoom s 40)
    (hPos : 0 < rawAdd.toNat)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (hTS : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hPreSide : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨
      (Leg.read s (legPtrAt p i)).side = targetSide)
    (hFlatRaw : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT →
      (Leg.read s (legPtrAt p i)).rawBasis = 0)
    (hSettled : (Leg.read s (legPtrAt p i)).side = targetSide →
      (Leg.read s (legPtrAt p i)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) targetSide)
    (h : creditLegRaw m p i targetSide rawAdd curSlot s = .ok () t) :
    (∃ a, Market.read t m = { Market.read s m with activeLegs := a }) ∧
    (Leg.read t (legPtrAt p i)).active ≠ 0 ∧
    (Leg.read t (legPtrAt p i)).market = mk ∧
    (Leg.read t (legPtrAt p i)).side = targetSide ∧
    (Leg.read t (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) targetSide ∧
    sideRaw SIDE_LONG (svmPflLegs mk t p) =
      sideRaw SIDE_LONG (svmPflLegs mk s p) + (if targetSide = SIDE_LONG then rawAdd.toNat else 0) ∧
    sideRaw SIDE_SHORT (svmPflLegs mk t p) =
      sideRaw SIDE_SHORT (svmPflLegs mk s p) + (if targetSide = SIDE_SHORT then rawAdd.toNat else 0) ∧
    unrealLong (Market.read s m) (svmPflLegs mk t p) =
      unrealLong (Market.read s m) (svmPflLegs mk s p) ∧
    unrealShort (Market.read s m) (svmPflLegs mk t p) =
      unrealShort (Market.read s m) (svmPflLegs mk s p) ∧
    (∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p)) ∧
    ((∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read s (legPtrAt p j))) →
      ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read t (legPtrAt p j))) := by
  obtain ⟨hM, hActT, hMkT, _, hSideT, hEkT, hRawT, hOth⟩ := creditLegRaw_debt pf hi targetSide rawAdd curSlot room h
  have hSideEq : (Leg.read t (legPtrAt p i)).side = targetSide := by
    rw [hSideT]
    rcases hPreSide with hF | hS
    · rw [ite_eq_left hF]
    · by_cases hF : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
      · rw [ite_eq_left hF]
      · rw [ite_eq_right hF, hS]
  have hEkEq : (Leg.read t (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) targetSide := by
    rw [hEkT]
    rcases hPreSide with hF | hS
    · rw [ite_eq_left hF]
    · by_cases hF : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
      · rw [ite_eq_left hF]
      · rw [ite_eq_right hF]
        exact hSettled hS
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hOptS : optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) = [Leg.read s (legPtrAt p i)] := by
    rw [hOf]
    unfold optSlotLeg
    simp [hAct, hMk]
  have hOptT : optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat))) = [Leg.read t (legPtrAt p i)] := by
    rw [hOf]
    unfold optSlotLeg
    simp [hActT, hAct, hMkT, hMk]
  have hP1 := svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi
  have hP2 := svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi
  have hO := svmOtherLegs_eq (mk := mk) hi hOth
  have hSideDelta (sd : UInt8) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
      sideRaw sd (svmPflLegs mk t p) =
        sideRaw sd (svmPflLegs mk s p) + (if targetSide = sd then rawAdd.toNat else 0) := by
    rw [sideRaw_perm hP2, hOptT, hO, sideRaw_perm hP1, hOptS]
    simp only [List.singleton_append, sideRaw, PureChainInvariants.sumBy, List.filter_cons, hSideEq]
    rcases hPreSide with hF | hS
    · have hNe : (SIDE_FLAT == sd) = false := by
        rcases hsd with rfl | rfl
        all_goals decide
      have hZero : (Leg.read s (legPtrAt p i)).rawBasis.toNat = 0 := by
        rw [hFlatRaw hF]
        rfl
      rw [hF, hNe]
      by_cases hEq : targetSide = sd
      · subst hEq
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hRawT, hZero,
          Nat.zero_add]
        omega
      · have hB : (targetSide == sd) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte, hEq, Nat.add_zero]
    · rw [hS]
      by_cases hEq : targetSide = sd
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hRawT]
        omega
      · have hB : (targetSide == sd) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte, hEq, Nat.add_zero]
  have hUnDelta (sd : UInt8) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
      sideUnreal sd (if sd = SIDE_LONG then (Market.read s m).kLong.toNat else (Market.read s m).kShort.toNat)
          (svmPflLegs mk t p) =
        sideUnreal sd (if sd = SIDE_LONG then (Market.read s m).kLong.toNat else (Market.read s m).kShort.toNat)
          (svmPflLegs mk s p) := by
    rw [sideUnreal_perm hP2, hOptT, hO, sideUnreal_perm hP1, hOptS]
    simp only [List.singleton_append, sideUnreal, List.filter_cons, hSideEq]
    have hZ2 := legUnreal_eq_zero_of_settled hSideEq hTS hEkEq
    by_cases hEq : targetSide = sd
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hZ2, Int.zero_add]
      rcases hPreSide with hF | hS
      · have hNe : (SIDE_FLAT == targetSide) = false := by
          rcases hTS with rfl | rfl
          all_goals decide
        rw [hF, hNe]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · have hZ1 := legUnreal_eq_zero_of_settled hS hTS (hSettled hS)
        rw [hS]
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hZ1, Int.zero_add]
    · have hB : (targetSide == sd) = false := beq_false_of_ne hEq
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      rcases hPreSide with hF | hS
      · have hNe : (SIDE_FLAT == sd) = false := by
          rcases hsd with rfl | rfl
          all_goals decide
        rw [hF, hNe]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hS, hB]
        simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hM, hActT ▸ hAct, hMkT.trans hMk, hSideEq, hEkEq,
    hSideDelta SIDE_LONG (Or.inl rfl), hSideDelta SIDE_SHORT (Or.inr rfl),
    by simpa only [unrealLong, ↓reduceIte] using hUnDelta SIDE_LONG (Or.inl rfl),
    by simpa only [unrealShort, show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte] using
      hUnDelta SIDE_SHORT (Or.inr rfl), ?_, ?_⟩
  · intro mk' M' hNe
    have hP1' := svmPflLegs_perm_split (mk := mk') (s := s) (p := p) hi
    have hP2' := svmPflLegs_perm_split (mk := mk') (s := t) (p := p) hi
    have hO' := svmOtherLegs_eq (mk := mk') hi hOth
    have hOptS' : optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) = [] := by
      rw [hOf]
      unfold optSlotLeg
      have hF : ((Leg.read s (legPtrAt p i)).market == mk') = false := beq_false_of_ne (hMk ▸ hNe.symm)
      simp [hF]
    have hOptT' : optSlotLeg mk' (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat))) = [] := by
      rw [hOf]
      unfold optSlotLeg
      have hF : ((Leg.read t (legPtrAt p i)).market == mk') = false :=
        beq_false_of_ne ((hMkT.trans hMk) ▸ hNe.symm)
      simp [hF]
    exact ⟨by rw [sideRaw_perm hP2', hOptT', List.nil_append, hO', sideRaw_perm hP1', hOptS', List.nil_append],
      by rw [sideRaw_perm hP2', hOptT', List.nil_append, hO', sideRaw_perm hP1', hOptS', List.nil_append],
      by unfold unrealLong
         rw [sideUnreal_perm hP2', hOptT', List.nil_append, hO', sideUnreal_perm hP1', hOptS', List.nil_append],
      by unfold unrealShort
         rw [sideUnreal_perm hP2', hOptT', List.nil_append, hO', sideUnreal_perm hP1', hOptS', List.nil_append]⟩
  · intro hWf j hj
    by_cases hji : j = i
    · subst j
      have w0 := hWf i hi
      refine ⟨hSideEq ▸ hTS.imp id Or.inl, ⟨fun hFl => ?_, fun hRz => ?_⟩, fun hA => ?_⟩
      · exfalso
        rw [hSideEq] at hFl
        rcases hTS with rfl | rfl
        all_goals exact (by decide : _ ≠ SIDE_FLAT) hFl
      · exfalso
        have h0 : (Leg.read t (legPtrAt p i)).rawBasis.toNat = 0 := by
          rw [hRz]
          rfl
        omega
      · rw [hMkT]
        exact w0.2.2 (hActT ▸ hA)
    · rw [hOth j hj hji]
      exact hWf j hj
#print axioms creditLegRaw_svmDelta
end Percolator.Verify.AbstractResolveDebtRawDeltaA
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtRawDeltaA."
