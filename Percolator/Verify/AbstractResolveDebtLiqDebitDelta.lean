import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtRawDeltaA
import Percolator.Verify.AbstractResolveDebtLiqLegRaw
import LeanSVM.Verify.Hygiene
/-!
# Leg-sum deltas of `debitLegRaw`, over the keystone kernel model (Issue #171)

`debitLegRaw_svmDelta` has the same statement and the same (step-free) sum algebra as the legacy
`AbstractResolveDebtRawDelta.debitLegRaw_svmDelta`. The only change: the kernel's field effects come
from `AbstractResolveDebtLiqLegRaw.debitLegRaw_debt`, which reads the exact model `debitQ`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqDebitDelta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractResolveDebtBase AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractKernelInvPfl AbstractResolveDebtRawDeltaA

/-- Exact `sideRaw` / unrealized-PnL deltas of `debitLegRaw` on the per-market leg lists. -/
theorem debitLegRaw_svmDelta {pid mk : Pubkey} {db : AccountDb} {d m p : Ptr}
    (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (rawSub curSlot : UInt64)
    {s t : SvmState} (room : StackRoom s 40)
    (hLe : rawSub.toNat ≤ (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (hSide : (Leg.read s (legPtrAt p i)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p i)).side = SIDE_SHORT)
    (hSettled : (Leg.read s (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) (Leg.read s (legPtrAt p i)).side)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    (∃ a, Market.read t m = { Market.read s m with activeLegs := a }) ∧
    sideRaw SIDE_LONG (svmPflLegs mk t p) +
      (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then rawSub.toNat else 0) =
      sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
    sideRaw SIDE_SHORT (svmPflLegs mk t p) +
      (if (Leg.read s (legPtrAt p i)).side = SIDE_SHORT then rawSub.toNat else 0) =
      sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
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
  obtain ⟨hM, hActT, hMkT, _, hEkT, hRawT, hSideT, hOth⟩ :=
    AbstractResolveDebtLiqLegRaw.debitLegRaw_debt pf hi rawSub curSlot room hLe h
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
      sideRaw sd (svmPflLegs mk t p) + (if (Leg.read s (legPtrAt p i)).side = sd then rawSub.toNat else 0) =
        sideRaw sd (svmPflLegs mk s p) := by
    rw [sideRaw_perm hP2, hOptT, hO, sideRaw_perm hP1, hOptS]
    simp only [List.singleton_append, sideRaw, PureChainInvariants.sumBy, List.filter_cons, hSideT]
    by_cases hZ : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0
    · have hNeF : (SIDE_FLAT == sd) = false := by
        rcases hsd with rfl | rfl
        all_goals decide
      have hRawEq : (Leg.read s (legPtrAt p i)).rawBasis.toNat = rawSub.toNat := by
        have hSub : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat = 0 := by
          rw [hZ]
          rfl
        rw [u64_sub_toNat hLe] at hSub
        omega
      rw [ite_eq_left hZ, hNeF]
      by_cases hEq : (Leg.read s (legPtrAt p i)).side = sd
      · rw [hEq]
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hRawEq]
        omega
      · have hB : ((Leg.read s (legPtrAt p i)).side == sd) = false := beq_false_of_ne hEq
        simp only [hB, hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rw [ite_eq_right hZ]
      by_cases hEq : (Leg.read s (legPtrAt p i)).side = sd
      · rw [hEq]
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hRawT]
        omega
      · have hB : ((Leg.read s (legPtrAt p i)).side == sd) = false := beq_false_of_ne hEq
        simp only [hB, hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hUnDelta (sd : UInt8) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
      sideUnreal sd (if sd = SIDE_LONG then (Market.read s m).kLong.toNat else (Market.read s m).kShort.toNat)
          (svmPflLegs mk t p) =
        sideUnreal sd (if sd = SIDE_LONG then (Market.read s m).kLong.toNat else (Market.read s m).kShort.toNat)
          (svmPflLegs mk s p) := by
    rw [sideUnreal_perm hP2, hOptT, hO, sideUnreal_perm hP1, hOptS]
    simp only [List.singleton_append, sideUnreal, List.filter_cons, hSideT]
    by_cases hZ : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0
    · have hNeF : (SIDE_FLAT == sd) = false := by
        rcases hsd with rfl | rfl
        all_goals decide
      rw [ite_eq_left hZ, hNeF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : (Leg.read s (legPtrAt p i)).side = sd
      · have hZ1 := legUnreal_eq_zero_of_settled hEq hsd (hEq ▸ hSettled)
        rw [hEq]
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hZ1, Int.zero_add]
      · have hB : ((Leg.read s (legPtrAt p i)).side == sd) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
    · rw [ite_eq_right hZ]
      by_cases hEq : (Leg.read s (legPtrAt p i)).side = sd
      · have hZ1 := legUnreal_eq_zero_of_settled hEq hsd (hEq ▸ hSettled)
        have hZ2 := legUnreal_eq_zero_of_settled (show (Leg.read t (legPtrAt p i)).side = sd by
          rw [hSideT, ite_eq_right hZ, hEq]) hsd (hEkT.trans (hEq ▸ hSettled))
        rw [hEq]
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hZ1, hZ2, Int.zero_add]
      · have hB : ((Leg.read s (legPtrAt p i)).side == sd) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hM, hSideDelta SIDE_LONG (Or.inl rfl), hSideDelta SIDE_SHORT (Or.inr rfl),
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
      refine ⟨?_, ⟨fun hFl => ?_, fun hRz => ?_⟩, fun hA => ?_⟩
      · rw [hSideT]
        split
        · exact Or.inr (Or.inr rfl)
        · exact hSide.imp id Or.inl
      · rw [hSideT] at hFl
        by_cases hZ : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0
        · apply UInt64.toNat_inj.mp
          rw [hRawT]
          have hSub : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat = 0 := by
            rw [hZ]
            rfl
          rw [u64_sub_toNat hLe] at hSub
          rw [UInt64.toNat_zero]
          omega
        · rw [ite_eq_right hZ] at hFl
          exfalso
          rcases hSide with hS | hS
          all_goals exact (by decide : _ ≠ SIDE_FLAT) (hS.symm.trans hFl)
      · rw [hSideT]
        have hZ : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 := by
          apply UInt64.toNat_inj.mp
          rw [u64_sub_toNat hLe, UInt64.toNat_zero]
          have h0 : (Leg.read t (legPtrAt p i)).rawBasis.toNat = 0 := by
            rw [hRz]
            rfl
          omega
        exact ite_eq_left hZ
      · rw [hMkT]
        exact w0.2.2 (hActT ▸ hA)
    · rw [hOth j hj hji]
      exact hWf j hj

end Percolator.Verify.AbstractResolveDebtLiqDebitDelta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqDebitDelta."
