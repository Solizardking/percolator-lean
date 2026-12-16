import Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.AbstractOiLeRawBase
import LeanSVM.Verify.Hygiene
/-!
# Debt accounting of the Op 13 flatten / sync / free tail (Issues #158, #171)

Pure leg-list algebra over the keystone fact `clear_tail_exact` (typed effect of the tail, stepped
once in `AbstractExactCoreSpecClearDeadLegPost`): no kernel or field-write stepping here.
-/
namespace Percolator.Verify.AbstractResolveDebtClearTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractOiLeRawBase AbstractExactCoreSpecClearDeadLegPost Classical
open AbstractResolveDebtSettle (ResolvedOk)

/-- `sideRaw` and `MktDebtOk` preservation when clearing a single active settled leg. -/
theorem clear_tail_debt {world : TypedWorld} {db : AccountDb} {d m p i : Ptr} {mk : Pubkey}
    {ext : List Leg} {u : Nat} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (slot : UInt64) (room : StackRoom s 40)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (_hSide : (Leg.read s (legPtrAt p i)).side = SIDE_LONG ∨ (Leg.read s (legPtrAt p i)).side = SIDE_SHORT)
    (hSet : (Leg.read s (legPtrAt p i)).entryK.toNat =
      TypedChainComposition.kSideOf (Market.read s m) (Leg.read s (legPtrAt p i)).side)
    (hRawL : (Market.read s m).rawBasisLong.toNat +
      (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Leg.read s (legPtrAt p i)).rawBasis.toNat else 0) =
      sideRaw SIDE_LONG (svmPflLegs mk s p ++ ext))
    (hRawS : (Market.read s m).rawBasisShort.toNat +
      (if (Leg.read s (legPtrAt p i)).side = SIDE_SHORT then (Leg.read s (legPtrAt p i)).rawBasis.toNat else 0) =
      sideRaw SIDE_SHORT (svmPflLegs mk s p ++ ext))
    (hOi : OiLeRawMkt (Market.read s m))
    (hDebtPre : FrontedDebtInv (Market.read s m) (svmPflLegs mk s p ++ ext) u)
    (hPm : PotMutex (Market.read s m)) (hRes : ResolvedOk (Market.read s m))
    (hActOi : (Market.read s m).status = STATUS_ACTIVE → (Market.read s m).oiLong = (Market.read s m).oiShort)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t)
    (hWfPre : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, db.accts l.market = some m0 ∧ (IsMktAcct world.progId m0 ∨ IsRetiredAcct world.progId m0))) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, db.accts l.market = some m0 ∧ (IsMktAcct world.progId m0 ∨ IsRetiredAcct world.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  obtain ⟨newMm, newIm, mid, -, -, -, cM, hFree⟩ := clear_tail_exact pf hi slot room h
  obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := AbstractResolveDebtSlot.freeLegIfEmpty_debt pf hi hFree
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hOthM : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read mid (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cM
  have hPS := (svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi).append_right ext
  have hPM := (svmPflLegs_perm_split (mk := mk) (s := mid) (p := p) hi).append_right ext
  have hOptS : optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) = [Leg.read s (legPtrAt p i)] := by
    rw [hOf]
    simp [optSlotLeg, hAct, hMk]
  have hOptM : optSlotLeg mk (Leg.read mid (legPtrAt p (UInt64.ofNat i.toNat))) =
      [Leg.read mid (legPtrAt p i)] := by
    rw [hOf, cM.rl]
    simp [optSlotLeg, hAct, hMk]
  rw [hOptS, List.append_assoc] at hPS
  rw [hOptM, svmOtherLegs_eq hi hOthM, List.append_assoc] at hPM
  have hMktM : Market.read mid m = { Market.read s m with activeLegs := (Market.read s m).activeLegs - 1 } := cM.rm
  have hSideM : (Leg.read mid (legPtrAt p i)).side = SIDE_FLAT := by rw [cM.rl]
  have hRawM : (Leg.read mid (legPtrAt p i)).rawBasis = 0 := by rw [cM.rl]
  have hSubSide : ∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sideRaw sd (svmPflLegs mk mid p ++ ext) +
        (if (Leg.read s (legPtrAt p i)).side = sd then (Leg.read s (legPtrAt p i)).rawBasis.toNat else 0) =
      sideRaw sd (svmPflLegs mk s p ++ ext) := by
    intro sd hsd
    rw [sideRaw_perm hPM, sideRaw_perm hPS]
    simp only [List.singleton_append]
    rw [sideRaw_cons_zero sd _ _ (Or.inl hSideM) hsd]
    unfold sideRaw PureChainInvariants.sumBy
    simp only [List.filter_cons]
    by_cases hEq : (Leg.read s (legPtrAt p i)).side = sd
    · simp only [hEq, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hF : ((Leg.read s (legPtrAt p i)).side == sd) = false := beq_false_of_ne hEq
      simp [hEq, hF]
  have hRawLM : (Market.read mid m).rawBasisLong.toNat = sideRaw SIDE_LONG (svmPflLegs mk mid p ++ ext) := by
    have h1 := hSubSide SIDE_LONG (Or.inl rfl)
    rw [hMktM]
    dsimp only
    omega
  have hRawSM : (Market.read mid m).rawBasisShort.toNat = sideRaw SIDE_SHORT (svmPflLegs mk mid p ++ ext) := by
    have h1 := hSubSide SIDE_SHORT (Or.inr rfl)
    rw [hMktM]
    dsimp only
    omega
  have hDebtM : FrontedDebtInv (Market.read mid m) (svmPflLegs mk mid p ++ ext) u := by
    have hD0 := frontedDebtInv_iff.mp hDebtPre
    have hZ1 := legsSettled_unreal_zero (m := Market.read s m) (ls := [Leg.read s (legPtrAt p i)]) (by
      intro l hl
      cases List.mem_singleton.mp hl
      exact Or.inr (Or.inr hSet))
    have hZ2 := legsSettled_unreal_zero (m := Market.read mid m) (ls := [Leg.read mid (legPtrAt p i)]) (by
      intro l hl
      cases List.mem_singleton.mp hl
      exact Or.inl hSideM)
    rw [frontedDebtInv_iff]
    unfold debtPotential unrealLong unrealShort at hD0 ⊢
    rw [sideUnreal_perm hPS, sideUnreal_perm hPS] at hD0
    rw [sideUnreal_perm hPM, sideUnreal_perm hPM]
    simp only [sideUnreal_append] at hD0 ⊢
    have hU1L : sideUnreal SIDE_LONG (Market.read s m).kLong.toNat [Leg.read s (legPtrAt p i)] = 0 := hZ1.1
    have hU1S : sideUnreal SIDE_SHORT (Market.read s m).kShort.toNat [Leg.read s (legPtrAt p i)] = 0 := hZ1.2
    have hU2L : sideUnreal SIDE_LONG (Market.read mid m).kLong.toNat [Leg.read mid (legPtrAt p i)] = 0 := hZ2.1
    have hU2S : sideUnreal SIDE_SHORT (Market.read mid m).kShort.toNat [Leg.read mid (legPtrAt p i)] = 0 := hZ2.2
    rw [hU1L, hU1S] at hD0
    rw [hU2L, hU2S, hMktM]
    exact hD0
  have hOkM : MktDebtOk (Market.read mid m) (svmPflLegs mk mid p ++ ext) u := by
    refine ⟨hDebtM, ?_, ?_, ?_, ?_, ?_, hRawLM, hRawSM⟩
    all_goals rw [hMktM]
    · exact hPm
    · exact hRes
    · exact hActOi
    · exact hOi.1
    · exact hOi.2
  have hOkT : MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u := by
    rw [hMF]
    apply AbstractResolveDebtSlot.mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkM
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have e := (hSumsF mk (Market.read mid m)).1
      unfold sideRaw PureChainInvariants.sumBy at e
      rw [e]
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have e := (hSumsF mk (Market.read mid m)).2.1
      unfold sideRaw PureChainInvariants.sumBy at e
      rw [e]
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (· + _) (hSumsF mk (Market.read mid m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (· + _) (hSumsF mk (Market.read mid m)).2.2.2
  refine ⟨hOkT, ?_, ?_⟩
  · intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases hji : UInt64.ofNat j = i
    · rw [hji]
      rcases hLegF with hEq | ⟨hZ, _, _⟩
      · rw [hEq, cM.rl]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => Or.inl hMk⟩
      · rw [hZ]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun hact => absurd rfl hact⟩
    · rw [hOthF (UInt64.ofNat j) hJ8 hji, hOthM (UInt64.ofNat j) hJ8 hji]
      exact hWfPre j hj
  · intro mk' M' hNe
    have hSameMid : svmPflLegs mk' mid p = svmPflLegs mk' s p := by
      unfold svmPflLegs
      have hEqL : ∀ j ∈ List.range MAX_LEGS.toNat,
          ((Leg.read mid (legPtrAt p (UInt64.ofNat j))).active != 0 &&
            (Leg.read mid (legPtrAt p (UInt64.ofNat j))).market == mk') =
          ((Leg.read s (legPtrAt p (UInt64.ofNat j))).active != 0 &&
            (Leg.read s (legPtrAt p (UInt64.ofNat j))).market == mk') ∧
          ((Leg.read mid (legPtrAt p (UInt64.ofNat j))).active != 0 &&
            (Leg.read mid (legPtrAt p (UInt64.ofNat j))).market == mk' →
            Leg.read mid (legPtrAt p (UInt64.ofNat j)) = Leg.read s (legPtrAt p (UInt64.ofNat j))) := by
        intro j hj
        have hj8 : j < 8 := List.mem_range.mp hj
        by_cases hje : j = i.toNat
        · subst hje
          rw [hOf, cM.rl, hMk]
          have hF : (mk == mk') = false := beq_false_of_ne hNe.symm
          simp only [hF, Bool.and_false]
          exact ⟨trivial, fun h => absurd h (by decide)⟩
        · have hJ8 : (UInt64.ofNat j).toNat < 8 := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            exact hj8
          have hJNe : UInt64.ofNat j ≠ i := fun e => hje (by
            have hN := congrArg UInt64.toNat e
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
            exact hN)
          rw [hOthM (UInt64.ofNat j) hJ8 hJNe]
          exact ⟨rfl, fun _ => rfl⟩
      generalize List.range MAX_LEGS.toNat = js at hEqL ⊢
      induction js with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.filter_cons]
        have hJ := hEqL j List.mem_cons_self
        rw [hJ.1]
        split
        · rename_i hc
          rw [hJ.2 (by
            rw [← hJ.1] at hc
            exact hc), ih fun x hx => hEqL x (List.mem_cons_of_mem _ hx)]
        · exact ih fun x hx => hEqL x (List.mem_cons_of_mem _ hx)
    rw [← hSameMid]
    exact hSumsF mk' M'

end Percolator.Verify.AbstractResolveDebtClearTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtClearTail."
