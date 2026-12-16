import Percolator.Verify.TypedResolveDebtLegKernels
import Percolator.Verify.TypedResolveDebtSimpleA
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtDmp` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtDmp0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtSimpleA TypedTradeWire1 AbstractMarketSumsT1
open AbstractOiLeRawBase AbstractOiLeRawKernels AgaveAuto TxCommitFrame Classical
/-- Lift `settleAndRefreshLeg_debt_step` onto `svmPflLegs mk s p ++ ext`. -/
theorem settle_svmPflLegs_step {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool}
    {s t : SvmState} {mk : Pubkey} {ext : List Leg} {U : Nat}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p idx)).market = mk)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (ok : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) U) :
    let M := Market.read s m
    let H := PortfolioHeader.read s p
    let L := Leg.read s (legPtrAt p idx)
    let uDelta := if ab then legUncoveredDebt M H L else 0
    uncovered ret.toNat M.buffer.toNat = uDelta ∧
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) (U + uDelta + refreshSatExcess M L) ∧
    MktPosFieldsEq M (Market.read t m) ∧
    ((Market.read t m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE) ∧
    LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) ∧
    ((Leg.read t (legPtrAt p idx)).side ≠ SIDE_FLAT → 0 < (Leg.read t (legPtrAt p idx)).rawBasis.toNat →
      (Leg.read t (legPtrAt p idx)).entryK.toNat =
        TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (∀ mk', mk' ≠ mk → svmPflLegs mk' t p = svmPflLegs mk' s p) := by
  have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
  have hOptS : optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat idx.toNat))) =
      [Leg.read s (legPtrAt p idx)] := by
    rw [hOf]
    unfold optSlotLeg
    simp [hAct, hMk]
  have hPS := (svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi).append_right ext
  rw [hOptS, List.append_assoc] at hPS
  have okSplit : MktDebtOk (Market.read s m)
      ([] ++ [Leg.read s (legPtrAt p idx)] ++ (svmOtherLegs mk s p idx.toNat ++ ext)) U := by
    simpa only [List.nil_append, List.singleton_append] using mktDebtOk_perm hPS ok
  obtain ⟨hCov, hOkT, hMktPos, hStEq, hLegPos, hSettled, hOth⟩ :=
    settleAndRefreshLeg_debt_step pf hi room validSide h okSplit
  have hOptT : optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat idx.toNat))) =
      [Leg.read t (legPtrAt p idx)] := by
    rw [hOf]
    unfold optSlotLeg
    rw [hLegPos.1, hLegPos.2.1]
    simp [hAct, hMk]
  have hPT := (svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi).append_right ext
  rw [hOptT, svmOtherLegs_eq hi hOth, List.append_assoc] at hPT
  have hOkPost : MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext)
      (U + (if ab then legUncoveredDebt (Market.read s m) (PortfolioHeader.read s p)
        (Leg.read s (legPtrAt p idx)) else 0) +
        refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt p idx))) :=
    mktDebtOk_perm hPT.symm (by simpa only [List.nil_append, List.singleton_append] using hOkT)
  have hOtherMkt : ∀ mk', mk' ≠ mk → svmPflLegs mk' t p = svmPflLegs mk' s p := by
    intro mk' hNe
    unfold svmPflLegs
    have hMap : ∀ j ∈ List.range MAX_LEGS.toNat,
        ((Leg.read t (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read t (legPtrAt p (UInt64.ofNat j))).market == mk') =
        ((Leg.read s (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read s (legPtrAt p (UInt64.ofNat j))).market == mk') ∧
        ((Leg.read t (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read t (legPtrAt p (UInt64.ofNat j))).market == mk' →
          Leg.read t (legPtrAt p (UInt64.ofNat j)) = Leg.read s (legPtrAt p (UInt64.ofNat j))) := by
      intro j hj
      have hj8 : j < 8 := List.mem_range.mp hj
      by_cases hji : j = idx.toNat
      · subst hji
        rw [hOf, hLegPos.1, hLegPos.2.1, hMk]
        have hF : (mk == mk') = false := beq_false_of_ne hNe.symm
        simp only [hF, Bool.and_false]
        exact ⟨trivial, fun h => absurd h (by decide)⟩
      · have hJNe : UInt64.ofNat j ≠ idx := by
          intro hEq
          have hN : (UInt64.ofNat j).toNat = idx.toNat := congrArg UInt64.toNat hEq
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
          exact hji hN
        have hJ8 : (UInt64.ofNat j).toNat < 8 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hj8
        have hEq := hOth (UInt64.ofNat j) hJ8 hJNe
        rw [hEq]
        exact ⟨rfl, fun _ => rfl⟩
    generalize List.range MAX_LEGS.toNat = js at hMap ⊢
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, List.filter_cons]
      have hJ := hMap j List.mem_cons_self
      rw [hJ.1]
      split
      · rename_i hCond
        rw [hJ.2 (by
          rw [← hJ.1] at hCond
          exact hCond), ih fun x hx => hMap x (List.mem_cons_of_mem _ hx)]
      · exact ih fun x hx => hMap x (List.mem_cons_of_mem _ hx)
  exact ⟨hCov, hOkPost, hMktPos, hStEq, hLegPos, hSettled, hOth, hOtherMkt⟩

theorem same_mkt_dmp {m : Ptr} (vm : SpanValid m Market.size) {u v : SvmState}
    (fr : SymExec.SymFrame (fun _ => False) u v) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    Market.read v m = Market.read u m :=
  Market.read_eq_of_memStackOr vm (fr.to_memStackOr hi) fun _ _ => id

private theorem capR_spec {rawB oi raw a : UInt64} {u v : SvmState}
    (hLo : 8 ≤ u.stackSp.toNat) (hHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hC : legCloseCap rawB oi raw u = .ok a v) :
    SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 ∧
      ∀ m', SpanValid m' Market.size → Market.read v m' = Market.read u m' := by
  have room : StackRoom u 8 := ⟨hLo, hHi⟩
  have hFr : SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 := by
    svm_symexec +split hC using [legCloseCap]
    all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
  exact ⟨hFr.1, hFr.2, fun m' vm' => Market.read_eq_of_memStackOr vm' (hFr.1.to_memStackOr hHi) fun _ _ => id⟩

theorem adlR_spec {oi r a : UInt64} {u v : SvmState} (hLo : 8 ≤ u.stackSp.toNat)
    (hHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hD : deriveAdlU64 oi r u = .ok a v) :
    SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 ∧ a ≤ ADL_ONE ∧
      ∀ m', SpanValid m' Market.size → Market.read v m' = Market.read u m' := by
  obtain ⟨f, st, bnd⟩ := deriveAdl_frame hLo hHi hD
  exact ⟨f, st, bnd, fun m' vm' => Market.read_eq_of_memStackOr vm' (f.to_memStackOr hHi) fun _ _ => id⟩

/-- Exact field-level behavior of `closeSingleLegSide` for debt accounting. -/
theorem closeSingleLegSide_debt {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t)
    (preOi : OiLeRawMkt (Market.read s m)) :
    OiLeRawMkt (Market.read t m) ∧
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).insFronted = (Market.read s m).insFronted ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s m).resolvedDen ∧
    (Market.read t m).rawBasisLong.toNat =
      (if long then (Market.read s m).rawBasisLong.toNat - raw.toNat else (Market.read s m).rawBasisLong.toNat) ∧
    (Market.read t m).rawBasisShort.toNat =
      (if long then (Market.read s m).rawBasisShort.toNat else (Market.read s m).rawBasisShort.toNat - raw.toNat) ∧
    (wd = false → (Market.read t m).oiLong = (Market.read s m).oiLong ∧
      (Market.read t m).oiShort = (Market.read s m).oiShort) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have hOi := closeSingleLegSide_preserves_oiLeRaw pf long raw wd room h preOi
  have hFr := TypedTradeWire1.closeSingleLegSide_frame pf long raw wd room h
  have hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj => Leg.read_eq_of_structMemWrites (pf.leg hj).vl pf.vm Market.fieldSpans_fit
      (spansDisjoint_symm (pf.leg hj).ml) hFr.1
  have lo := room.1
  have hi := room.2
  have vm := pf.vm
  refine ⟨hOi, ?_⟩
  cases long
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    svm_symexec +split h using [closeSingleLegSide, capR_spec, adlR_spec]
    all_goals
      try have mulRead := same_mkt_dmp vm (SymExec.SymFrame.of_mulDiv64 (by omega) hmulDiv) hi
      try have adlRead := hderiveAdlU64_2 m vm
      try have capRead := hlegCloseCap_2 m vm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLegs⟩
      all_goals
        simp only [*, Market.set_adlShort_read m _ vm rfl, Market.set_rawBasisShort_read m _ vm rfl,
          Market.set_oiShort_read m _ vm rfl, Market.set_adlLong_read m _ vm rfl,
          Market.set_rawBasisLong_read m _ vm rfl, Market.set_oiLong_read m _ vm rfl]
      all_goals
        try dsimp only [Market.read]
        first
          | rfl
          | exact u64_sub_toNat (by omega)
          | (intro hW
             first | exact ⟨rfl, rfl⟩ | exact ⟨by simp only [*], by simp only [*]⟩ | exact absurd hW (by decide))

#print axioms settle_svmPflLegs_step
#print axioms closeSingleLegSide_debt
end Percolator.Verify.TypedResolveDebtDmp0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtDmp0."
