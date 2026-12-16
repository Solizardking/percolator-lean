import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtLegRaw
import Percolator.Verify.AbstractResolveDebtSimpleA
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene
/-! Split helper for `AbstractResolveDebtDmp` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtDmp0
export Percolator.Verify.AbstractResolveDebtSlot (settle_svmPflLegs_step)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtSimpleA AbstractTradeWire1 AbstractMarketSumsT1
open AbstractOiLeRawBase AbstractOiLeRawKernels AgaveAuto TxCommitFrame Classical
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
  have hFr := AbstractTradeWire1.closeSingleLegSide_frame pf long raw wd room h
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

#print axioms closeSingleLegSide_debt
end Percolator.Verify.AbstractResolveDebtDmp0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtDmp0."
