import Percolator.Verify.AbstractCoreInsBufLink

/-!
Kernel stack rules shared by the exact `tradeCore` specs and the Core LiveOps discharge: the oracle freshness
peel and the stack-only frames of `postAdlRawAddU64`, `computeMarginReq` and `sideCapAndRedU64`. This leaf sits
below `AbstractExactCoreSpecTrade*`, which the discharge leaves derive from.
-/
namespace Percolator.Verify.AbstractCoreLiveRules

open LeanSVM LeanSVM.Verify AbstractCoreInsBufLink
  Percolator.Core.Kernels.Specs Percolator.Core.Kernels AbstractTradeWire3
variable {s s' : SvmState}

theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ MathSpecs.StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f
theorem oracle_rule {β : Type} {mk cur : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk cur : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_rule h | exact h
theorem postAdl_rule {a oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : postAdlRawAddU64 a oi raw s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  have room : MathSpecs.StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem marginReq_rule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : computeMarginReq eff mark bps s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem sideCap_rule {oi rM rL a r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL a s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

end Percolator.Verify.AbstractCoreLiveRules
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveRules."
