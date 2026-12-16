import Percolator.Verify.AbstractOp23SettledSpMeta2

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for `Core.Kernels.tradeCore` on the
reducing-close (`mode = 1`) branch.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledCoreSpMeta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep Percolator Percolator.Core.Kernels
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23SettledSpMeta2

/-- Unconditional `SpMeta` for `tradeCore` on the `mode = 1` branch. -/
theorem tradeCore_mode1_spMeta {d m pL pS args : Ptr} {s t : SvmState}
    (hMd : s.readU8 (args + TradeArgs.modeOff) = 1)
    (hRun : tradeCore d m pL pS args s = .ok () t) : SpMeta s t := by
  unfold tradeCore at hRun
  obtain ⟨_, s1, h1, r1⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨md, s2, h2, r2⟩ := (bind_ok_iff ..).mp r1
  have hmd : md = 1 ∧ s2 = s := by
    unfold TradeArgs.get_mode loadU8 rawLoadU8 at h2
    cases h2
    exact ⟨hMd, rfl⟩
  rcases hmd with ⟨rfl, rfl⟩
  simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((1 : UInt8) == 1) = true from rfl] at r2
  exact PresSpMeta.ok (by psm_auto) _ _ _ r2

end Percolator.Verify.AbstractOp23SettledCoreSpMeta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledCoreSpMeta."
