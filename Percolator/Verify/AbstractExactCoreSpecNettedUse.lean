import Percolator.Verify.AbstractExactCoreSpecNetted
import Percolator.Verify.AbstractExactCoreSpecTradeUse
import LeanSVM.Verify.Hygiene

/-!
# Using the exact `tradeNettedCore` spec: an invariant rule without symbolic execution

`tradeNettedCore_oiLeRaw` derives `oi ≤ rawBasis` after the compiled netting kernel from
`tradeNettedCore_exact` alone: it walks the `Netted` chain stage by stage, using the per-mode models for
the open and close calls and the exposed `tradeCore` run for the hand-off. It never unfolds the kernel.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecNettedUse

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractCoreSpecDefs Percolator.Verify.AbstractCoreSpecIdK
open Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra Percolator.Verify.AbstractExactCoreSpecTradeUse
open Percolator.Verify.AbstractExactCoreSpecNettedCall Percolator.Verify.AbstractExactCoreSpecNettedSplit
open Percolator.Verify.AbstractExactCoreSpecNetted

variable {d m pL pS pB sub key args : Ptr} {px fc cur q : UInt64} {md : UInt8} {s t s' : SvmState}

/-- A stack-only step keeps `oi ≤ rawBasis`. -/
theorem stk_oiLeRaw (qf : QuadFrame d m pL pS) (k : MemStackOr s t (fun _ => False))
    (pre : OiLeRawMkt (Market.read s m)) : OiLeRawMkt (Market.read t m) :=
  ((QOiRaw.of_stackOnly qf.pfL.vm k).toEq qf.pfL.vm).toOiLeRaw pre

/-- One exact call of the netting keeps `oi ≤ rawBasis`. -/
theorem exactC_oiLeRaw (qf : QuadFrame d m pL pS) (hmd : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3)
    (x : ExactC d m key px fc cur sub pL pS md q s t) (pre : OiLeRawMkt (Market.read s m)) :
    OiLeRawMkt (Market.read t m) := by
  obtain ⟨u, c, st⟩ := x
  rcases hmd with rfl | rfl | rfl | rfl
  · obtain ⟨s1, s2, s3, s4, s5, iL, iS, -, -, -, rd, -, -, ok, -⟩ := st.open
    rw [rd.mkt]
    exact open_oiLeRaw _ _ _ _ ok.guards
  · obtain ⟨s1, s4, s5, iL, iS, redL, redS, sa, sb, -, -, -, -, -, -, -, ok, rd, -⟩ := st.close
    rw [rd.mkt]
    exact close_oiLeRaw _ _ _ _ _ _ ok.bilat.guards
  · exact tradeCore_handoff_oiLeRaw qf c.room (Or.inl c.mode) c.run (stk_oiLeRaw qf c.mem pre)
  · exact tradeCore_handoff_oiLeRaw qf c.room (Or.inr c.mode) c.run (stk_oiLeRaw qf c.mem pre)

/-- After any successful `tradeNettedCore`, `oi ≤ rawBasis` still holds on both sides. -/
theorem tradeNettedCore_oiLeRaw (qf : QuadFrame d m pB pS) (room : StackRoom s 3368)
    (h : tradeNettedCore d m pB pS args s = .ok () s') (pre : OiLeRawMkt (Market.read s m)) :
    OiLeRawMkt (Market.read s' m) := by
  obtain ⟨-, ⟨closeB, closeS, sa, sb, sub, s0, s1, s2, cHo, -, -, k0, -, cl, ho, op, -⟩, -⟩ :=
    tradeNettedCore_exact qf room h
  have p0 := stk_oiLeRaw qf k0.1 pre
  have p1 : OiLeRawMkt (Market.read s1 m) := by
    rcases cl with ⟨-, x⟩ | ⟨-, rfl⟩
    · exact exactC_oiLeRaw qf.swap (Or.inr (Or.inl rfl)) x p0
    · exact p0
  have p2 : OiLeRawMkt (Market.read s2 m) := by
    rcases ho with ⟨-, -, rfl⟩ | ⟨-, remS, remB, sc, sd, -, -, k, x⟩
    · exact p1
    · have pd := stk_oiLeRaw qf k.1 p1
      rcases x with ⟨-, -, x⟩ | ⟨-, -, -, x⟩ | ⟨-, -, -, rfl⟩
      · exact exactC_oiLeRaw qf.swap (Or.inr (Or.inr (Or.inl rfl))) x pd
      · exact exactC_oiLeRaw qf (Or.inr (Or.inr (Or.inr rfl))) x pd
      · exact pd
  rcases op with ⟨-, x⟩ | ⟨-, rfl⟩
  · exact exactC_oiLeRaw qf (Or.inl rfl) x p2
  · exact p2

end Percolator.Verify.AbstractExactCoreSpecNettedUse

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecNettedUse."
