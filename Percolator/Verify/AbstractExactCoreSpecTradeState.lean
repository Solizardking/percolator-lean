import Percolator.Verify.AbstractExactCoreSpecTradeLeg

/-!
# Two-portfolio record view (`TradeState`) for the exact `Trade` kernel specs

`TradeState` bundles the six records a bilateral `Trade` kernel can mutate (`Dex`, `Market`, and the
header plus the traded leg of each portfolio). `Reads s .. T` states that SVM state `s` reads as `T`,
and the `step*` lemmas lift single-portfolio `Ctx` results to the two-portfolio view.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeState

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractWindDownAndLiveness (op17_wall_of_ctx)

/-- The six records a bilateral `Trade` kernel reads and writes. -/
structure TradeState where
  dex : Dex
  mkt : Market
  hdrL : PortfolioHeader
  legL : Leg
  hdrS : PortfolioHeader
  legS : Leg

/-- Exchange the roles of the two portfolios. -/
def TradeState.swap (T : TradeState) : TradeState := ⟨T.dex, T.mkt, T.hdrS, T.legS, T.hdrL, T.legL⟩

/-- SVM state `s` reads as the record tuple `T` at `(d, m, pL[iL], pS[iS])`. -/
structure Reads (s : SvmState) (d m pL pS : Ptr) (iL iS : UInt64) (T : TradeState) : Prop where
  dex : Dex.read s d = T.dex
  mkt : Market.read s m = T.mkt
  hdrL : PortfolioHeader.read s pL = T.hdrL
  legL : Leg.read s (legPtrAt pL iL) = T.legL
  hdrS : PortfolioHeader.read s pS = T.hdrS
  legS : Leg.read s (legPtrAt pS iS) = T.legS

/-- Every leg slot of `p` other than `i` reads the same in `t` as in `s`. -/
def OtherLegs (s t : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)

variable {d m pL pS : Ptr} {iL iS : UInt64} {s t u : SvmState} {T : TradeState}

/-- The record tuple SVM state `s` reads at `(d, m, pL[iL], pS[iS])`. -/
def TradeState.ofState (s : SvmState) (d m pL pS : Ptr) (iL iS : UInt64) : TradeState :=
  ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s pL, Leg.read s (legPtrAt pL iL),
    PortfolioHeader.read s pS, Leg.read s (legPtrAt pS iS)⟩

theorem Reads.init (s : SvmState) (d m pL pS : Ptr) (iL iS : UInt64) :
    Reads s d m pL pS iL iS (TradeState.ofState s d m pL pS iL iS) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Reads.swap (r : Reads s d m pL pS iL iS T) : Reads s d m pS pL iS iL T.swap :=
  ⟨r.dex, r.mkt, r.hdrS, r.legS, r.hdrL, r.legL⟩

theorem OtherLegs.refl (s : SvmState) (p : Ptr) (i : UInt64) : OtherLegs s s p i := fun _ _ _ => rfl

theorem OtherLegs.trans {p : Ptr} {i : UInt64} (a : OtherLegs s u p i) (b : OtherLegs u t p i) :
    OtherLegs s t p i := fun j hj ne => (b j hj ne).trans (a j hj ne)

theorem OtherLegs.of_stack {p : Ptr} (pf : PFrame d m p) (i : UInt64)
    (hs : MemStackOr s t (fun _ => False)) : OtherLegs s t p i :=
  fun _ hj _ => Leg.read_eq_of_memStackOr (pf.leg hj).vl hs (fun _ _ h => h)

theorem Reads.ctxL (r : Reads s d m pL pS iL iS T) :
    Ctx s s d m pL (legPtrAt pL iL) T.dex T.mkt T.hdrL T.legL :=
  ⟨r.dex, r.mkt, r.hdrL, r.legL, MemStackOr.refl _ _⟩

theorem Reads.ctxS (r : Reads s d m pL pS iL iS T) :
    Ctx s s d m pS (legPtrAt pS iS) T.dex T.mkt T.hdrS T.legS :=
  ⟨r.dex, r.mkt, r.hdrS, r.legS, MemStackOr.refl _ _⟩

/-- Stack room at the current state of a `Ctx` whose writes kept the stack pointer. -/
theorem roomAt {p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {n : Nat}
    (_c : Ctx s t d m p lp D M H L) (room : StackRoom s n) (e : t.stackSp = s.stackSp) : StackRoom t n :=
  StackRoom.of_sp_eq room e

/-- Rebase a stack step to the start of a `Ctx` whose writes kept the stack pointer. -/
theorem stepFrom {p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {k : Nat}
    (_c : Ctx s t d m p lp D M H L) (e : t.stackSp = s.stackSp) (st : StackStep t u k) :
    StackStep s u k :=
  Percolator.Verify.AbstractKernelInvPfl.StackStep.of_eq e st

/-- Stack-only steps keep the whole record view. -/
theorem Reads.stackOnly (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (r : Reads s d m pL pS iL iS T) (hs : MemStackOr s t (fun _ => False)) :
    Reads t d m pL pS iL iS T :=
  have cL := r.ctxL.stackOnly (qf.pfL.leg hiL) hs
  have cS := r.ctxS.stackOnly (qf.pfS.leg hiS) hs
  ⟨cL.rd, cL.rm, cL.rh, cL.rl, cS.rh, cS.rl⟩

/-- Lift a long-portfolio `Ctx` step: the short header and all short legs are untouched. -/
theorem Reads.stepL (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (r : Reads s d m pL pS iL iS T) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m pL (legPtrAt pL iL) D M H L) :
    Reads t d m pL pS iL iS { T with dex := D, mkt := M, hdrL := H, legL := L } ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS := by
  have cS := AbstractLiqMode1ExistsA.Ctx.foreign qf hiL hiS c r.ctxS
  exact ⟨⟨c.rd, c.rm, c.rh, c.rl, cS.rh, cS.rl⟩,
    fun j hj ne => Ctx.other_leg qf.pfL hiL hj ne.symm c,
    fun j hj _ => AbstractLiqMode1ExistsA.foreign_leg qf hiL hj (op17_wall_of_ctx (qf.pfL.leg hiL) c)⟩

/-- Lift a short-portfolio `Ctx` step: the long header and all long legs are untouched. -/
theorem Reads.stepS (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (r : Reads s d m pL pS iL iS T) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m pS (legPtrAt pS iS) D M H L) :
    Reads t d m pL pS iL iS { T with dex := D, mkt := M, hdrS := H, legS := L } ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS := by
  have cL := AbstractLiqMode1ExistsA.Ctx.foreign qf.swap hiS hiL c r.ctxL
  exact ⟨⟨c.rd, c.rm, cL.rh, cL.rl, c.rh, c.rl⟩,
    fun j hj _ => AbstractLiqMode1ExistsA.foreign_leg qf.swap hiS hj (op17_wall_of_ctx (qf.pfS.leg hiS) c),
    fun j hj ne => Ctx.other_leg qf.pfS hiS hj ne.symm c⟩

end Percolator.Verify.AbstractExactCoreSpecTradeState

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeState."
