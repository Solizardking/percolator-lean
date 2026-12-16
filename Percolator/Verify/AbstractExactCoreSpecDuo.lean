import Percolator.Verify.AbstractExactCoreSpecLegRaw
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.Hygiene
/-!
# Exact two-portfolio model of the bilateral reduction tail (Issue #171, keystone)

`Duo` bundles the six typed records a two-portfolio trade sub-kernel reads and writes (dex, market,
and one header plus one leg slot per portfolio). `bilatQ` is the exact post-state of the shared
bilateral reduction tail: six market position writes followed by `debitQ` on each side.
-/
namespace Percolator.Verify.AbstractExactCoreSpecDuo
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle
open Percolator.Verify.AbstractExactCoreSpecLegRaw Percolator.Verify.AbstractTradeWire3
open Percolator.Verify (AbstractKernelInvPfl.PflFoot)

/-- The six typed records a two-portfolio trade sub-kernel reads and writes. -/
structure Duo where
  dex : Dex
  mkt : Market
  hdrL : PortfolioHeader
  legL : Leg
  hdrS : PortfolioHeader
  legS : Leg

/-- The typed reads of state `s` at the two selected slots are exactly the records of `x`. -/
structure DuoAt (s : SvmState) (d m pL pS : Ptr) (iL iS : UInt64) (x : Duo) : Prop where
  rd : Dex.read s d = x.dex
  rm : Market.read s m = x.mkt
  rhL : PortfolioHeader.read s pL = x.hdrL
  rlL : Leg.read s (legPtrAt pL iL) = x.legL
  rhS : PortfolioHeader.read s pS = x.hdrS
  rlS : Leg.read s (legPtrAt pS iS) = x.legS

/-- Memory footprint of a two-portfolio sub-kernel: dex and market fields plus both portfolios. -/
def DuoFoot (d m pL pS : Ptr) (x : Ptr) : Prop :=
  AbstractKernelInvPfl.PflFoot d m pL x ∨ AbstractKernelInvPfl.PflFoot d m pS x

/-- Frame of a two-portfolio slot kernel: every non-selected slot keeps its typed read and memory
    only changes on the stack or inside the footprint. -/
structure DuoFrame (s t : SvmState) (d m pL pS : Ptr) (iL iS : UInt64) : Prop where
  othL : ∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)
  othS : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)
  mem : MemStackOr s t (DuoFoot d m pL pS)

/-- A kernel stepping the `pL` context leaves every typed read of the disjoint portfolio `pS`. -/
theorem other_pfl_frame {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m pL (legPtrAt pL i) D M H L) :
    PortfolioHeader.read t pS = PortfolioHeader.read s pS ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
  AbstractKernelInvPfl.portfolioReads qf.pfS.vp (c.w.accMemUnchanged qf.pfS.vp (fun x hx hW =>
    AbstractKernelInvPfl.pflFoot_disj qf.pfS (spansDisjoint_symm qf.disjLS) x hx
      (AbstractKernelInvPfl.wall_pflFoot qf.pfL hi hW)))

/-- A context on the `pL` slot only writes inside the two-portfolio footprint. -/
theorem ctx_foot {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m pL (legPtrAt pL i) D M H L) : MemStackOr s t (DuoFoot d m pL pS) :=
  c.w.weaken fun _ hW => Or.inl (AbstractKernelInvPfl.wall_pflFoot qf.pfL hi hW)

/-- Market after the six position writes of the bilateral reduction. -/
def bilatMkt (M : Market) (oiL oiS rL rS adlL adlS : UInt64) : Market :=
  { M with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS,
           adlLong := adlL, adlShort := adlS }

/-- Long-side records after the market writes and the long debit. -/
def bilatL (x : Duo) (oiL oiS rL rS adlL adlS redL cs : UInt64) : Quad :=
  debitQ ⟨x.dex, bilatMkt x.mkt oiL oiS rL rS adlL adlS, x.hdrL, x.legL⟩ redL cs

/-- Short-side records after the short debit, starting from the dex and market the long debit left. -/
def bilatS (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) : Quad :=
  debitQ ⟨(bilatL x oiL oiS rL rS adlL adlS redL cs).dex, (bilatL x oiL oiS rL rS adlL adlS redL cs).mkt,
    x.hdrS, x.legS⟩ redS cs

/-- Exact post-state of the bilateral reduction tail. -/
def bilatQ (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) : Duo :=
  { dex := (bilatS x oiL oiS rL rS adlL adlS redL redS cs).dex,
    mkt := (bilatS x oiL oiS rL rS adlL adlS redL redS cs).mkt,
    hdrL := (bilatL x oiL oiS rL rS adlL adlS redL cs).hdr,
    legL := (bilatL x oiL oiS rL rS adlL adlS redL cs).leg,
    hdrS := (bilatS x oiL oiS rL rS adlL adlS redL redS cs).hdr,
    legS := (bilatS x oiL oiS rL rS adlL adlS redL redS cs).leg }

/-- The compiled reduction tail refines `bilatQ` exactly and frames every other slot. -/
theorem reductionTail_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (redL redS cs oiL oiS rL rS adlL adlS : UInt64)
    {s t : SvmState} {x : Duo} (hx : DuoAt s d m pL pS iL iS x) (room : StackRoom s 80)
    (h : AbstractKernelInvPfl.reductionTail m pL pS iL iS redL redS cs oiL oiS rL rS adlL adlS s = .ok () t) :
    DuoAt t d m pL pS iL iS (bilatQ x oiL oiS rL rS adlL adlS redL redS cs) ∧
    DuoFrame s t d m pL pS iL iS := by
  have f := qf.pfL.leg hiL
  have c : Ctx s s d m pL (legPtrAt pL iL) x.dex x.mkt x.hdrL x.legL :=
    ⟨hx.rd, hx.rm, hx.rhL, hx.rlL, MemStackOr.refl _ _⟩
  unfold AbstractKernelInvPfl.reductionTail at h
  ctx_peel h
  rename_i s6
  bdn _ s7 hk7
  have room6 : StackRoom s6 80 := StackRoom.of_sp_eq room (by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong, Market.set_rawBasisShort,
      Market.set_adlLong, Market.set_adlShort] at *
    grind only [→ storeU64_sp])
  obtain ⟨cL, othL⟩ := debitLegRaw_exact qf.pfL hiL redL cs c.rd c.rm c.rh c.rl (room6.mono (by omega)) hk7
  have room7 := MathSpecs.StackStep.room_after (need := 40) (k := 40) room6
    (AbstractKernelInvPfl.debitLegRaw_stack qf.pfL hiL _ s7 (room6.mono (by omega)) hk7)
  have c7 := c.trans cL
  obtain ⟨hS7, lS7⟩ := other_pfl_frame qf hiL c7
  obtain ⟨cS, othS⟩ := debitLegRaw_exact qf.pfS hiS redS cs c7.rd c7.rm (hS7.trans hx.rhS)
    ((lS7 iS hiS).trans hx.rlS) room7 h
  obtain ⟨hLt, lLt⟩ := other_pfl_frame qf.swap hiS cS
  refine ⟨⟨cS.rd, cS.rm, hLt.trans c7.rh, (lLt iL hiL).trans c7.rl, cS.rh, cS.rl⟩,
    fun j hj hne => (lLt j hj).trans (Ctx.other_leg qf.pfL hiL hj hne.symm c7),
    fun j hj hne => (othS j hj hne).trans (lS7 j hj), ?_⟩
  exact (ctx_foot qf hiL c7).trans_same ((ctx_foot qf.swap hiS cS).weaken fun _ => Or.symm)

end Percolator.Verify.AbstractExactCoreSpecDuo

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecDuo."
