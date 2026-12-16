import Percolator.Verify.AbstractExactCoreSpecTradeModel

/-!
# Exact record-level spec for `freeLegIfEmpty` on a `TradeState`

`freeL_exact` / `freeS_exact`: the freed slot reads as `freedLeg` (pinning `leg.active` and every other
leg field), and the other five records and all other leg slots are untouched.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeFree

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire3 (QuadFrame legPtrAt_inSpan_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsA (hdr_pfl)
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel

variable {d m pL pS : Ptr} {iL iS : UInt64} {s t : SvmState} {T : TradeState}

/-- Exact refinement of `freeLegIfEmpty` on the long portfolio's traded slot. -/
theorem freeL_exact (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (r : Reads s d m pL pS iL iS T) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : freeLegIfEmpty pL iL s = .ok () t) :
    Reads t d m pL pS iL iS (freeL T) ∧ t.stackSp = s.stackSp ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS := by
  obtain ⟨-, clear, keep, others, hdr, dex, mkt⟩ := freeLegIfEmpty_spec qf.pfL iL hiL s t h
  obtain ⟨-, -, -, -, -, mem, hsp, -⟩ := AbstractTradeWire3.freeLegIfEmpty_pres qf.pfL hiL h
  have w := mem.to_memStackOr hHi
  have hS : PortfolioHeader.read t pS = PortfolioHeader.read s pS :=
    PortfolioHeader.read_eq_of_memStackOr (qf.pfS.leg hiS).vp w fun _ hx hW =>
      not_inSpan_of_spansDisjoint qf.disjLS (hdr_pfl hx) hW
  have lS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl w fun _ hx hW =>
      not_inSpan_of_spansDisjoint qf.disjLS (legPtrAt_inSpan_pfl qf.pfS hj hx) hW
  have eL : Leg.read t (legPtrAt pL iL) = freedLeg T.legL := by
    unfold freedLeg
    rw [← r.legL]
    split
    next c => exact clear c
    next c => rw [keep c]
  exact ⟨⟨dex.trans r.dex, mkt.trans r.mkt, hdr.trans r.hdrL, eL, hS.trans r.hdrS, (lS iS hiS).trans r.legS⟩,
    hsp, others, fun j hj _ => lS j hj⟩

/-- Exact refinement of `freeLegIfEmpty` on the short portfolio's traded slot. -/
theorem freeS_exact (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (r : Reads s d m pL pS iL iS T) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : freeLegIfEmpty pS iS s = .ok () t) :
    Reads t d m pL pS iL iS (freeS T) ∧ t.stackSp = s.stackSp ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS := by
  obtain ⟨rd, hsp, oS, oL⟩ := freeL_exact qf.swap hiS hiL r.swap hHi h
  exact ⟨rd.swap, hsp, oL, oS⟩

end Percolator.Verify.AbstractExactCoreSpecTradeFree

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeFree."
