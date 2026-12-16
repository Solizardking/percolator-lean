import Percolator.Verify.AbstractExactCoreSpecTradeModesInv
import Percolator.Verify.AbstractExactCoreSpecTradeOpenCore
import Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore

/-!
# Using the exact `Trade` specs: `tradeCore` invariant rules without symbolic execution

Each theorem here is derived from a `tradeCore_*_exact` refinement theorem and the pure mode algebra
alone: `OiLeRawMkt` after every `tradeCore` mode, and the Dex capital + rewards bucket conservation of a
hand-off. None of them unfolds `tradeCore`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeUse

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedOiLeRawBase Percolator.Verify.TypedOiLeRawTradeRules
open Percolator.Verify.AbstractExactCoreSpecTradeState Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra Percolator.Verify.AbstractExactCoreSpecTradeModesInv
open Percolator.Verify.AbstractExactCoreSpecTradeOpenCore Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
open Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore

variable {d m pL pS args : Ptr} {s s' : SvmState}

/-- After any successful open (mode 0), `oi ≤ rawBasis` holds on both sides. -/
theorem tradeCore_open_oiLeRaw (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore d m pL pS args s = .ok () s') :
    OiLeRawMkt (Market.read s' m) := by
  obtain ⟨s1, s2, s3, s4, s5, iL, iS, -, -, -, rd, -, -, ok, -⟩ := tradeCore_open_exact qf room hm h
  rw [rd.mkt]
  exact open_oiLeRaw _ _ _ _ ok.guards

/-- After any successful bilateral close (mode 1), `oi ≤ rawBasis` holds on both sides. -/
theorem tradeCore_close_oiLeRaw (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1) (h : tradeCore d m pL pS args s = .ok () s') :
    OiLeRawMkt (Market.read s' m) := by
  obtain ⟨s1, s4, s5, iL, iS, redL, redS, sa, sb, -, -, -, -, -, -, -, ok, rd, -⟩ :=
    tradeCore_close_exact qf room hm h
  rw [rd.mkt]
  exact close_oiLeRaw _ _ _ _ _ _ ok.bilat.guards

/-- A successful hand-off (modes 2 / 3) preserves `oi ≤ rawBasis` end to end. -/
theorem tradeCore_handoff_oiLeRaw (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') (pre : OiLeRawMkt (Market.read s m)) :
    OiLeRawMkt (Market.read s' m) := by
  obtain ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, x, sx, p, hiL, hiS, -, -, -, rd, -, -, -⟩ :=
    tradeCore_handoff_exact qf room hm h
  have o1 := oi_stack qf.pfL room.2 p.clock
  obtain ⟨-, -, -, -, -, mem, sp3, -⟩ := TypedTradeWire3.findOrAllocLegSlot_pres qf.pfS _ _ p.alloc
  have room1 : StackRoom s1 1016 := StackStep.room_after (need := 1016) room p.clockStack
  have e3 := (QOiRaw.of_disj_span qf.pfS.vm qf.pfS.mp (mem.to_memStackOr room1.2)).toEq qf.pfS.vm
  obtain ⟨x4, set1⟩ := p.settleL
  obtain ⟨x5, set2⟩ := p.settleS
  have room3 : StackRoom s3 1016 := StackRoom.of_sp_eq room1 sp3
  obtain ⟨st4, o4⟩ := settle_oi_rule qf.pfL hiL (Nat.le_trans (by decide) room3.1) room3.2 set1
  have room4 : StackRoom s4 960 := StackStep.room_after (need := 960) room3 st4
  obtain ⟨-, o5⟩ := settle_oi_rule qf.pfS hiS (Nat.le_trans (by decide) room4.1) room4.2 set2
  rw [rd.mkt]
  exact handoff_oiLeRaw _ _ _ _ _ _ _ (o5.1 (o4.1 (e3.toOiLeRaw (o1.1 pre))))

/-- A hand-off conserves `totalCapital + totalRewards` of the Dex since the settles (the buyer fee
    moves one for one), using only the exported `HandoffOk` guards. -/
theorem tradeCore_handoff_dex_buckets (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') :
    ∃ s1 s3 s4 s5 iL iS oiSide rMktSide, HandoffPrefix d m pL pS args s s1 s3 s4 s5 iL iS oiSide rMktSide ∧
      (Dex.read s' d).totalCapital.toNat + (Dex.read s' d).totalRewards.toNat =
        (Dex.read s5 d).totalCapital.toNat + (Dex.read s5 d).totalRewards.toNat := by
  obtain ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, x, sx, p, -, -, -, -, ok, rd, -, -, -⟩ :=
    tradeCore_handoff_exact qf room hm h
  refine ⟨s1, s3, s4, s5, iL, iS, oiSide, rMktSide, p, ?_⟩
  rw [rd.dex]
  exact handoff_dex_buckets _ ok

end Percolator.Verify.AbstractExactCoreSpecTradeUse

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeUse."
