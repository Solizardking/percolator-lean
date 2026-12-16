import Percolator.Verify.AbstractPoolBucketLaw
import LeanSVM.Verify.Hygiene

/-!
# `DualBucketDelta` step rules for the trade kernels (Issues #136, #171)

`Bd` pairs the insurance and buffer `BucketDelta` of one kernel step with the monotone stack
pointer. Every rule is the matching `AbstractCoreRelWireRules` rule read at the two lawful
per-bucket measures `pb 0` and `pb 1` (`Bd.of_law`).
-/

namespace Percolator.Verify.AbstractPoolBucketTradeRules

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto AbstractTradeWire3
open TxCommitFrame Classical
open AbstractMarketSumsTransport AbstractMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedGenesisNonFlatBacking AbstractPoolBucketBase
open AbstractCoreRelWireRules (Quad LawMd)

variable {d m p q : Ptr} {s s' t : SvmState}

/-- Simultaneous `BucketDelta` for both insurance (`kind = 0`) and buffer (`kind = 1`). -/
def DualBucketDelta (s t : SvmState) (d m : Ptr) : Prop :=
  BucketDelta 0 s t d m ∧ BucketDelta 1 s t d m

/-- `DualBucketDelta` together with the monotone stack pointer. -/
def Bd (s s' : SvmState) (d m : Ptr) : Prop := DualBucketDelta s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

/-- A step that keeps the delta of every lawful measure keeps both bucket deltas. -/
theorem Bd.of_law (h : LawMd s s' d m) : Bd s s' d m :=
  ⟨⟨(h _ (pbLaw 0)).1, (h _ (pbLaw 1)).1⟩, (h _ (pbLaw 0)).2⟩

structure PBQuad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr

abbrev PBQuad.QF (Q : PBQuad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)

theorem _root_.Percolator.Verify.AbstractTradeWire3.QuadFrame.pfb' {Q : PBQuad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS

/-- The keystone quad of a per-bucket quad. -/
abbrev PBQuad.quad (Q : PBQuad) : Quad := ⟨Q.d, Q.m, Q.p⟩

variable {Q : PBQuad} {b : Bool}
export AbstractMarketSumsT3Rules (rule_of step_clock pfl_wall findLeg_rule)
export AbstractCoreLiveRules (oracle_rule oracle_ite postAdl_rule marginReq_rule sideCap_rule)

theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ Bd s s' Q.d Q.m ∧ i.toNat < 8 :=
  have r := AbstractCoreRelWireRules.alloc_rule (Q := Q.quad) (b := b) qf hHi h
  ⟨r.1, .of_law r.2.1, r.2.2⟩

theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    StackStep s s' 0 ∧ Bd s s' Q.d Q.m :=
  (AbstractCoreRelWireRules.free_rule (Q := Q.quad) (b := b) qf hi h).imp_right Bd.of_law

theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    StackStep s s' 56 ∧ Bd s s' d m :=
  (AbstractCoreRelWireRules.settle_rule pf hi lo hHi h).imp_right Bd.of_law

theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ Bd s s' Q.d Q.m :=
  (AbstractCoreRelWireRules.premium_rule (Q := Q.quad) qf h).imp_right Bd.of_law

theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  AbstractCoreRelWireRules.setCap_sf (Q := Q.quad) (b := b) qf h

theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  AbstractCoreRelWireRules.addCap_sf (Q := Q.quad) (b := b) qf h

theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ Bd s s' Q.d Q.m :=
  (AbstractCoreRelWireRules.spread_rule (Q := Q.quad) (b := b) qf hlo hHi h).imp_right Bd.of_law

theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ Bd s s' Q.d Q.m :=
  (AbstractCoreRelWireRules.fee_rule (Q := Q.quad) qf h).imp_right Bd.of_law

theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 :=
  AbstractCoreRelWireRules.requireIm_rule (Q := Q.quad) (b := b) qf hlo hHi h

theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ Bd s s' Q.d Q.m :=
  (AbstractCoreRelWireRules.bilat_rule (Q := Q.quad) (b := b) qf hi hj lo hHi h).imp_right Bd.of_law

end Percolator.Verify.AbstractPoolBucketTradeRules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPoolBucketTradeRules."
