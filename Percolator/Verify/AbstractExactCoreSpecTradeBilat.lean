import Percolator.Verify.AbstractExactCoreSpecTradeModel

/-!
# Exact record-level spec for `bilateralReduceCore` (`tradeCore` mode 1 OI / rawBasis / ADL reduction)

`bilatModel` is the pure post-state of the bilateral reduction on a `TradeState`, and
`bilateralReduceCore_exact` proves the compiled kernel refines it, from the successful run alone.
`BilatGuards` records the kernel `require`s that the run establishes.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeBilat

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel

/-- The optional post-reduction close-cap check of `bilateralReduceCore` only touches the stack. -/
theorem capCheck_skip {α : Type} {c : Prop} [Decidable c] {r oi raw : UInt64} {k : SolanaM α} {a : α}
    {s t : SvmState} (room : StackRoom s 8)
    (h : (if c then (do
        let x ← legCloseCap r oi raw
        SolanaM.require (decide (x > 0)) PErr.invalidParams
        k) else k) s = .ok a t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ StackStep s u 8 ∧ k u = .ok a t := by
  split at h
  · bdn x u hk
    obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨fr, st⟩ := closeCap_frame room.1 room.2 hk
    exact ⟨u, fr.to_memStackOr room.2, st, h⟩
  · exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, h⟩

theorem bilat_prefix {d m pL pS iL iS qty redL redS cur : UInt64} {req : Bool} {s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {LL LS : Leg}
    (c : Ctx s s d m pL (legPtrAt pL iL) D M H LL) (rs : Leg.read s (legPtrAt pS iS) = LS)
    (room : StackRoom s 32)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cur req s = .ok () t) :
    BilatGuards M LL LS qty redL redS ∧
    ∃ u, MemStackOr s u (fun _ => False) ∧ StackStep s u 32 ∧
      reductionTail m pL pS iL iS redL redS cur (M.oiLong - qty) (M.oiShort - qty)
        (M.rawBasisLong - redL) (M.rawBasisShort - redS)
        (deriveAdlVal (M.oiLong - qty) (M.rawBasisLong - redL))
        (deriveAdlVal (M.oiShort - qty) (M.rawBasisShort - redS)) u = .ok () t := by
  unfold bilateralReduceCore at h
  simp only [← reductionTail.eq_def] at h
  ctx_peel h
  have g1 := hg
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rw [rs] at h
  obtain ⟨g2, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨g3, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt] at g1 g2 g3
  bdn adlL s1 k1
  obtain ⟨t1, e1, st1, m1, -⟩ := deriveAdlU64_adl_ok _ _ s g3.1 (room.mono (by decide))
  injection k1.symm.trans e1 with ea es
  subst ea
  subst es
  have room1 : StackRoom s1 24 := StackStep.room_after (need := 24) room st1
  bdn adlS s2 k2
  obtain ⟨t2, e2, st2, m2, -⟩ := deriveAdlU64_adl_ok _ _ s1 g3.2 (room1.mono (by decide))
  injection k2.symm.trans e2 with ea es
  subst ea
  subst es
  have room2 : StackRoom s2 16 := StackStep.room_after (need := 16) room1 st2
  refine ⟨⟨g1.1.1.1.1.1, g1.1.1.1.1.2, g1.1.1.1.2, g1.1.1.2, g1.1.2, g1.2, g2.1, g2.2, g3.1, g3.2⟩, ?_⟩
  cases req
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨s2, m1.trans_same m2, (st1.trans st2).mono (by decide), h⟩
  · simp only [↓reduceIte] at h
    obtain ⟨u1, m3, st3, h⟩ := capCheck_skip (room2.mono (by decide)) h
    have room3 : StackRoom u1 8 := StackStep.room_after (need := 8) room2 st3
    obtain ⟨u2, m4, st4, h⟩ := capCheck_skip room3 h
    exact ⟨u2, (m1.trans_same m2).trans_same (m3.trans_same m4), (st1.trans st2).trans (st3.trans st4), h⟩

/-- The six-field market write keeps the stack pointer (reads the `ctx_peel` store facts in context). -/
macro "mkt6_sp" : tactic => `(tactic| (
  simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong, Market.set_rawBasisShort,
    Market.set_adlLong, Market.set_adlShort] at *
  grind only [→ storeU64_sp]))

/-- Exact refinement of `bilateralReduceCore`: from the successful run alone, the six records read as
    `bilatModel`, every other leg slot is untouched, and `BilatOk` holds on the pre-state. -/
theorem bilateralReduceCore_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {qty redL redS cur : UInt64} {req : Bool}
    {s t : SvmState} {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 112)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cur req s = .ok () t) :
    Reads t d m pL pS iL iS (bilatModel T qty redL redS cur) ∧ StackStep s t 112 ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS ∧ BilatOk T qty redL redS := by
  obtain ⟨g, u, mu, stu, h⟩ := bilat_prefix r.ctxL r.legS (room.mono (by decide)) h
  have ru := r.stackOnly qf hiL hiS mu
  have roomU : StackRoom u 80 := StackStep.room_after (need := 80) room stu
  have f := qf.pfL.leg hiL
  have c := ru.ctxL
  unfold reductionTail at h
  ctx_peel h
  have roomW := roomAt c roomU (by mkt6_sp)
  bdn _ t1 d1
  obtain ⟨c1, st1, ok1⟩ := debitLegRaw_exact qf.pfL hiL c (roomW.mono (by decide)) d1
  obtain ⟨r1, oL1, oS1⟩ := ru.stepL qf hiL hiS c1
  have room1 : StackRoom t1 40 := StackStep.room_after (need := 40) roomW st1
  obtain ⟨c2, st2, ok2⟩ := debitLegRaw_exact qf.pfS hiS r1.ctxS room1 h
  obtain ⟨r2, oL2, oS2⟩ := r1.stepS qf hiL hiS c2
  exact ⟨r2, stu.trans ((stepFrom c (by mkt6_sp) st1).trans st2),
    (OtherLegs.of_stack qf.pfL iL mu).trans (oL1.trans oL2),
    (OtherLegs.of_stack qf.pfS iS mu).trans (oS1.trans oS2), ⟨g, ok1, ok2⟩⟩

end Percolator.Verify.AbstractExactCoreSpecTradeBilat

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeBilat."
