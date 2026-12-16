/-
  Percolator.Verify.AbstractOpenOwnerTradeCore — Owner and band-field preservation
  across `tradeCore` modes 0-3 (`tradeCore_ownersKept`, `ownerCoreRule`, `owners_close`, `band_close`).
-/
import Percolator.Verify.AbstractOpenOwnerQuadFrame
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTradeCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractCoreLiveRules AbstractCoreLiveInsBuf AbstractCoreLiveTradeCore AbstractOpenOwnerBandFrame
open AbstractOpenOwnerQuadFrame

open Lean Elab Tactic Meta in
def addSymFrameBounds : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← whnf d.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let f := mkIdent d.userName
      evalTactic (← `(tactic| have bound := ($f).spLe))

open Lean Elab Tactic Meta in
def clearPropsUnless (keep : Name → Bool) : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      unless (ty.find? fun e => match e with | .const n _ => keep n | _ => false).isSome do
        let h := mkIdent d.userName
        evalTactic (← `(tactic| try clear $h))

open Lean Elab Tactic Meta in
def tryEachSymFrame (skipHframe : Bool) (act : Ident → Expr → TacticM Unit) : TacticM Unit :=
  withMainContext do
    for d in (← getLCtx).decls.toList.filterMap id do
      let ty ← whnf d.type
      if ty.isAppOfArity ``SymExec.SymFrame 3 then
        let wall := ty.getAppArgs[0]!
        let isQuad := (wall.find? fun e => e.isConstOf ``OwnerQuad.Wall || e.isConstOf ``QuadWall).isSome
        unless isQuad || (skipHframe && d.userName.eraseMacroScopes.toString == "hframe") do
          let saved ← saveState
          let msgs ← Core.getMessageLog
          Core.setMessageLog {}
          try
            act (mkIdent d.userName) wall
            let failed := (← Core.getMessageLog).hasErrors
            Core.setMessageLog msgs
            if failed then saved.restore
          catch _ =>
            saved.restore
            Core.setMessageLog msgs

open Lean Elab Tactic Meta in
scoped elab "owners_close" : tactic => withMainContext do
  addSymFrameBounds
  let qf := mkIdent `qf
  for d in (← getLCtx).decls.toList.filterMap id do
    if ← isProp d.type then
      if (d.type.find? fun e => e.isConstOf ``SvmStep).isSome then
        let h := mkIdent d.userName
        evalTactic (← `(tactic| try clear $h))
  tryEachSymFrame true fun frame _ => do
    evalTactic (← `(tactic| have keptFrame := ownersKept_of_frame $qf (by omega) $frame (by
      intro p choice x hx hw
      rcases choice with same | same
      · rw [same] at hx
        have whole := ($qf).pfL.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
        first | exact hw | svm_frame_arith
      · rw [same] at hx
        have whole := ($qf).pfS.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
        first | exact hw | svm_frame_arith)))
  evalTactic (← `(tactic| simp only [OwnersKept] at *))
  clearPropsUnless fun n => n == ``OwnersKept || n == ``PortfolioHeader.owner
  evalTactic (← `(tactic| constructor))
  evalTactic (← `(tactic| all_goals grind only))

open Lean Elab Tactic Meta in
scoped elab "band_close" : tactic => withMainContext do
  addSymFrameBounds
  let qf := mkIdent `qf
  tryEachSymFrame false fun frame _ => do
    evalTactic (← `(tactic| have bandFrame := bandFields_frame ($qf).pfL (by omega) $frame (by
      intro x hx hw
      rcases hx with hx | hx | hx
      all_goals first | exact hw | svm_frame_arith)))
  clearPropsUnless fun n => n == ``BandFields
  evalTactic (← `(tactic| first | assumption | grind only))

set_option hygiene false in
scoped macro "unpack_qf" : tactic => `(tactic| (
  have swapped := qf.swap
  have pfL := qf.pfL
  have pfS := qf.pfS
  have vd := pfL.vd
  have vm := pfL.vm
  have vl := pfL.vp
  have vr := pfS.vp
  have dl := pfL.dp
  have dr := pfS.dp
  have ml := pfL.mp
  have mr := pfS.mp
  have lr := qf.disjLS))

set_option hygiene false in
local macro "owners_quad_finish" : tactic => `(tactic| (
  all_goals
    try subst hpost
    first
    | refine ⟨hframe.weaken (by
        unfold OwnerQuad.Wall QuadWall
        svm_wall_sub), PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
      owners_close
    | assumption
    | constructor
      all_goals omega))

theorem ownerSpreadQ {Q : OwnerQuad} {b : Bool} {qty price : Ptr} {clamp : Bool} {s t : SvmState}
    (qf : Q.Frame) (low : 16 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : applyExecSpread Q.m (Q.p b) (Q.p !b) qty price clamp s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 16 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  unfold applyExecSpread at run
  svm_symexec +split run using [ownerSetCapQ, ownerAddCapQ]
  all_goals
    try subst hpost
    first
    | exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _, OwnersKept.refl _ _ _⟩
    | refine ⟨hframe.weaken (by
        simp only [OwnerQuad.Wall, QuadWall]
        svm_wall_sub), PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
      owners_close

theorem ownerBilateral {Q : OwnerQuad} {slotL slotS qty redL redS cur : Ptr}
    {positive : Bool} {s t : SvmState} (qf : Q.Frame)
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (low : 112 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur positive s = .ok () t) :
    SymExec.SymFrame (Q.Wall) s t ∧ StackStep s t 112 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m := by
  unpack_qf
  unfold bilateralReduceCore at run
  svm_symexec +split run using [deriveAdl_frame, closeCap_frame, ownerMarketWriteQ, ownerDebitQ]
  all_goals
    try subst hpost
    first
    | refine ⟨hframe.weaken (by
        unfold OwnerQuad.Wall QuadWall
        svm_wall_sub), PeelFrameAuto.StackStep.mono hstack (by decide), by owners_close, by band_close⟩
    | assumption
    | constructor
      all_goals omega

private theorem tradeCore_m23_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  unpack_qf
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  rcases mode with mode | mode
  all_goals
    svm_symexec run using [ownerClock]
    replace run := ownerOracleIte run
    svm_symexec +split run using [ownerFindLeg, ownerAllocQ, ownerSettleQ,
      sideCap_rule, closeCap_frame, ownerDebitQ, ownerSpreadQ, marginReq_rule, ownerSetCapQ,
      ownerFeeQ, ownerPremiumQ, ownerCreditQ, ownerRequireImQ, ownerFreeQ]
  owners_quad_finish

private theorem tradeCore_m0_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  unpack_qf
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec +split run using [ownerClock, oracle_rule, ownerAllocQ, ownerSettleQ, ownerSpreadQ,
    postAdl_rule, deriveAdl_frame, closeCap_frame, marginReq_rule, ownerSetCapQ, ownerFeeQ,
    ownerPremiumQ, ownerMarketWriteQ, ownerCreditQ, ownerRequireImQ]
  owners_quad_finish

private theorem tradeCore_m1_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  unpack_qf
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec +split run using [ownerClock, ownerFindLeg, ownerSettleQ, sideCap_rule,
    ownerBilateral, ownerSpreadQ, ownerRequireImQ, ownerFreeQ]
  owners_quad_finish

theorem tradeCore_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 1056)
    (run : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t := by
  by_cases h23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m23_ownersKept qf room h23 run
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0_ownersKept qf room h0 run
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1_ownersKept qf room h1 run
  have high := room.2
  have low := room.1
  unfold tradeCore at run
  svm_symexec run using [ownerClock]
  cases run

theorem ownerCoreRule {Q : OwnerQuad} {b : Bool} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (low : 1056 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 1056 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 1056 ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  have step := ownerOrient (Q := Q) (b := b) (tradeCore_ownersKept
    (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p b) (Q.p !b)⟩) (OwnerQuad.oriented qf b) ⟨low, high⟩ run)
  refine ⟨step.1, step.2.1, step.2.2, ?_, step.2.1.2⟩
  have bound := step.2.1.1
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTradeCore."
end Percolator.Verify.AbstractOpenOwnerTradeCore
