import Percolator.Verify.AbstractLinkedCoreClock
import LeanSVM.Verify.Hygiene
import Lean

/-!
`ClockReplaySafe` automation (Issue #176).

`cr_auto` closes `ClockReplaySafe m` by structural descent over the term `m`: binds (`cr_bind`), `if`
(`cr_ite`), dependent `if` (`cr_dite`), matches (`split`), `let`, then a hypothesis, then a lemma named
`cr_<last name component of the head constant>`, and otherwise it unfolds the head definition. It refuses
to unfold a well-founded recursive definition: those need a `cr_` lemma, proved by functional induction.
`cr_derive f` states and proves `∀ args, ClockReplaySafe (f args)` as `cr_<f>` in the current namespace
(by `cr_auto`, after `fun_induction` when `f` is well-founded recursive).

The tactic only assembles kernel-checked proof terms from the `cr_` lemmas, it adds no axioms.
-/

namespace Percolator.Verify.AbstractLinkedClockAuto

open Lean Elab Tactic Meta
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Verify.AbstractLinkedCoreClock

theorem cr_fail {α : Type} (e : UInt64) : ClockReplaySafe (SolanaM.fail e : SolanaM α) :=
  ⟨fun _ _ _ _ _ h => by
    unfold SolanaM.fail at h
    cases h⟩

theorem cr_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, ClockReplaySafe (a h)) (hb : ∀ h, ClockReplaySafe (b h)) : ClockReplaySafe (dite p a b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceDIte] using ha hp
  · simpa only [hp, ↓reduceDIte] using hb hp

theorem cr_rawStoreU8 (p : Ptr) (v : UInt8) : ClockReplaySafe (rawStoreU8 p v) := by
  have h := cr_storeU8 p 0 v
  unfold storeU8 at h
  rwa [UInt64.add_zero] at h
theorem cr_rawStoreU32 (p : Ptr) (v : UInt32) : ClockReplaySafe (rawStoreU32 p v) := by
  have h := cr_storeU32 p 0 v
  unfold storeU32 at h
  rwa [UInt64.add_zero] at h
theorem cr_rawStoreU64 (p : Ptr) (v : UInt64) : ClockReplaySafe (rawStoreU64 p v) := by
  have h := cr_storeU64 p 0 v
  unfold storeU64 at h
  rwa [UInt64.add_zero] at h
theorem cr_rawLoadU16 (p : Ptr) : ClockReplaySafe (rawLoadU16 p) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨s2, by simp only [rawLoadU16, SvmState.readU16, hEq.1.1], hEq⟩⟩
theorem cr_rawStoreU16 (p : Ptr) (v : UInt16) : ClockReplaySafe (rawStoreU16 p v) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold rawStoreU16 at hRun ⊢
    cases hRun
    refine ⟨s2.writeU16 p v, rfl, ⟨?_, hEq.1.2⟩, hEq.2⟩
    dsimp only [SvmState.writeU16, SvmState.writeU8]
    rw [hEq.1.1]⟩
theorem cr_storeU16 (p off : Ptr) (v : UInt16) : ClockReplaySafe (storeU16 p off v) := cr_rawStoreU16 (p + off) v
theorem cr_loadU16 (p off : Ptr) : ClockReplaySafe (loadU16 p off) := cr_rawLoadU16 (p + off)

def crArg (g : MVarId) : MetaM (Expr × Expr) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``ClockReplaySafe 2 do
    throwError "cr_auto: not a ClockReplaySafe goal{indentExpr t}"
  return (t.appFn!, t.appArg!)

def crHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let isCr ← forallTelescopeReducing (← instantiateMVars d.type) fun _ body => do
      pure ((← whnfR body).isAppOfArity ``ClockReplaySafe 2)
    unless isCr do continue
    let ok ← observing? do
      let (ms, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
      unless (← isDefEq body (← g.getType)) do throwError "no match"
      g.assign (mkAppN d.toExpr ms)
      for m in ms do
        unless (← m.mvarId!.isAssigned) do m.mvarId!.assumption
    if ok.isSome then return true
  return false

def crStep : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (fn, e0) ← crArg g
  let e := e0.consumeMData.headBeta
  if e.isLet then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp fn (e.letBody!.instantiate1 e.letValue!))]
    return
  let g ← g.replaceTargetDefEq (mkApp fn e)
  replaceMainGoal [g]
  if e.isAppOf ``Bind.bind then
    evalTactic (← `(tactic| refine cr_bind ?_ (fun _ => ?_)))
    return
  if e.isAppOf ``ite then
    evalTactic (← `(tactic| refine cr_ite _ ?_ ?_))
    return
  if e.isAppOf ``dite then
    evalTactic (← `(tactic| refine cr_dite _ (fun _ => ?_) (fun _ => ?_)))
    return
  if (← isMatcherApp e) then
    evalTactic (← `(tactic| split))
    return
  if (← crHyp g) then
    replaceMainGoal []
    return
  let .const n _ := e.getAppFn | throwError "cr_auto: stuck at{indentExpr e}"
  let .str _ last := n | throwError "cr_auto: stuck at{indentExpr e}"
  for (c, fields) in (← resolveGlobalName (Name.mkSimple ("cr_" ++ last))) do
    unless fields.isEmpty do continue
    let cinfo ← getConstInfo c
    let headOk ← forallTelescope cinfo.type fun _ body =>
      pure (body.isAppOfArity ``ClockReplaySafe 2 && body.appArg!.getAppFn.isConstOf n)
    unless headOk do continue
    let ok ← observing? do
      let gs ← g.apply (← mkConstWithFreshMVarLevels c)
      unless gs.isEmpty do throwError "open goals"
    if ok.isSome then
      replaceMainGoal []
      return
  if (WF.eqnInfoExt.find? (← getEnv) n).isSome then
    throwError "cr_auto: well-founded recursion needs a lemma cr_{last} for{indentExpr e}"
  let some e' ← unfoldDefinition? e | throwError "cr_auto: cannot unfold{indentExpr e}"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp fn e'.headBeta)]

partial def crLoop : TacticM Unit := do
  match (← getUnsolvedGoals) with
  | [] => return
  | g :: rest =>
    setGoals [g]
    crStep
    setGoals ((← getUnsolvedGoals) ++ rest)
    crLoop

/-- Close a `ClockReplaySafe` goal by structural descent over binds, branches and matches, unfolding
    definitions and closing leaves with hypotheses or lemmas named `cr_<last name component>`. -/
elab "cr_auto" : tactic => crLoop


/-- State and prove `cr_<f> : ∀ args, ClockReplaySafe (f args)` for each listed `SolanaM` definition. -/
elab "cr_derive " ids:ident+ : command => do
  for id in ids do
    let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let .str _ last := n | throwError "cr_derive: bad name {n}"
    let thmName := (← getCurrNamespace) ++ Name.mkSimple ("cr_" ++ last)
    let isWF := (WF.eqnInfoExt.find? (← getEnv) n).isSome
    Command.liftTermElabM do
      let info ← getConstInfo n
      unless info.levelParams.isEmpty do throwError "cr_derive: universe-polymorphic {n}"
      let arity ← forallTelescope info.type fun xs _ => pure xs.size
      let stmt ← forallTelescope info.type fun xs _ => do
        mkForallFVars xs (← mkAppM ``ClockReplaySafe #[mkAppN (mkConst n) xs])
      let xs := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
      let f := mkIdent n
      let tac ← if isWF then
          `(tactic| (intro $xs*
                     fun_induction $f $xs*
                     cr_auto))
        else
          `(tactic| (intro $xs*
                     cr_auto))
      let pf ← Term.elabTermEnsuringType (← `(by $tac:tactic)) stmt
      Term.synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      if (← MonadLog.hasErrors) || pf.hasMVar then throwError "cr_derive: incomplete proof of {thmName}"
      addDecl (.thmDecl { name := thmName, levelParams := [], type := stmt, value := pf })

theorem cr_skipAccounts (cur : Ptr) (n : UInt64) : ClockReplaySafe (Input.skipAccounts cur n) := by
  fun_induction Input.skipAccounts cur n
  cr_auto

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedClockAuto."
end Percolator.Verify.AbstractLinkedClockAuto

