import Percolator.Verify.AbstractLinkedCoreClock
import LeanSVM.Verify.Hygiene
import Lean

/-!
Runtime configuration kept by CPI-free code (Issue #176).

`CfgKeep m`: a successful run of `m` leaves the transaction data-allocation counter, the CPI handler, the
linked-callee list, the caller slot privileges and the caller program id unchanged. It holds for every
`SolanaM` program that performs no CPI. `kc_auto` proves it by structural descent (binds, branches, matches,
unfolding, lemmas named `kc_<last name component>`), and `kc_derive f` states and proves it for a definition,
by functional induction when `f` is well-founded recursive. This is the same engine as
`AbstractLinkedClockAuto.cr_auto` for another property.
-/
namespace Percolator.Verify.AbstractLinkedCfgKeep

open Lean Elab Tactic Meta
open LeanSVM LeanSVM.Verify Percolator

/-- A successful run keeps the allocation counter and the CPI configuration. -/
structure CfgKeep {α : Type} (m : SolanaM α) : Prop where
  keep : ∀ s a t, m s = .ok a t → t.txDataAllocated = s.txDataAllocated ∧ t.cpiHandler = s.cpiHandler ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.callerProgramId = s.callerProgramId

theorem kc_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CfgKeep m) (hf : ∀ a, CfgKeep (f a)) : CfgKeep (m >>= f) := CfgKeep.mk fun s b t hRun => by
  obtain ⟨a, mid, h1, h2⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨a1, a2, a3, a4, a5⟩ := hm.keep s a mid h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := (hf a).keep mid b t h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem kc_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : p → CfgKeep a) (hb : ¬p → CfgKeep b) : CfgKeep (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha hp
  · simpa only [hp, ↓reduceIte] using hb hp

theorem kc_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, CfgKeep (a h)) (hb : ∀ h, CfgKeep (b h)) : CfgKeep (dite p a b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceDIte] using ha hp
  · simpa only [hp, ↓reduceDIte] using hb hp

theorem kc_pure {α : Type} (a : α) : CfgKeep (pure a : SolanaM α) := CfgKeep.mk fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kc_fail {α : Type} (e : UInt64) : CfgKeep (SolanaM.fail e : SolanaM α) := CfgKeep.mk fun _ _ _ h => by
  unfold SolanaM.fail at h
  cases h

theorem kc_require (c : Bool) (e : UInt64) : CfgKeep (SolanaM.require c e) := CfgKeep.mk fun _ _ _ h => by
  unfold SolanaM.require at h
  cases c
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kc_rawLoadU8 (p : Ptr) : CfgKeep (rawLoadU8 p) := CfgKeep.mk fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawLoadU16 (p : Ptr) : CfgKeep (rawLoadU16 p) := CfgKeep.mk fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawLoadU32 (p : Ptr) : CfgKeep (rawLoadU32 p) := CfgKeep.mk fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawLoadU64 (p : Ptr) : CfgKeep (rawLoadU64 p) := CfgKeep.mk fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawStoreU8 (p : Ptr) (v : UInt8) : CfgKeep (rawStoreU8 p v) := CfgKeep.mk fun _ _ _ h => by
  unfold rawStoreU8 at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawStoreU16 (p : Ptr) (v : UInt16) : CfgKeep (rawStoreU16 p v) := CfgKeep.mk fun _ _ _ h => by
  unfold rawStoreU16 at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawStoreU32 (p : Ptr) (v : UInt32) : CfgKeep (rawStoreU32 p v) := CfgKeep.mk fun _ _ _ h => by
  unfold rawStoreU32 at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawStoreU64 (p : Ptr) (v : UInt64) : CfgKeep (rawStoreU64 p v) := CfgKeep.mk fun _ _ _ h => by
  unfold rawStoreU64 at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_rawStackAlloc (n : UInt64) : CfgKeep (rawStackAlloc n) := CfgKeep.mk fun _ _ _ h => by
  unfold rawStackAlloc at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kc_sysGetClock (p : Ptr) : CfgKeep (sysGetClock p) := CfgKeep.mk fun _ _ _ h => by
  unfold sysGetClock at h
  repeat' split at h
  all_goals first
    | (cases h
       exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | cases h

def kcArg (g : MVarId) : MetaM (Expr × Expr) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``CfgKeep 2 do
    throwError "kc_auto: not a CfgKeep goal{indentExpr t}"
  return (t.appFn!, t.appArg!)

def kcHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let isCr ← forallTelescopeReducing (← instantiateMVars d.type) fun _ body => do
      pure ((← whnfR body).isAppOfArity ``CfgKeep 2)
    unless isCr do continue
    let ok ← observing? do
      let (ms, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
      unless (← isDefEq body (← g.getType)) do throwError "no match"
      g.assign (mkAppN d.toExpr ms)
      for m in ms do
        unless (← m.mvarId!.isAssigned) do m.mvarId!.assumption
    if ok.isSome then return true
  return false

def kcStep : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (fn, e0) ← kcArg g
  let e := e0.consumeMData.headBeta
  if e.isLet then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp fn (e.letBody!.instantiate1 e.letValue!))]
    return
  let g ← g.replaceTargetDefEq (mkApp fn e)
  replaceMainGoal [g]
  if e.isAppOf ``Bind.bind then
    evalTactic (← `(tactic| refine kc_bind ?_ (fun _ => ?_)))
    return
  if e.isAppOf ``ite then
    evalTactic (← `(tactic| refine kc_ite _ (fun _ => ?_) (fun _ => ?_)))
    return
  if e.isAppOf ``dite then
    evalTactic (← `(tactic| refine kc_dite _ (fun _ => ?_) (fun _ => ?_)))
    return
  if (← isMatcherApp e) then
    evalTactic (← `(tactic| split))
    return
  if (← kcHyp g) then
    replaceMainGoal []
    return
  let .const n _ := e.getAppFn | throwError "kc_auto: stuck at{indentExpr e}"
  let .str _ last := n | throwError "kc_auto: stuck at{indentExpr e}"
  for (c, fields) in (← resolveGlobalName (Name.mkSimple ("kc_" ++ last))) do
    unless fields.isEmpty do continue
    let cinfo ← getConstInfo c
    let headOk ← forallTelescope cinfo.type fun _ body =>
      pure (body.isAppOfArity ``CfgKeep 2 && body.appArg!.getAppFn.isConstOf n)
    unless headOk do continue
    let ok ← observing? do
      let gs ← g.apply (← mkConstWithFreshMVarLevels c)
      unless gs.isEmpty do throwError "open goals"
    if ok.isSome then
      replaceMainGoal []
      return
  if (WF.eqnInfoExt.find? (← getEnv) n).isSome then
    throwError "kc_auto: well-founded recursion needs a lemma kc_{last} for{indentExpr e}"
  let some e' ← unfoldDefinition? e | throwError "kc_auto: cannot unfold{indentExpr e}"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp fn e'.headBeta)]

partial def kcLoop : TacticM Unit := do
  match (← getUnsolvedGoals) with
  | [] => return
  | g :: rest =>
    setGoals [g]
    kcStep
    setGoals ((← getUnsolvedGoals) ++ rest)
    kcLoop

/-- Close a `CfgKeep` goal by structural descent over binds, branches and matches, unfolding
    definitions and closing leaves with hypotheses or lemmas named `kc_<last name component>`. -/
elab "kc_auto" : tactic => kcLoop


/-- State and prove `kc_<f> : ∀ args, CfgKeep (f args)` for each listed `SolanaM` definition. -/
elab "kc_derive " ids:ident+ : command => do
  for id in ids do
    let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let .str _ last := n | throwError "kc_derive: bad name {n}"
    let thmName := (← getCurrNamespace) ++ Name.mkSimple ("kc_" ++ last)
    let isWF := (WF.eqnInfoExt.find? (← getEnv) n).isSome
    Command.liftTermElabM do
      let info ← getConstInfo n
      unless info.levelParams.isEmpty do throwError "kc_derive: universe-polymorphic {n}"
      let arity ← forallTelescope info.type fun xs _ => pure xs.size
      let stmt ← forallTelescope info.type fun xs _ => do
        mkForallFVars xs (← mkAppM ``CfgKeep #[mkAppN (mkConst n) xs])
      let xs := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
      let f := mkIdent n
      let tac ← if isWF then
          `(tactic| (intro $xs*
                     fun_induction $f $xs*
                     kc_auto))
        else
          `(tactic| (intro $xs*
                     kc_auto))
      let pf ← Term.elabTermEnsuringType (← `(by $tac:tactic)) stmt
      Term.synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      if (← MonadLog.hasErrors) || pf.hasMVar then throwError "kc_derive: incomplete proof of {thmName}"
      addDecl (.thmDecl { name := thmName, levelParams := [], type := stmt, value := pf })


#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCfgKeep."
end Percolator.Verify.AbstractLinkedCfgKeep
