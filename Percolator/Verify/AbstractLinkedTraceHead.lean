import Percolator.Verify.AbstractLinkedCoreClock
import LeanSVM.Verify.Hygiene
import Lean

/-!
Allocation counter at the first CPI of a program (Issue #176).

`TraceHead m`: a successful run of `m` keeps the linked-callee list and extends the ghost CPI trace by some
`ext`. If `ext` is empty the transaction data-allocation counter is unchanged, and the first invocation in
`ext`, if any, was decoded with the counter of the start state. It holds for every `SolanaM` program,
including those that perform CPIs (`th_sysInvokeSignedC`), and it is proved by the same structural engine as
`AbstractLinkedClockAuto.cr_auto` (`th_auto`, `th_derive`). It is how the counter is read at the syscall
state of a CPI helper whose staging the wire lemmas describe only up to memory.
-/
namespace Percolator.Verify.AbstractLinkedTraceHead

open Lean Elab Tactic Meta
open LeanSVM LeanSVM.Verify Percolator

structure TraceHead {α : Type} (m : SolanaM α) : Prop where
  keep : ∀ s a t, m s = .ok a t → t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    ∃ ext, t.cpiTrace = s.cpiTrace ++ ext ∧ (ext = [] → t.txDataAllocated = s.txDataAllocated) ∧
      ∀ inv, ext.head? = some inv → inv.txDataAllocated = s.txDataAllocated

theorem th_of_plain {α : Type} {m : SolanaM α}
    (h : ∀ s a t, m s = .ok a t → t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.cpiTrace = s.cpiTrace ∧
      t.txDataAllocated = s.txDataAllocated) : TraceHead m :=
  ⟨fun s a t hRun => ⟨(h s a t hRun).1, [], by rw [(h s a t hRun).2.1, List.append_nil],
    fun _ => (h s a t hRun).2.2, fun _ hh => by cases hh⟩⟩

theorem th_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : TraceHead m) (hf : ∀ a, TraceHead (f a)) : TraceHead (m >>= f) := TraceHead.mk fun s b t hRun => by
  obtain ⟨a, mid, h1, h2⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨l1, e1, t1, a1, i1⟩ := hm.keep s a mid h1
  obtain ⟨l2, e2, t2, a2, i2⟩ := (hf a).keep mid b t h2
  refine ⟨l2.trans l1, e1 ++ e2, by rw [t2, t1, List.append_assoc], fun hE => ?_, fun inv hI => ?_⟩
  · obtain ⟨h1e, h2e⟩ := List.append_eq_nil_iff.mp hE
    exact (a2 h2e).trans (a1 h1e)
  · cases e1 with
    | nil => exact (i2 inv hI).trans (a1 rfl)
    | cons x rest => exact i1 inv hI

theorem th_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : p → TraceHead a) (hb : ¬p → TraceHead b) : TraceHead (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha hp
  · simpa only [hp, ↓reduceIte] using hb hp

theorem th_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, TraceHead (a h)) (hb : ∀ h, TraceHead (b h)) : TraceHead (dite p a b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceDIte] using ha hp
  · simpa only [hp, ↓reduceDIte] using hb hp

theorem th_pure {α : Type} (a : α) : TraceHead (pure a : SolanaM α) := th_of_plain fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_fail {α : Type} (e : UInt64) : TraceHead (SolanaM.fail e : SolanaM α) := th_of_plain fun _ _ _ h => by
  unfold SolanaM.fail at h
  cases h
theorem th_require (c : Bool) (e : UInt64) : TraceHead (SolanaM.require c e) := th_of_plain fun _ _ _ h => by
  unfold SolanaM.require at h
  cases c
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
theorem th_rawLoadU8 (p : Ptr) : TraceHead (rawLoadU8 p) := th_of_plain fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawLoadU16 (p : Ptr) : TraceHead (rawLoadU16 p) := th_of_plain fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawLoadU32 (p : Ptr) : TraceHead (rawLoadU32 p) := th_of_plain fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawLoadU64 (p : Ptr) : TraceHead (rawLoadU64 p) := th_of_plain fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawStoreU8 (p : Ptr) (v : UInt8) : TraceHead (rawStoreU8 p v) := th_of_plain fun _ _ _ h => by
  unfold rawStoreU8 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawStoreU16 (p : Ptr) (v : UInt16) : TraceHead (rawStoreU16 p v) := th_of_plain fun _ _ _ h => by
  unfold rawStoreU16 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawStoreU32 (p : Ptr) (v : UInt32) : TraceHead (rawStoreU32 p v) := th_of_plain fun _ _ _ h => by
  unfold rawStoreU32 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawStoreU64 (p : Ptr) (v : UInt64) : TraceHead (rawStoreU64 p v) := th_of_plain fun _ _ _ h => by
  unfold rawStoreU64 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_rawStackAlloc (n : UInt64) : TraceHead (rawStackAlloc n) := th_of_plain fun _ _ _ h => by
  unfold rawStackAlloc at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem th_sysGetClock (p : Ptr) : TraceHead (sysGetClock p) := th_of_plain fun _ _ _ h => by
  unfold sysGetClock at h
  repeat' split at h
  all_goals first
    | (cases h
       exact ⟨rfl, rfl, rfl⟩)
    | cases h

/-- A successful CPI syscall appends exactly its invocation, decoded with the current counter. -/
theorem sys_trace {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.cpiTrace = s.cpiTrace ++ [decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId
      s.txDataAllocated s.callerSlotPrivileges] := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h
       exact ⟨rfl, rfl⟩)
    | cases h

theorem th_sysInvokeSignedC (ix infos n seeds ns : UInt64) : TraceHead (sysInvokeSignedC ix infos n seeds ns) :=
  TraceHead.mk fun s _ t h => by
    refine ⟨(sys_trace h).1, _, (sys_trace h).2, fun hE => ?_, fun inv hI => ?_⟩
    · cases hE
    · cases hI
      rfl

def thArg (g : MVarId) : MetaM (Expr × Expr) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``TraceHead 2 do
    throwError "th_auto: not a TraceHead goal{indentExpr t}"
  return (t.appFn!, t.appArg!)

def thHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let isCr ← forallTelescopeReducing (← instantiateMVars d.type) fun _ body => do
      pure ((← whnfR body).isAppOfArity ``TraceHead 2)
    unless isCr do continue
    let ok ← observing? do
      let (ms, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
      unless (← isDefEq body (← g.getType)) do throwError "no match"
      g.assign (mkAppN d.toExpr ms)
      for m in ms do
        unless (← m.mvarId!.isAssigned) do m.mvarId!.assumption
    if ok.isSome then return true
  return false

def thStep : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (fn, e0) ← thArg g
  let e := e0.consumeMData.headBeta
  if e.isLet then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp fn (e.letBody!.instantiate1 e.letValue!))]
    return
  let g ← g.replaceTargetDefEq (mkApp fn e)
  replaceMainGoal [g]
  if e.isAppOf ``Bind.bind then
    evalTactic (← `(tactic| refine th_bind ?_ (fun _ => ?_)))
    return
  if e.isAppOf ``ite then
    evalTactic (← `(tactic| refine th_ite _ (fun _ => ?_) (fun _ => ?_)))
    return
  if e.isAppOf ``dite then
    evalTactic (← `(tactic| refine th_dite _ (fun _ => ?_) (fun _ => ?_)))
    return
  if (← isMatcherApp e) then
    evalTactic (← `(tactic| split))
    return
  if (← thHyp g) then
    replaceMainGoal []
    return
  let .const n _ := e.getAppFn | throwError "th_auto: stuck at{indentExpr e}"
  let .str _ last := n | throwError "th_auto: stuck at{indentExpr e}"
  for (c, fields) in (← resolveGlobalName (Name.mkSimple ("th_" ++ last))) do
    unless fields.isEmpty do continue
    let cinfo ← getConstInfo c
    let headOk ← forallTelescope cinfo.type fun _ body =>
      pure (body.isAppOfArity ``TraceHead 2 && body.appArg!.getAppFn.isConstOf n)
    unless headOk do continue
    let ok ← observing? do
      let gs ← g.apply (← mkConstWithFreshMVarLevels c)
      unless gs.isEmpty do throwError "open goals"
    if ok.isSome then
      replaceMainGoal []
      return
  if (WF.eqnInfoExt.find? (← getEnv) n).isSome then
    throwError "th_auto: well-founded recursion needs a lemma th_{last} for{indentExpr e}"
  let some e' ← unfoldDefinition? e | throwError "th_auto: cannot unfold{indentExpr e}"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp fn e'.headBeta)]

partial def thLoop : TacticM Unit := do
  match (← getUnsolvedGoals) with
  | [] => return
  | g :: rest =>
    setGoals [g]
    thStep
    setGoals ((← getUnsolvedGoals) ++ rest)
    thLoop

/-- Close a `TraceHead` goal by structural descent over binds, branches and matches, unfolding
    definitions and closing leaves with hypotheses or lemmas named `th_<last name component>`. -/
elab "th_auto" : tactic => thLoop


/-- State and prove `th_<f> : ∀ args, TraceHead (f args)` for each listed `SolanaM` definition. -/
elab "th_derive " ids:ident+ : command => do
  for id in ids do
    let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let .str _ last := n | throwError "th_derive: bad name {n}"
    let thmName := (← getCurrNamespace) ++ Name.mkSimple ("th_" ++ last)
    let isWF := (WF.eqnInfoExt.find? (← getEnv) n).isSome
    Command.liftTermElabM do
      let info ← getConstInfo n
      unless info.levelParams.isEmpty do throwError "th_derive: universe-polymorphic {n}"
      let arity ← forallTelescope info.type fun xs _ => pure xs.size
      let stmt ← forallTelescope info.type fun xs _ => do
        mkForallFVars xs (← mkAppM ``TraceHead #[mkAppN (mkConst n) xs])
      let xs := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
      let f := mkIdent n
      let tac ← if isWF then
          `(tactic| (intro $xs*
                     fun_induction $f $xs*
                     th_auto))
        else
          `(tactic| (intro $xs*
                     th_auto))
      let pf ← Term.elabTermEnsuringType (← `(by $tac:tactic)) stmt
      Term.synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      if (← MonadLog.hasErrors) || pf.hasMVar then throwError "th_derive: incomplete proof of {thmName}"
      addDecl (.thmDecl { name := thmName, levelParams := [], type := stmt, value := pf })



#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedTraceHead."
end Percolator.Verify.AbstractLinkedTraceHead
