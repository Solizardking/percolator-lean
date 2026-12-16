import Percolator.Verify.AbstractOp23SettledTradeCore

/-!
Unconditional preservation of `slot` and 8-byte `stackSp` alignment (`SpMeta s t`) across
base LeanSVM primitives and Percolator loops. Used by `AbstractOp23SettledDispatchOffer` to prove
`SpMeta` for reducing-close `tradeCore` / `tradeNettedCore` / `dispatchOfferCore`.
The `psm_auto` tactic defined here proves `PresSpMeta m` for loop-free kernels with no per-kernel script (loops go
through `fun_induction` first). Later files of the tower reuse it.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledSpMeta

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels

/-- Preservation of clock slot and 8-byte stack alignment across an SVM execution step. -/
def SpMeta (s t : SvmState) : Prop :=
  t.slot = s.slot ∧ t.stackSp.toNat % 8 = s.stackSp.toNat % 8

theorem SpMeta.refl (s : SvmState) : SpMeta s s := ⟨rfl, rfl⟩

theorem SpMeta.trans {s u t : SvmState} (a : SpMeta s u) (b : SpMeta u t) : SpMeta s t :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- Unconditional `SpMeta` preservation for a `SolanaM` computation. -/
structure PresSpMeta {α : Type} (m : SolanaM α) : Prop where
  ok : ∀ s r t, m s = .ok r t → SpMeta s t

theorem PresSpMeta.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PresSpMeta m) (hf : ∀ r, PresSpMeta (f r)) : PresSpMeta (m >>= f) :=
  ⟨fun s r t h => by
    obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    exact (hm.ok s a u h1).trans ((hf a).ok u r t h2)⟩

theorem PresSpMeta.pure {α : Type} (a : α) : PresSpMeta (Pure.pure a) :=
  ⟨fun s r t h => by
    obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp h
    exact hEq ▸ .refl s⟩

theorem PresSpMeta.solPure {α : Type} (a : α) : PresSpMeta (SolanaM.pure a) := PresSpMeta.pure a

theorem PresSpMeta.fail {α : Type} (e : UInt64) : PresSpMeta (SolanaM.fail (α := α) e) :=
  ⟨fun _ _ _ h => by cases h⟩

theorem PresSpMeta.req (c : Bool) (e : UInt64) : PresSpMeta (SolanaM.require c e) :=
  ⟨fun s r t h => by
    obtain ⟨_, hEq⟩ := (require_ok_iff ..).mp h
    exact hEq ▸ .refl s⟩

theorem PresSpMeta.ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : c → PresSpMeta a) (hb : ¬c → PresSpMeta b) : PresSpMeta (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact ha hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact hb hc

theorem u64_sub_mod8 (a k : UInt64) (hk : k.toNat % 8 = 0) :
    (a - k).toNat % 8 = a.toNat % 8 := by
  have h8 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  have ha := a.toNat_lt
  have hkl := k.toNat_lt
  rw [UInt64.toNat_sub, Nat.mod_mod_of_dvd _ h8]
  omega

private theorem aligned_mod8 (x : UInt64) : ((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)).toNat % 8 = 0 := by
  have h : (x &&& 0xFFFFFFFFFFFFFFF8 : UInt64) &&& 7 = 0 := by
    rw [UInt64.and_assoc]
    change x &&& 0 = 0
    exact UInt64.and_zero
  have hMod : ((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)).toNat % 8 =
      (((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)) &&& 7).toNat := by
    rw [UInt64.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 3).symm
  rw [hMod, h]
  rfl

theorem spMeta_rawStackAlloc (n : UInt64) : PresSpMeta (rawStackAlloc n) :=
  ⟨fun s r t h => by
    unfold rawStackAlloc at h
    cases h
    exact ⟨rfl, u64_sub_mod8 s.stackSp _ (aligned_mod8 (n + 7))⟩⟩

theorem spMeta_stackAlloc (n : UInt64) : PresSpMeta (stackAlloc n) := spMeta_rawStackAlloc n

theorem spMeta_mulDiv64 (a b d : UInt64) : PresSpMeta (Math.mulDiv64 a b d) :=
  ⟨fun s r t h => by
    rcases mulDiv64_state_eq a b d r s t h with hEq | hEq
    · exact hEq ▸ .refl s
    · rw [hEq]
      exact ⟨rfl, u64_sub_mod8 s.stackSp 8 rfl⟩⟩

theorem spMeta_checkedAdd64 (a b : UInt64) : PresSpMeta (checkedAdd64 a b) :=
  .bind (.req ..) fun _ => .pure _

theorem spMeta_checkedSub64 (a b : UInt64) (e : UInt64 := Err.arithmeticOverflow) :
    PresSpMeta (checkedSub64 a b e) := .bind (.req ..) fun _ => .pure _

theorem spMeta_rawLoadU8 (p : Ptr) : PresSpMeta (rawLoadU8 p) :=
  ⟨fun s _ _ h => (SvmStep.ok.inj h).2.symm ▸ .refl s⟩

theorem spMeta_rawLoadU64 (p : Ptr) : PresSpMeta (rawLoadU64 p) :=
  ⟨fun s _ _ h => (SvmStep.ok.inj h).2.symm ▸ .refl s⟩

theorem spMeta_loadU8 (p o : UInt64) : PresSpMeta (loadU8 p o) := spMeta_rawLoadU8 _
theorem spMeta_loadU16 (p o : UInt64) : PresSpMeta (loadU16 p o) :=
  ⟨fun s _ _ h => (SvmStep.ok.inj h).2.symm ▸ .refl s⟩
theorem spMeta_loadU32 (p o : UInt64) : PresSpMeta (loadU32 p o) :=
  ⟨fun s _ _ h => (SvmStep.ok.inj h).2.symm ▸ .refl s⟩
theorem spMeta_loadU64 (p o : UInt64) : PresSpMeta (loadU64 p o) := spMeta_rawLoadU64 _

theorem spMeta_storeU8 (p o : UInt64) (v : UInt8) : PresSpMeta (storeU8 p o v) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm ▸ ⟨rfl, rfl⟩⟩

theorem spMeta_storeU64 (p o v : UInt64) : PresSpMeta (storeU64 p o v) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm ▸ ⟨rfl, rfl⟩⟩

theorem spMeta_sysGetClock (p : Ptr) : PresSpMeta (sysGetClock p) :=
  ⟨fun s _ _ h => by
    unfold sysGetClock at h
    split at h
    · exact (SvmStep.ok.inj h).2.symm ▸ .refl s
    · split at h
      · cases h
      · exact (SvmStep.ok.inj h).2.symm ▸ ⟨rfl, rfl⟩⟩

open Lean Elab Tactic Meta in
/-- One step on a goal `PresSpMeta m`. A join point `have jp := k` is proved once and abstracted, other head `have`s
and beta redexes are reduced. Without `zeta`, `m = c args` is then closed by the lemma named `spMeta_c` (or
`spMeta_c_pub`) when one is in scope at the use site, else the head constant `c` is delta-unfolded. -/
elab "psm_head" z:(&"zeta")? : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  guard (t.isAppOfArity ``PresSpMeta 2)
  let m := t.appArg!.consumeMData
  if let .letE n (.forallE _ dom _ _) v b _ := m then
    let all (f : Expr) := withLocalDeclD `x dom fun x => do mkForallFVars #[x] (← mkAppM ``PresSpMeta #[f.beta #[x]])
    let body ← withLocalDeclD n (← inferType v) fun jp => do
      mkForallFVars #[jp] (← mkArrow (← all jp) (mkApp t.appFn! (b.instantiate1 jp)))
    let gs ← [← all v, body].mapM (mkFreshExprSyntheticOpaqueMVar ·)
    g.assign (mkApp2 gs[1]! v gs[0]!)
    return (← replaceMainGoal (gs.map (·.mvarId!)))
  if m.isLet || m.isHeadBetaTarget then
    let m' := if m.isLet then m.letBody!.instantiate1 m.letValue! else m.headBeta
    return (← replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! m')])
  let (none, .const (.str _ k) _) := (z, m.getAppFn) | throwError "psm_head: no step"
  for nm in [s!"spMeta_{k}", s!"spMeta_{k}_pub"] do
    if let (n, []) :: _ ← resolveGlobalName (Name.mkSimple nm) then
      if let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels n)) then
        return (← replaceMainGoal gs)
  let some m' ← unfoldDefinition? m | throwError "psm_head: no unfoldable head"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! m'.headBeta)]

/-- Proves `PresSpMeta m` structurally: binds, branches, induction hypotheses, then `psm_head` at the leaves. -/
macro "psm_auto" : tactic => `(tactic| repeat first
  | psm_head zeta
  | with_reducible apply PresSpMeta.bind
  | with_reducible refine PresSpMeta.ite (fun _ => ?_) (fun _ => ?_)
  | intro _
  | with_reducible apply PresSpMeta.pure
  | with_reducible apply PresSpMeta.solPure
  | with_reducible apply PresSpMeta.req
  | with_reducible apply PresSpMeta.fail
  | with_reducible assumption
  | with_reducible apply ‹∀ _, PresSpMeta _›
  | psm_head)

theorem spMeta_mulDiv64Ceil (a b d : UInt64) : PresSpMeta (Math.mulDiv64Ceil a b d) := by psm_auto

theorem spMeta_mulDiv64Sat (a b d : UInt64) : PresSpMeta (mulDiv64Sat a b d) := by psm_auto

theorem spMeta_mulDiv64CeilSat (a b d : UInt64) : PresSpMeta (mulDiv64CeilSat a b d) := by psm_auto

theorem spMeta_pubkeyEq (a b : Ptr) : PresSpMeta (pubkeyEq a b) := by psm_auto

theorem spMeta_nextCursor (cur : AccountView) : PresSpMeta (AccountView.nextCursor cur) := by psm_auto

theorem spMeta_zeroWordsLoop (base off nWords : UInt64) :
    PresSpMeta (zeroWordsLoop base off nWords) := by
  fun_induction zeroWordsLoop base off nWords
  all_goals psm_auto

theorem spMeta_findLegLoop (p mid idx : UInt64) : PresSpMeta (findLegLoop p mid idx) := by
  fun_induction findLegLoop p mid idx
  all_goals psm_auto

theorem spMeta_findMktInArrLoop (mktArr lpKey i count : UInt64) :
    PresSpMeta (findMktInArrLoop mktArr lpKey i count) := by
  fun_induction findMktInArrLoop mktArr lpKey i count
  all_goals psm_auto

theorem spMeta_findMktInTrailLoop (cur lpKey rem : UInt64) :
    PresSpMeta (findMktInTrailLoop cur lpKey rem) := by
  fun_induction findMktInTrailLoop cur lpKey rem
  all_goals psm_auto

theorem spMeta_getClockSlot : PresSpMeta Core.Kernels.getClockSlot := by psm_auto

theorem spMeta_effQtyCeil (a b c : UInt64) : PresSpMeta (effQtyCeil a b c) := by psm_auto

theorem spMeta_computeMarginReq (a b c : UInt64) : PresSpMeta (computeMarginReq a b c) := by psm_auto

theorem spMeta_computeMarginWithAdlFloor (a b c d e f : UInt64) :
    PresSpMeta (computeMarginWithAdlFloor a b c d e f) := by psm_auto

theorem spMeta_freeLegIfEmpty (p slot : UInt64) : PresSpMeta (freeLegIfEmpty p slot) := by psm_auto

theorem spMeta_addU64At (p o v : UInt64) : PresSpMeta (addU64At p o v) := by psm_auto

theorem spMeta_subU64At (p o v e : UInt64) : PresSpMeta (subU64At p o v e) := by psm_auto

theorem spMeta_requireKeyEq (a b err : UInt64) : PresSpMeta (requireKeyEq a b err) := by psm_auto

theorem spMeta_legCloseCap (a b c : UInt64) : PresSpMeta (legCloseCap a b c) := by psm_auto

end Percolator.Verify.AbstractOp23SettledSpMeta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledSpMeta."
