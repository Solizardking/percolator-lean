/-
  Percolator.Verify.PromiseCompanionFootprintsA
  Reusable, program-independent write-footprint kit for compiled companion programs (#176).
  PROVED here:
  * `Foot W k m`: every successful run of `m` preserves all memory at or above the caller's stack pointer outside
    `W` and spends at most `k` stack bytes, with compositional rules (`bind`, `ite`, pure actions, stores,
    `zeroWords`, `mulDiv64`) and the tactic `foot_go`, which analyses each `do` join point once.
  * `OwnData s input accs ixLen`: the data bytes of REAL non-duplicate serialized slots whose owner field equals
    the running program id in the pre-state `s`. `HandlerFoot room m` says a handler writes only there.
  * `HandlerFoot.kept` / `.txPreserves` / `.exec`: the lift through `commitTx`. A successful transaction of a
    program with a `HandlerFoot` leaves EVERY account owned by another program equal in the account database
    (owner, lamports, data, executable flag), and so does `executeChainTxnWithCpi` (a failed run reverts).
  NOT proved here: any CPI write window. `OwnData` has no CPI component, so a `HandlerFoot` can only hold for a
  program whose successful runs perform no state-changing CPI. Accounts absent before the transaction are not
  covered by `ForeignKept` (`commitTx` materializes absent writable keys).
-/
import LeanSVM.Verify.DispatchWaveAuto

namespace Percolator.Verify.PromiseCompanionFootprintsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DispatchWaveAuto

/-! ### Walls -/
/-- `x` lies in the first `n` bytes of the record at `b` (wrap-aware offset `(x - b).toNat`). -/
@[irreducible] def Rec (b : Ptr) (n : Nat) (x : Ptr) : Prop := (x - b).toNat < n
/-- `x` is a data byte of a real non-duplicate slot `k` of the serialized input whose owner field in `s` equals the
    program id serialized after the instruction data. Slots are indexed, so a forged header cannot qualify. -/
def OwnData (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (x : Ptr) : Prop :=
  ∃ k, ∃ hk : k < accs.length, (accs[k]'hk).isDup = false ∧
    readPubkey s (AccountView.ownerPtr (accPtr input accs k)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
    (x - AccountView.dataPtr (accPtr input accs k)).toNat <
      (s.readU64 (accPtr input accs k + ABI.accDataLenOffset)).toNat
/-- A write of `k` bytes at `m + c` stays inside the first `n` bytes of the record at `m`. -/
theorem off_rec {m c x : Ptr} {k n : Nat} (le : c.toNat + k ≤ n) (h : WSpan (m + c) k x) : Rec m n x := by
  have := m.toNat_lt
  simp only [WSpan, UInt64.toNat_add, UInt64.toNat_sub, Rec] at h ⊢
  omega
/-- Program-specific span rule for `rec_close`. A program leaf extends it with `macro_rules`. -/
syntax "rec_span" : tactic
macro_rules | `(tactic| rec_span) => `(tactic| fail "rec_span: no program span rule applies")
/-- Close `W x → Rec d n x` for a union `W` of written spans. -/
macro "rec_close" : tactic => `(tactic| (
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals first
    | rec_span
    | (with_reducible refine off_rec ?_
       first
         | decide
         | omega
         | (simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
            omega))
    | with_reducible exact id
    | exact False.elim))

/-! ### Structural footprints -/
/-- `m` writes only inside `W` (at or above the caller's stack pointer) and spends at most `k` stack bytes. -/
def Foot {α : Type} (W : Ptr → Prop) (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s r t, k ≤ s.stackSp.toNat → m s = .ok r t → SymFrame W s t ∧ StackStep s t k
namespace Foot
variable {α β : Type} {W : Ptr → Prop} {k k₁ k₂ : Nat}
theorem relax {m : SolanaM α} (h : Foot W k₁ m) (le : k₁ ≤ k) : Foot W k m := fun s r t hr e =>
  have ⟨f, st⟩ := h s r t (Nat.le_trans le hr) e
  ⟨f, Nat.le_trans (Nat.sub_le_sub_left le _) st.1, st.2⟩
theorem bind {m : SolanaM α} {f : α → SolanaM β} (h₁ : Foot W k₁ m) (h₂ : ∀ a, Foot W k₂ (f a)) :
    Foot W (k₁ + k₂) (m >>= f) := fun s r t hr e => by
  obtain ⟨a, s₁, e₁, e₂⟩ := (bind_ok_iff _ _ _ _ _).mp e
  have ⟨f₁, st₁⟩ := h₁ s a s₁ (by omega) e₁
  have ⟨f₂, st₂⟩ := h₂ a s₁ r t (by
    have := st₁.1
    omega) e₂
  exact ⟨f₁.trans_same f₂, st₁.trans st₂⟩
theorem ite {c : Prop} [Decidable c] {a b : SolanaM α} (h₁ : c → Foot W k₁ a) (h₂ : ¬ c → Foot W k₂ b) :
    Foot W (max k₁ k₂) (if c then a else b) := by
  split
  · exact (h₁ ‹_›).relax (Nat.le_max_left _ _)
  · exact (h₂ ‹_›).relax (Nat.le_max_right _ _)
theorem pureOp (m : SolanaM α) [SvmPeel.PureOp m] : Foot W 0 m := fun s r t _ e =>
  (SvmPeel.PureOp.pureM s r t e) ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩
theorem store8 {p o : UInt64} {v : UInt8} (sub : ∀ x, WSpan (p + o) 1 x → W x) : Foot W 0 (storeU8 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem store64 {p o v : UInt64} (sub : ∀ x, WSpan (p + o) 8 x → W x) : Foot W 0 (storeU64 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem zeroWords {b o n : UInt64} (sub : ∀ x, WSpan (b + o) (n.toNat * 8) x → W x) :
    Foot W 0 (CPI.zeroWords b o n) := fun s r t _ e => by
  svm_symexec e
  exact ⟨hframe.weaken sub, hstack⟩
theorem mulDiv {a b c : UInt64} : Foot W 8 (Math.mulDiv64 a b c) := fun s r t hr e => by
  svm_symexec e
  exact ⟨hframe.weaken fun _ => False.elim, hstack⟩
theorem mulDivCeil {a b c : UInt64} : Foot W 8 (Math.mulDiv64Ceil a b c) := fun s r t hr e => by
  svm_symexec e
  exact ⟨hframe.weaken fun _ => False.elim, hstack⟩
end Foot

open Lean Meta Elab Tactic in
/-- Peel a leading `have`/`let` of the program in a `Foot W k _` goal: a join point (a function into `SolanaM`) is
    analysed ONCE and becomes an opaque local with its footprint as a hypothesis. Any other binding is inlined.
    The continuation proof sits behind `id`, so instantiation does not substitute the join point into it. -/
elab "foot_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Foot 4 do throwError "foot_let: not a `Foot` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "foot_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let kj ← mkFreshExprMVar (mkConst ``Nat)
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``Foot #[tgt.getArg! 1, kj, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]
open Lean Elab Tactic in
/-- Close a join-point call `Foot W k (jp xs)` by the footprint hypothesis recorded for `jp`. -/
elab "foot_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``Foot 4 && jp.isFVar do throwError "foot_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``Foot 4 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "foot_call: no footprint hypothesis for this join point"
open Lean Elab Tactic in
/-- `apply` a `Foot` rule, leaving its stack budgets as metavariables for later unification. -/
elab "foot_rule " t:term : tactic => do
  evalTactic (← `(tactic| with_reducible apply $t))
  setGoals (← (← getGoals).filterM fun g => do return !(← g.getType).isConstOf ``Nat)
/-- Structural footprint analysis of a `Foot W ?k m` goal, with extra rules `rs` for the helpers `m` calls. -/
syntax "foot_go" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| foot_go) => `(tactic| foot_go [])
  | `(tactic| foot_go [$rs,*]) => `(tactic| repeat' first
      | with_reducible intro _
      | foot_let
      | foot_call
      | foot_rule Foot.bind
      | (foot_rule Foot.ite
         all_goals (
           intro hc
           try simp only [Bool.and_eq_true, decide_eq_true_eq] at hc))
      | (foot_rule Foot.store8
         intro x
         rec_close)
      | (foot_rule Foot.store64
         intro x
         rec_close)
      | (foot_rule Foot.zeroWords
         intro x
         rec_close)
      | with_reducible exact Foot.mulDiv
      | with_reducible exact Foot.mulDivCeil
      | with_reducible exact Foot.pureOp _
      $[| with_reducible exact $rs]*)

/-! ### Handler walls on a serialized input -/
variable {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
/-- A frame inside the first `m` data bytes of slot `k`, whose owner is the program and whose data length is at
    least `m`, is an `OwnData` frame. -/
theorem own_frame {W : Ptr → Prop} {n : UInt64} {k m : Nat} (fr : SymFrame W s t) (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false)
    (own : readPubkey s (AccountView.ownerPtr (accPtr input accs k)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (len : s.readU64 (accPtr input accs k + ABI.accDataLenOffset) = n) (le : m ≤ n.toNat)
    (sub : ∀ x, W x → Rec (AccountView.dataPtr (accPtr input accs k)) m x) :
    SymFrame (OwnData s input accs ixLen) s t :=
  fr.weaken fun x hx => ⟨k, hk, nd, own, by
    have := sub x hx
    simp only [len, Rec] at this ⊢
    omega⟩
/-- Slot 0 of a strictly parsed input is a real non-duplicate slot and `pid` is the program-id pointer. -/
def Slot0 (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (a0 pid : Ptr) : Prop :=
  ∃ hk : 0 < accs.length, a0 = accPtr input accs 0 ∧ pid = afterAccsPtr input accs + 8 + ixLen ∧
    (accs[0]'hk).isDup = false
theorem slot2 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict2 input e s = .ok (a0, a1, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, ep, nd, _⟩ := hv.parseStrict2_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot3 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict3 input e s = .ok (a0, a1, a2, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, ep, nd, _⟩ := hv.parseStrict3_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot4 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 a3 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict4 input e s = .ok (a0, a1, a2, a3, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, _, ep, nd, _⟩ := hv.parseStrict4_ok h
  ⟨by omega, e0, ep, nd⟩
/-- Close `SymFrame (OwnData ..) s t` after `svm_symexec`: all writes sit in the first `n` data bytes of slot 0,
    whose owner and data-length guards are in context. `p` is the `Slot0` fact of the handler's parse. -/
macro "own_done " n:num p:term : tactic => `(tactic| (
  obtain ⟨hk, e0, ep, nd⟩ := $p
  subst e0 ep
  first
    | exact (show _ = _ from by assumption) ▸ SymFrame.refl _ _
    | (refine own_frame (m := $n) (by assumption) hk nd (by assumption) (by assumption) (by decide) fun x => ?_
       rec_close)))
/-- `m` writes only program-owned data of real slots: on every valid serialized input with `room` stack bytes, a
    successful run preserves all memory at or above the stack pointer outside `OwnData`. -/
def HandlerFoot (room : Nat) (m : Ptr → SolanaM Unit) : Prop :=
  ∀ {input accs ixLen s t}, ValidSerializedInput s input accs ixLen → room ≤ s.stackSp.toNat →
    m input s = .ok () t → SymFrame (OwnData s input accs ixLen) s t
theorem getClockSlot_foot {r : UInt64} (hr : 40 ≤ s.stackSp.toNat) (h : getClockSlot s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getClockSlot at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega

/-! ### Lift through `commitTx` -/
/-- Every account that exists before the transaction and is owned by another program is unchanged. -/
def ForeignKept (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner ≠ progId → c'.accts k = some a
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}
/-- **Commit lift**: a successful transaction of a program with a `HandlerFoot` keeps every foreign account. -/
theorem HandlerFoot.kept (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ForeignKept progId c (commitTx c metas signers sPost) := fun k a hOld hOwn => by
  have fr := foot (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) hroom run
  refine commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost
    (fun k => (c.acctOrEmpty k).owner = progId) hB (fun x hx hnd => fr.mem x ?_) ?_ hOld
  · rintro (lt | ⟨j, hj, nd, own, hin⟩)
    · exact absurd lt (Nat.not_lt.mpr (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx))
    · have hj' : j < metas.length := by rwa [txAccSpecs_length] at hj
      obtain ⟨-, hi, -, -, ow, -, len, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj' nd
      have dp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, ow,
        serializeTx_progId_eq c metas signers ix progId hB] at own
      refine hnd j hj' nd own ?_
      have sz : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj').key).data.size).toNat ≤
          (c.acctOrEmpty (metas[j]'hj').key).data.size := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_le _ _
      rw [serializeTxWithCpi_readU64, len, UInt64.toNat_sub, dp] at hin
      have := x.toNat_lt
      simp only [inSlotFull, inSpanNat]
      omega
  · simp only [Chain.acctOrEmpty, hOld]
    exact hOwn
/-- The same as a `DispatchWaveAuto.TxPreserves` over every instruction of the program. -/
theorem HandlerFoot.txPreserves (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (progId : Pubkey) : TxPreserves progId (m ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  fun _ _ _ _ _ _ _ hB _ run => foot.kept hroom hB run
/-- **Chain step**: `executeChainTxnWithCpi` (commit on success, revert on failure) keeps every foreign account. -/
theorem HandlerFoot.exec (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId m metas signers ix hCpi) :=
  (foot.txPreserves hroom progId).exec (fun _ _ _ _ h _ => h) trivial hB hPol

end Percolator.Verify.PromiseCompanionFootprintsA
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprintsA."
