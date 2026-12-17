/-
  Percolator.Verify.PromiseCompanionFootprints
  Write footprints of compiled companion programs (#176): a program-independent kit, the two CPI-free matchers
  and the syscall-level CPI write wall.
  PROVED here:
  * Kit. `Foot W k m`: every successful run of `m` preserves all memory at or above the caller's stack pointer
    outside `W` and spends at most `k` stack bytes, with compositional rules (`bind`, `ite`, pure actions, stores,
    `pubkeyCopy`, `zeroWords`, `mulDiv64`) and the tactic `foot_go`, which analyses each `do` join point once.
    `OwnData s input accs ixLen`: the data bytes of REAL non-duplicate serialized slots whose owner field equals
    the running program id in the pre-state `s`. `HandlerFoot room m` says a handler writes only there.
    `HandlerFoot.kept` / `.txPreserves` / `.exec`: the lift through `commitTx`. A successful transaction of a
    program with a `HandlerFoot` leaves EVERY account owned by another program equal in the account database
    (owner, lamports, data, executable flag), and so does `executeChainTxnWithCpi` (a failed run reverts).
  * `LimitMatcher`, all six opcodes of the compiled dispatch (unknown opcodes never succeed):
    `limitMatcher_dispatch_foot` is `HandlerFoot 2048`, and `limitMatcher_foreign_kept` /
    `limitMatcher_exec_foreign_kept` lift it through `commitTx` and `executeChainTxnWithCpi`.
  * `OracleAmmMatcher`, all four opcodes (0 `InitOracleAmm`, 2 `OracleAmmQuote`, 3 `RequestAmmExit`,
    4 `CancelAmmExit`, any other opcode never succeeds): `oracleAmm_dispatch_foot`, and
    `oracleAmm_dispatch_foreign_kept` / `oracleAmm_exec_foreign_kept`. The lifts assume `AgaveTxBounds` (at most
    255 accounts, no wrap of an account stride or of the input buffer) and `CpiPolicyAgave progId hCpi`
    (`TxPreserves` requires the policy, `HandlerFoot.kept` does not use it).
    Both footprints ASSUME 2,048 bytes of stack room (`2048 ≤ s.stackSp.toNat`, discharged in the lifts) and claim
    nothing about bytes below the entry stack pointer. Neither matcher performs a CPI. The chain-level statements
    are about top-level transactions. For a run as a CPI callee only the `*_dispatch_foot` statements apply.
  * CPI write wall at the `sysInvokeSignedC` level, for an ARBITRARY `cpiHandler` (no policy hypothesis).
    `cpi_wall`: every byte a successful CPI changes lies in the window of an active, pointer-pinned,
    callee-writable account info: its lamports cell, or its owner field, data-length cells and data, the latter
    only when the info's owner field equals the callee key or the callee is linked. `cpi_wall_direct`: with no
    linked callee (`linkedCalleeProgs = []`), a changed byte lies in the lamports cell of a writable info, or in
    the window of a writable info owned by the CALLEE. This is a statement per changed BYTE, not per info.
    `cpi_keeps_meta`: a CPI keeps the stack pointer, slot-privilege table, original lengths and link table.
  NOT proved here: a CPI write window in `OwnData` (a `HandlerFoot` can only hold for a program whose successful
  runs perform no state-changing CPI). Accounts absent before the transaction (`commitTx` materializes absent
  writable keys). The lift of the CPI wall to serialized slots (pinned info to slot index, slot/window
  disjointness, info array on the stack), and that an info owned by another program has its owner, length and data
  cells disjoint from every other active info's window. ANY handler or dispatch statement of the seven
  CPI-bearing companions (`InsuranceModule`, `PercolatorVault`, `IncentivesModule`, `GovernanceModule`,
  `RewardModule`, `OracleAdapter`, `EwmaOracle`). `ForeignKept` is false for them: their CPIs change callee-owned
  accounts, and some init handlers write accounts that start system-owned.
-/
import LeanSVM.Verify.DispatchWaveAuto
import Percolator.LimitMatcher
import Percolator.Verify.TypedOracleAmmSpecs
import LeanSVM.Verify.CpiLoopSpecs
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.PromiseCompanionFootprints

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

/-! ## `LimitMatcher` -/

open Percolator.LimitMatcher

/-! ### Book spans -/
/-- A write of `k` bytes at offset `c` of order slot `i < 8` stays inside the 896-byte book record. -/
theorem ord_rec {d i c x : Ptr} {k : Nat} (hi : i < MAX_ORDERS) (le : c.toNat + k ≤ 80)
    (h : WSpan (orderPtrAt d i + c) k x) : Rec d 896 x := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have e : orderPtrAt d i + c = d + (BookOff.ordersBase + i * BookOff.orderStride + c) := by
    simp only [orderPtrAt, UInt64.add_assoc]
  have n : (BookOff.ordersBase + i * BookOff.orderStride + c).toNat = 256 + 80 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.ordersBase, BookOff.orderStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
macro_rules | `(tactic| rec_span) => `(tactic| (
  with_reducible refine ord_rec ?_ ?_
  · first
      | assumption
      | exact And.left (by assumption)
  · decide))

/-! ### Kernels: every write stays in the book record -/
theorem clearOrderSlot_Foot {d i : Ptr} (hi : i < MAX_ORDERS) : Foot (Rec d 896) 0 (clearOrderSlot d i) := by
  unfold clearOrderSlot
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem clearOrderSlot_foot {d i : Ptr} {s t : SvmState} (hi : i < MAX_ORDERS)
    (h : clearOrderSlot d i s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  clearOrderSlot_Foot hi s () t (Nat.zero_le _) h
theorem clearAll_Foot {d : Ptr} (i : UInt64) : Foot (Rec d 896) 0 (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.bind (clearOrderSlot_Foot hi) fun _ => ih
  | case2 i hi =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.pureOp _
theorem clearAll_foot {d i : Ptr} {s t : SvmState} (h : clearAllOrdersLoop d i s = .ok () t) :
    SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  clearAll_Foot i s () t (Nat.zero_le _) h
theorem computeTrig_Foot {W : Ptr → Prop} {b : Bool} {m d l sl : UInt64} :
    Foot W 8 (computeTriggerExecPrice b m d l sl) := by
  unfold computeTriggerExecPrice
  apply Foot.relax
  case h => foot_go
  case le => decide
/-- The fill kernel, analysed structurally (each join point once). -/
theorem tryFill_Foot {d o q i c : Ptr} (hi : i < MAX_ORDERS) (hq : q.toNat + 16 ≤ 896) :
    Foot (Rec d 896) 24 (tryFillOrderSlot d o q i c) := by
  unfold tryFillOrderSlot
  apply Foot.relax
  case h => foot_go [computeTrig_Foot]
  case le => decide
theorem scan_Foot {d o q c : Ptr} (hq : q.toNat + 16 ≤ 896) (i : UInt64) :
    Foot (Rec d 896) (24 * (8 - i.toNat)) (scanAndFillSlotLoop d o q c i) := by
  induction i using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [tryFill_Foot hi hq, ih]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, MAX_ORDERS] at lt ⊢
      omega
  | case2 i hi =>
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
theorem fillBatch_Foot {d p c k : Ptr} (hk : k ≤ MAX_LEGS) (i : UInt64) :
    Foot (Rec d 896) (192 * (k.toNat - i.toNat)) (fillBatchOffersLoop d p c i k) := by
  induction i using fillBatchOffersLoop.induct p k with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have le := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h =>
      foot_go [scan_Foot (by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.quotesBase, UInt64.toNat_ofNat]
        omega) 0, ih]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at lt ⊢
      omega
  | case2 i hi =>
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
theorem fillBatch_foot {d p c k : Ptr} {s t : SvmState} (hk : k ≤ MAX_LEGS) (hr : 1536 ≤ s.stackSp.toNat)
    (h : fillBatchOffersLoop d p c 0 k s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 1536 :=
  ((fillBatch_Foot hk 0).relax (by
    have := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this ⊢
    omega)) s () t hr h
/-- The `SysvarInstructions` caller check is read-only. -/
theorem checkCaller_foot {a b l p q : Ptr} {s t : SvmState}
    (h : checkCallerIsPercolatorTradeWithMatcher a b l p q s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 := by
  have foot : Foot (fun _ => False) 0 (checkCallerIsPercolatorTradeWithMatcher a b l p q) := by
    unfold checkCallerIsPercolatorTradeWithMatcher
    apply Foot.relax
    case h => foot_go
    case le => decide
  exact foot s () t (Nat.zero_le _) h

/-! ### Handlers: every write is program-owned data of a real slot -/
theorem initBook_foot : HandlerFoot 0 handleInitBook := by
  intro input accs ixLen s t hv _ h
  unfold handleInitBook at h
  svm_symexec +split h
  all_goals own_done 896 slot4 hv hparse
theorem placeOrder_foot : HandlerFoot 0 handlePlaceOrder := by
  intro input accs ixLen s t hv _ h
  unfold handlePlaceOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem fillOrders_foot : HandlerFoot 2048 handleFillOrders := by
  intro input accs ixLen s t hv hr h
  unfold handleFillOrders at h
  svm_symexec +split h using [checkCaller_foot, fillBatch_foot]
  all_goals own_done 896 slot3 hv hparse
theorem cancelOrder_foot : HandlerFoot 0 handleCancelOrder := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem cancelAll_foot : HandlerFoot 0 handleCancelAll := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelAll at h
  svm_symexec +split h using [clearAll_foot]
  all_goals own_done 896 slot2 hv hparse
theorem crankTrailing_foot : HandlerFoot 40 handleCrankTrailing := by
  intro input accs ixLen s t hv hr h
  unfold handleCrankTrailing at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 896 slot2 hv hparse

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `LimitMatcher.dispatch` (any opcode) writes only data of
    real slots owned by the matcher program itself. -/
theorem limitMatcher_dispatch_foot : HandlerFoot 2048 LimitMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold LimitMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact initBook_foot hv (Nat.zero_le _) h
  · exact placeOrder_foot hv (Nat.zero_le _) h
  · exact fillOrders_foot hv hr h
  · exact cancelOrder_foot hv (Nat.zero_le _) h
  · exact cancelAll_foot hv (Nat.zero_le _) h
  · exact crankTrailing_foot hv (by omega) h
/-- **Foreign-account preservation**: a successful `LimitMatcher` transaction commits every pre-existing account
    owned by another program unchanged (`c'.accts k = c.accts k`). -/
theorem limitMatcher_foreign_kept (progId : Pubkey) :
    TxPreserves progId (LimitMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  limitMatcher_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: any `LimitMatcher` transaction, successful or reverted, keeps every foreign account. -/
theorem limitMatcher_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId LimitMatcher.dispatch metas signers ix hCpi) :=
  limitMatcher_dispatch_foot.exec (by decide) hB hPol

/-! ## `OracleAmmMatcher` -/

open Percolator.OracleAdapter Percolator.OracleAmmMatcher

/-! ### More structural rules -/
theorem store16_Foot {W : Ptr → Prop} {p o : UInt64} {v : UInt16} (sub : ∀ x, WSpan (p + o) 2 x → W x) :
    Foot W 0 (storeU16 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem store32_Foot {W : Ptr → Prop} {p o : UInt64} {v : UInt32} (sub : ∀ x, WSpan (p + o) 4 x → W x) :
    Foot W 0 (storeU32 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem pkCopy_Foot {W : Ptr → Prop} {d q : Ptr} (sub : ∀ x, WSpan d 32 x → W x) : Foot W 0 (pubkeyCopy d q) :=
  fun _ _ _ _ e =>
  ⟨(SymFrame.of_pubkeyCopy e).weaken sub, PeelFrameAuto.pubkeyCopy_stackStep 0 e⟩

theorem clockTs_foot {r : UInt64 × UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : getClockSlotAndTs s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getClockSlotAndTs at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega

theorem sha_frame {v n o rc : UInt64} {s t : SvmState} (nw : o.toNat + 32 ≤ 2 ^ 64)
    (e : sysSha256 v n o s = .ok rc t) : SymFrame (WSpan o 32) s t ∧ StackStep s t 0 := by
  unfold sysSha256 at e
  split at e
  · cases e
  · cases e
    refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, StackStep.refl _ _⟩
    have len := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine SvmState.writeBytes_mem_outside s o _ x (len ▸ nw) ?_
    simp only [WSpan, not_or, len] at hx ⊢
    omega
theorem verify_foot {a : AccountView} {m : Ptr} {s t : SvmState} (hr : 144 ≤ s.stackSp.toNat)
    (h : verifyOracleAdapterPda a m s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 144 := by
  unfold verifyOracleAdapterPda at h
  svm_symexec +split h
  obtain ⟨rc, s', e₁, e₂⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have := s.stackSp.toNat_lt
  have ⟨f, st⟩ := sha_frame (o := buf + 112) (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega) e₁
  svm_symexec e₂
  subst hpost
  have st' := hstack.trans st
  refine ⟨(hframe.trans f).weaken_below fun x hx => Or.inl ?_, st'⟩
  have := x.toNat_lt
  revert hx
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals
    intro hx
    simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
    omega

theorem slot_rec {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8) (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) : Rec d 1856 x := by
  have e : d + AmmOff.slotsBase + i * AmmOff.slotStride + c = d + (AmmOff.slotsBase + i * AmmOff.slotStride + c) := by
    simp only [UInt64.add_assoc]
  have n : (AmmOff.slotsBase + i * AmmOff.slotStride + c).toNat = 384 + 184 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotsBase, AmmOff.slotStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
theorem mkt_rec {d i x : Ptr} (hi : i.toNat < 8) (h : WSpan (d + (AmmOff.allowedMarkets + i * 8)) 8 x) :
    Rec d 1856 x :=
  off_rec (by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.allowedMarkets, UInt64.toNat_ofNat]
    omega) h
macro_rules | `(tactic| rec_span) => `(tactic| first
  | (with_reducible refine slot_rec (by assumption) ?_
     decide)
  | with_reducible exact mkt_rec (by assumption))

section Kernels
variable {W : Ptr → Prop} {d : Ptr}
theorem ofPure {α : Type} {m : SolanaM α} (hp : PureM m) : Foot W 0 m := @Foot.pureOp _ _ m ⟨hp⟩
theorem rewards_Foot {a f e c : UInt64} : Foot (Rec d 1856) 8 (updateAmmRewardCounters d a f e c) := by
  unfold updateAmmRewardCounters
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem persist_Foot {i dc a v : UInt64} {sd : UInt8} (hi : i.toNat < 8) :
    Foot (Rec d 1856) 0 (persistAmmInvLegacy (d + AmmOff.slotsBase + i * AmmOff.slotStride) dc a v sd) := by
  unfold persistAmmInvLegacy
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem imCap_Foot {a b c e f g : UInt64} : Foot W 16 (requireAmmImEntryCap a b c e f g) := by
  unfold requireAmmImEntryCap
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem sumCorr_Foot {f : Ptr} {m n : UInt64} {g sd : UInt8} (i acc : UInt64) :
    Foot W 0 (sumCorrGroupMmSideLoop d f m n g sd i acc) := by
  induction i, acc using sumCorrGroupMmSideLoop.induct d f m n g sd
  case case3 i acc hi =>
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.pureOp _
  all_goals
    rename_i hi _ ih
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [ofPure (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), ih _]
    case le => decide
theorem noDup_Foot {m n : UInt64} (j : UInt64) : Foot W 0 (checkNoDupMarketLoop d m j n) := by
  induction j using checkNoDupMarketLoop.induct n with
  | case1 j hj ih =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [ih]
    case le => decide
  | case2 j hj =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    exact Foot.pureOp _
theorem feed_Foot {a : AccountView} {k o f : Ptr} {ft : UInt8} {pin st : Bool} {age sl ts : UInt64} :
    Foot W 0 (parseOracleFeed a k o f ft pin st age sl ts) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem ofStack {α : Type} {m : SolanaM α} {k : Nat} (h : ∀ {s r t}, k ≤ s.stackSp.toNat → m s = .ok r t →
    SymFrame (fun _ => False) s t ∧ StackStep s t k) : Foot W k m := fun _ _ _ hr e =>
  have ⟨f, st⟩ := h hr e
  ⟨f.weaken fun _ => False.elim, st⟩
theorem clock_Foot : Foot W 40 getClockSlotAndTs := ofStack clockTs_foot
theorem verify_Foot {a : AccountView} {m : Ptr} : Foot W 144 (verifyOracleAdapterPda a m) := ofStack verify_foot
theorem body_Foot {f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8}
    (hi : ms.toNat < 8) : Foot (Rec d 1856) 512
      (oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir) := by
  unfold oracleAmmQuoteBody requireAmmExitOpen
  apply Foot.relax
  case h =>
    foot_go [ofPure (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), clock_Foot, feed_Foot, imCap_Foot,
      store32_Foot (fun x => by rec_close), sumCorr_Foot _ _, rewards_Foot, persist_Foot hi]
  case le => decide
theorem seed_Foot {a p : AccountView} : Foot (Rec d 1856) 0 (seedAmmMinEquity d a p) := by
  unfold seedAmmMinEquity
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem initLoop_Foot {ix pk : Ptr} {n : UInt64} (hn : n.toNat ≤ 8) (a : AccountView) (i : UInt64) :
    Foot (Rec d 1856) (144 * (n.toNat - i.toNat)) (initAmmMarketsLoop d ix pk a i n) := by
  induction a, i using initAmmMarketsLoop.induct n with
  | case1 a i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have i8 : i.toNat < 8 := by omega
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h =>
      foot_go [ih _, verify_Foot, noDup_Foot _, store16_Foot (fun x => by rec_close),
        store32_Foot (fun x => by rec_close), pkCopy_Foot (fun x => by rec_close)]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.zero_add, Nat.max_self] at lt ⊢
      omega
  | case2 a i hi =>
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
end Kernels

theorem reqExit_foot : HandlerFoot 40 handleRequestAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleRequestAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem cancelExit_foot : HandlerFoot 40 handleCancelAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleCancelAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem findMkt_foot {d m i c r : UInt64} {s t : SvmState} (h : findAmmMarketSlotLoop d m i c s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 :=
  ofPure (TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c) s r t (Nat.zero_le _) h
theorem body_foot {d f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8} {s t : SvmState}
    (hi : ms < na) (hn : na ≥ 1 ∧ na ≤ MAX_LEGS) (hr : 512 ≤ s.stackSp.toNat)
    (h : oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir s =
      .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 512 :=
  body_Foot (by
    have := UInt64.lt_iff_toNat_lt.mp hi
    have := UInt64.le_iff_toNat_le.mp hn.2
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this
    omega) s () t hr h
theorem quote_foot : HandlerFoot 512 handleOracleAmmQuote := by
  intro input accs ixLen s t hv hr h
  unfold handleOracleAmmQuote at h
  svm_symexec +split h using [findMkt_foot, body_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem seed_foot {d : Ptr} {a p : AccountView} {s t : SvmState} (h : seedAmmMinEquity d a p s = .ok () t) :
    SymFrame (Rec d 1856) s t ∧ StackStep s t 0 :=
  seed_Foot s () t (Nat.zero_le _) h
theorem initLoop_foot {d ix pk : Ptr} {a : AccountView} {n : UInt64} {pa : UInt8} {s t : SvmState}
    (hn : (pa ≤ 1 ∧ n ≥ 1) ∧ n ≤ MAX_LEGS) (hr : 1152 ≤ s.stackSp.toNat)
    (h : initAmmMarketsLoop d ix pk a 0 n s = .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 1152 := by
  have le := UInt64.le_iff_toNat_le.mp hn.2
  simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
  exact ((initLoop_Foot le a 0).relax (by
    simp only [UInt64.toNat_ofNat]
    omega)) s () t hr h
/-- Slot 0 of an input parsed by `parseIxOnly`, once the handler checked the count and the non-duplicate marker. -/
theorem slotIx {input : Ptr} {accs : List SerializedAccSpec} {ixLen n : UInt64} {a0 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s s' : SvmState} (hv : ValidSerializedInput s input accs ixLen)
    (h : parseIxOnly input s = .ok (n, a0, ix, pid) s') (hn : n ≥ 6) (m0 : s.readU8 a0 = ABI.nonDupMarker) :
    Slot0 input accs ixLen a0 pid := by
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hk : 0 < accs.length := Nat.pos_of_ne_zero fun e => absurd (e ▸ hn) (by decide)
  exact ⟨hk, rfl, rfl, nonDup_of_marker_on_validInput hv hk m0⟩
theorem init_foot : HandlerFoot 2048 handleInitOracleAmm := by
  intro input accs ixLen s t hv hr h
  unfold handleInitOracleAmm ammPubkeyIsZero ammOptIxU64 at h
  svm_symexec +split h using [getClockSlot_foot, seed_foot, initLoop_foot]
  all_goals own_done 1856 slotIx hv hparse hreq.1 hreq_1.1.1

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `OracleAmmMatcher.dispatch` (any opcode) entered with at
    least 2,048 bytes of stack room changes, at or above the entry stack pointer, only data of real slots owned by
    the matcher program itself. Memory below the entry stack pointer is exempt. -/
theorem oracleAmm_dispatch_foot : HandlerFoot 2048 OracleAmmMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact init_foot hv hr h
  · exact quote_foot hv (by omega) h
  · exact reqExit_foot hv (by omega) h
  · exact cancelExit_foot hv (by omega) h
/-- **Foreign-account preservation**: under `AgaveTxBounds` and `CpiPolicyAgave` (both hypotheses of `TxPreserves`.
    `HandlerFoot.kept` needs only the first), a successful `OracleAmmMatcher` transaction commits every
    pre-existing account owned by another program unchanged. -/
theorem oracleAmm_dispatch_foreign_kept (progId : Pubkey) :
    TxPreserves progId (OracleAmmMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  oracleAmm_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: ASSUMING `AgaveTxBounds c metas signers ix` and `CpiPolicyAgave progId hCpi`, any
    `OracleAmmMatcher` transaction, successful or reverted, keeps every foreign account. -/
theorem oracleAmm_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId OracleAmmMatcher.dispatch metas signers ix hCpi) :=
  oracleAmm_dispatch_foot.exec (by decide) hB hPol

/-! ## CPI write wall -/


/-- `x` is a byte the CPI runtime may let the callee write back through `info`: the lamports cell of a writable
    info, or, only when the info's owner field equals the callee key (or the callee is linked), its owner field,
    both data-length cells and its data up to the capped new length. This is an UPPER bound on the runtime's
    writeback: it omits the guard that a foreign-owned info's lamports do not decrease, and when the callee
    shrinks the data it keeps the original writeback extent. -/
def InWindow (s : SvmState) (inv : CpiInvocation) (info : CpiAccountInfo) (x : Ptr) : Prop :=
  x - info.lamportsPtr < 8 ∨
    ((memEq32 s.mem info.ownerPtr inv.progKeyPtr = true ∨ cpiModeOf s inv = .committed) ∧
      (x - info.ownerPtr < 32 ∨ x - (info.infoPtr + 16) < 8 ∨ x - (info.lamportsPtr + 8) < 8 ∨
        x - info.dataPtr < cpiWritebackDataLen info.dataLen
          (memReadU64 (s.cpiHandler s.mem inv).2 (info.infoPtr + 16))))
theorem committed_of_beq {m : CpiWritebackMode} (h : (m == .committed) = true) : m = .committed := by
  cases m
  · cases h
  · rfl
/-- **CPI write wall**, for an ARBITRARY `cpiHandler`: every byte a successful `sysInvokeSignedC` changes lies in
    the window of an active, pointer-pinned, callee-writable account info. -/
theorem cpi_wall {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) {x : Ptr} (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧
      InWindow s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x := by
  have valid := sysInvokeSignedC_account_infos_valid ip ap al sp sl s t rc run
  have keep := (sysInvokeSignedC_preserves_non_writable ip ap al sp sl s t rc run).2 x
  cases hw : cpiAddrWritable s.mem (s.cpiHandler s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s)).2
      (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) x
      (cpiModeOf s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s)) with
  | false => exact absurd (keep hw) hx
  | true =>
    obtain ⟨info, hmem, hacc⟩ := List.any_eq_true.mp hw
    refine ⟨info, hmem, List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 info hmem, ?_⟩
    unfold cpiAccountWritable cpiWriteWindowOf at hacc
    cases hm : cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info with
    | false => simp [hm] at hacc
    | true =>
      refine ⟨rfl, ?_⟩
      simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      rcases hacc with ⟨-, lam⟩ | ⟨own, cells⟩
      · exact Or.inl lam
      · simp only [own.symm, ↓reduceIte] at cells
        exact Or.inr ⟨own.imp id committed_of_beq, by simpa only [or_assoc] using cells⟩

/-- A state with no linked callee (every top-level `serializeTxWithCpi` state) invokes in direct mode. -/
theorem direct_of_unlinked {s : SvmState} (h : s.linkedCalleeProgs = []) (inv : CpiInvocation) :
    cpiModeOf s inv = .direct := by
  simp only [cpiModeOf, h, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
/-- **Foreign-owner wall**: without a linked callee, every byte a CPI changes is the lamports cell of a writable
    info, or lies in the window of a writable info whose owner field equals the CALLEE key. The statement is per
    changed byte: that a GIVEN foreign-owned info keeps its owner, length and data cells additionally requires
    those cells to be disjoint from the window of every other active info (not proved here). -/
theorem cpi_wall_direct {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) (unlinked : s.linkedCalleeProgs = []) {x : Ptr}
    (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧ (x - info.lamportsPtr < 8 ∨
        (memEq32 s.mem info.ownerPtr (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s).progKeyPtr = true ∧
          InWindow s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x)) := by
  obtain ⟨info, hmem, pin, wr, lam | ⟨own | com, cells⟩⟩ := cpi_wall run hx
  · exact ⟨info, hmem, pin, wr, Or.inl lam⟩
  · exact ⟨info, hmem, pin, wr, Or.inr ⟨own, Or.inr ⟨Or.inl own, cells⟩⟩⟩
  · rw [direct_of_unlinked unlinked] at com
    cases com
/-- A CPI never changes the caller's stack pointer, slot-privilege table, original data lengths or link table. -/
theorem cpi_keeps_meta {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    t.stackSp = s.stackSp ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    iterate 6
      split at run
      · cases run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Verify.PromiseCompanionFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprints."
