import Percolator.Verify.AbstractAuthenticCorePoolCpi

/-!
`.committed`-mode linked Core transaction serializer (`serializeLinkedCoreTx`) and compositional
`VaultReplaySafe` replay combinators from marshaled CPI callee states (`cpiBaselineMem = some ...`)
to top-level `serializeTx` states (`cpiBaselineMem = none`).
-/
namespace Percolator.Verify.AbstractAuthenticCoreReplayPrims

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition

/-- Serialize a top-level module transaction with `coreId` registered in `linkedCalleeProgs`,
so Core CPIs execute in `.committed` writeback mode and atomically propagate both Core
accounting updates and nested SPL Token vault/user balance transfers. -/
def serializeLinkedCoreTx (coreId : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (modId : Pubkey) (hCpi : VerifyCpiHandler) : SvmState :=
  { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := [pubkeyToBytes coreId] }

theorem validSerializedInput_with_linked {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} {lp : List (List UInt8)}
    (hv : ValidSerializedInput s input accs ixLen) :
    ValidSerializedInput { s with linkedCalleeProgs := lp } input accs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

theorem serializeLinkedCoreTx_valid_input_of_bounds (coreId : Pubkey) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (modId : Pubkey)
    (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
  validSerializedInput_with_linked (serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds)

/-- Equivalence between a marshaled CPI callee state `s1` and a `serializeTx` state `s2`. -/
def CoreVaultStateEq (s1 s2 : SvmState) : Prop :=
  s1.mem = s2.mem ∧ s1.stackSp = s2.stackSp ∧ s1.callerProgramId = s2.callerProgramId ∧
  s1.callerSlotPrivileges = s2.callerSlotPrivileges ∧ s1.cpiHandler = s2.cpiHandler ∧
  s1.linkedCalleeProgs = s2.linkedCalleeProgs ∧ s1.txDataAllocated = s2.txDataAllocated ∧
  s2.cpiBaselineMem = none

/-- A `SolanaM` action that replays identically from `s1` to `s2` under `CoreVaultStateEq`. -/
structure VaultReplaySafe {α : Type} (m : SolanaM α) : Prop where
  replay : ∀ s1 s2 a t1, CoreVaultStateEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ CoreVaultStateEq t1 t2

/-- A step `fun s => .ok (r s) (w s)` replays when `r` and `w` respect `CoreVaultStateEq`. -/
private theorem vr_step {α : Type} (r : SvmState → α) (w : SvmState → SvmState)
    (h : ∀ s1 s2, CoreVaultStateEq s1 s2 → r s1 = r s2 ∧ CoreVaultStateEq (w s1) (w s2)) :
    VaultReplaySafe (fun s => .ok (r s) (w s)) :=
  ⟨fun s1 s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨_, (h s1 s2 hEq).1 ▸ rfl, (h s1 s2 hEq).2⟩⟩

theorem vr_pure {α : Type} (a : α) : VaultReplaySafe (pure a : SolanaM α) :=
  vr_step (fun _ => a) id fun _ _ h => ⟨rfl, h⟩

theorem vr_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : VaultReplaySafe m) (hf : ∀ a, VaultReplaySafe (f a)) : VaultReplaySafe (m >>= f) :=
  ⟨fun s1 s2 b t1 hEq hRun => by
    obtain ⟨a, mid1, h1, h2⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨mid2, h1', hEqM⟩ := hm.replay s1 s2 a mid1 hEq h1
    obtain ⟨t2, h2', hEqT⟩ := (hf a).replay mid1 mid2 b t1 hEqM h2
    exact ⟨t2, (bind_ok_iff ..).mpr ⟨a, mid2, h1', h2'⟩, hEqT⟩⟩

theorem vr_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : VaultReplaySafe a) (hb : VaultReplaySafe b) : VaultReplaySafe (if p then a else b) := by
  split
  all_goals assumption

theorem vr_require (c : Bool) (e : UInt64) : VaultReplaySafe (SolanaM.require c e) :=
  vr_ite _ (vr_pure _) ⟨fun _ _ _ _ _ h => nomatch h⟩

theorem vr_rawLoadU8 (p : Ptr) : VaultReplaySafe (rawLoadU8 p) :=
  vr_step _ id fun _ _ h => ⟨by simp only [SvmState.readU8, h.1], h⟩

theorem vr_loadU8 (p off : Ptr) : VaultReplaySafe (loadU8 p off) := vr_rawLoadU8 (p + off)

theorem vr_rawLoadU32 (p : Ptr) : VaultReplaySafe (rawLoadU32 p) :=
  vr_step _ id fun _ _ h => ⟨by simp only [SvmState.readU32, h.1], h⟩

theorem vr_loadU32 (p off : Ptr) : VaultReplaySafe (loadU32 p off) := vr_rawLoadU32 (p + off)

theorem vr_rawLoadU64 (p : Ptr) : VaultReplaySafe (rawLoadU64 p) :=
  vr_step _ id fun _ _ h => ⟨by simp only [SvmState.readU64, SvmState.readU32, h.1], h⟩

theorem vr_loadU64 (p off : Ptr) : VaultReplaySafe (loadU64 p off) := vr_rawLoadU64 (p + off)

theorem vr_storeU8 (p off : Ptr) (v : UInt8) : VaultReplaySafe (storeU8 p off v) :=
  vr_step _ _ fun _ _ h => ⟨rfl, by simp only [SvmState.writeU8, h.1], h.2⟩

theorem vr_storeU32 (p off : Ptr) (v : UInt32) : VaultReplaySafe (storeU32 p off v) :=
  vr_step _ _ fun _ _ h =>
    ⟨rfl, by simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, h.1], h.2⟩

theorem vr_storeU64 (p off : Ptr) (v : UInt64) : VaultReplaySafe (storeU64 p off v) :=
  vr_step _ _ fun _ _ h =>
    ⟨rfl, by simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, h.1], h.2⟩

theorem vr_stackAlloc (n : UInt64) : VaultReplaySafe (stackAlloc n) :=
  vr_step _ _ fun _ _ h => ⟨congrArg (· - _) h.2.1, h.1, congrArg (· - _) h.2.1, h.2.2⟩

theorem vr_sysInvokeSignedC (ix infos n seeds ns : UInt64) :
    VaultReplaySafe (sysInvokeSignedC ix infos n seeds ns) :=
  ⟨fun s1 s2 rc t1 hEq hRun => by
    obtain ⟨hMem, hSp, hPid, hPriv, hCpi, hLk, hAlloc, hBase2⟩ := hEq
    have hMode : cpiModeOf s1 = cpiModeOf s2 := funext fun inv => by simp only [cpiModeOf, hMem, hLk]
    unfold sysInvokeSignedC at hRun ⊢
    simp only [hMem, hPid, hAlloc, hPriv, hCpi, hMode] at hRun
    simp only [hBase2, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iterate 7
      split at hRun
      · cases hRun
      rename_i c
      try rw [ite_eq_right c]
    cases hRun
    exact ⟨_, rfl, rfl, hSp, rfl, rfl, rfl, hLk, rfl, rfl⟩⟩

/-- Structural `VaultReplaySafe` prover: closes the listed and primitive leaves, splits binds and `if`s. -/
macro "vr_auto" "[" ts:term,* "]" : tactic => `(tactic| with_reducible repeat' first
  $[| exact $ts]*
  | exact vr_pure _
  | exact vr_require _ _
  | exact vr_rawLoadU8 _
  | exact vr_rawLoadU64 _
  | exact vr_loadU8 _ _
  | exact vr_rawLoadU32 _
  | exact vr_loadU64 _ _
  | exact vr_storeU8 ..
  | exact vr_storeU32 ..
  | exact vr_storeU64 ..
  | exact vr_stackAlloc _
  | exact vr_sysInvokeSignedC ..
  | unfold pubkeyEq
  | refine vr_ite _ ?_ ?_
  | refine vr_bind ?_ fun _ => ?_)

theorem vr_pubkeyEq (p1 p2 : Ptr) : VaultReplaySafe (pubkeyEq p1 p2) := by
  vr_auto []

theorem vr_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) :
    VaultReplaySafe (CPI.writeMeta p a w sg) := by
  unfold CPI.writeMeta
  vr_auto []

theorem vr_writeInfo (p : Ptr) (a : AccountView) :
    VaultReplaySafe (CPI.writeAccountInfo p a) := by
  unfold CPI.writeAccountInfo AccountView.dataLen
  vr_auto []

theorem vr_execXfer (tok accs4 amt : UInt64) (dec : UInt8) (signPtr : Ptr) :
    VaultReplaySafe (SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signPtr) := by
  unfold SplTokenSpecs.mirrorExecTransferChecked CPI.writeInstruction CPI.writeMeta CPI.writeAccountInfo
    AccountView.dataLen
  vr_auto []

end Percolator.Verify.AbstractAuthenticCoreReplayPrims
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCoreReplayPrims."
