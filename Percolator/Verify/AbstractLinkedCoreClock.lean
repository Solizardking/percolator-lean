import Percolator.Verify.AbstractAuthenticCoreReplayPrims
import LeanSVM.Verify.Hygiene

/-!
Clock-carrying linked Core callee and its replay combinators (Issue #176).

`linkedCore` (`calleeLinkedProgramCpiHandler coreId Core.dispatch`) marshals the Core callee without the
caller's sysvars, so the callee reads slot 0. `linkedCoreClock coreId c` runs the same compiled
`Core.dispatch` on the marshaled callee state after installing the Clock and Rent of the chain state `c` the
transaction was serialized from (`withChainClock`). There is no free slot parameter: the callee's clock is
the caller's clock, which `serializeTx c` copies from `c`. `linkedCoreClock_eq_full` identifies it with the
lean-svm caller-aware handler `calleeLinkedCpiFullHandler` on any `serializeTx c` caller.

`ClockStateEq` adds the six sysvar fields to `CoreVaultStateEq`, and `ClockReplaySafe` is `VaultReplaySafe`
over it, so clock-reading Core handlers (`Kernels.getClockSlot`) replay from a marshaled callee state to
the top-level `serializeTx` state of the pre-CPI commit.
-/
namespace Percolator.Verify.AbstractLinkedCoreClock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Verify.AbstractAuthenticCoreReplayPrims

/-- Install the transaction sysvars (Clock and Rent) of the chain state `c` into `s`. -/
def withChainClock (c : Chain) (s : SvmState) : SvmState :=
  { s with
    slot := c.slot
    epochStartTimestamp := c.epochStartTimestamp
    epoch := c.epoch
    leaderScheduleEpoch := c.leaderScheduleEpoch
    unixTimestamp := c.unixTimestamp
    rent := c.rent }

/-- The compiled Core dispatcher run with the sysvars of the transaction's chain state. -/
def coreDispatchClock (c : Chain) : SvmProgram :=
  fun input s => Core.dispatch input (withChainClock c s)

/-- Linked Core callee whose Clock and Rent are those of the caller's transaction on `c`. -/
def linkedCoreClock (coreId : Pubkey) (c : Chain) : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler coreId (coreDispatchClock c) defaultCpiHandler

/-- `withChainClock c` is the lean-svm `mkCalleeState` of any caller serialized from `c`. -/
theorem withChainClock_eq_mkCalleeState (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (s : SvmState) :
    withChainClock c s = mkCalleeState (serializeTx c metas sg ix progId) s := rfl

/-- `linkedCoreClock` is the memory projection of the lean-svm caller-aware linked handler
    (`calleeLinkedCpiFullHandler`) for the plain compiled `Core.dispatch`, on any caller serialized from `c`. -/
theorem linkedCoreClock_eq_full (coreId : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    linkedCoreClock coreId c mem inv =
      (calleeLinkedCpiFullHandler coreId (calleeEntryOfProgram Core.dispatch)
        (serializeTx c metas sg ix progId) (fun m i => (defaultCpiHandler m i, none)) mem inv).1 := rfl

/-- Agreement of the six transaction sysvar fields. -/
def SameClock (s1 s2 : SvmState) : Prop :=
  s1.slot = s2.slot ∧ s1.epochStartTimestamp = s2.epochStartTimestamp ∧ s1.epoch = s2.epoch ∧
  s1.leaderScheduleEpoch = s2.leaderScheduleEpoch ∧ s1.unixTimestamp = s2.unixTimestamp ∧ s1.rent = s2.rent

theorem SameClock.rfl' (s : SvmState) : SameClock s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameClock.symm {s1 s2 : SvmState} (h : SameClock s1 s2) : SameClock s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem SameClock.trans {s1 s2 s3 : SvmState} (h : SameClock s1 s2) (g : SameClock s2 s3) : SameClock s1 s3 :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.1.trans g.2.2.2.1,
    h.2.2.2.2.1.trans g.2.2.2.2.1, h.2.2.2.2.2.trans g.2.2.2.2.2⟩

/-- `CoreVaultStateEq` together with equal transaction sysvars. -/
def ClockStateEq (s1 s2 : SvmState) : Prop := CoreVaultStateEq s1 s2 ∧ SameClock s1 s2

/-- A `SolanaM` action that replays identically from `s1` to `s2` under `ClockStateEq`. -/
structure ClockReplaySafe {α : Type} (m : SolanaM α) : Prop where
  replay : ∀ s1 s2 a t1, ClockStateEq s1 s2 → m s1 = .ok a t1 → ∃ t2, m s2 = .ok a t2 ∧ ClockStateEq t1 t2

/-- A successful run keeps the transaction sysvars. -/
def ClockKeep {α : Type} (m : SolanaM α) : Prop := ∀ s a t, m s = .ok a t → SameClock t s

theorem cr_of_vr {α : Type} {m : SolanaM α} (hv : VaultReplaySafe m) (hk : ClockKeep m) :
    ClockReplaySafe m :=
  ⟨fun s1 s2 a t1 hEq hRun => by
    obtain ⟨t2, h2, hE⟩ := hv.replay s1 s2 a t1 hEq.1 hRun
    exact ⟨t2, h2, hE, ((hk s1 a t1 hRun).trans hEq.2).trans (hk s2 a t2 h2).symm⟩⟩

theorem cr_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ClockReplaySafe m) (hf : ∀ a, ClockReplaySafe (f a)) : ClockReplaySafe (m >>= f) :=
  ⟨fun s1 s2 b t1 hEq hRun => by
    obtain ⟨a, mid1, h1, h2⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨mid2, h1', hEqM⟩ := hm.replay s1 s2 a mid1 hEq h1
    obtain ⟨t2, h2', hEqT⟩ := (hf a).replay mid1 mid2 b t1 hEqM h2
    exact ⟨t2, (bind_ok_iff ..).mpr ⟨a, mid2, h1', h2'⟩, hEqT⟩⟩

theorem cr_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : ClockReplaySafe a) (hb : ClockReplaySafe b) : ClockReplaySafe (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha
  · simpa only [hp, ↓reduceIte] using hb

theorem cr_pure {α : Type} (a : α) : ClockReplaySafe (pure a : SolanaM α) :=
  cr_of_vr (vr_pure a) fun s _ _ h => by
    cases h
    exact SameClock.rfl' s

theorem cr_require (c : Bool) (e : UInt64) : ClockReplaySafe (SolanaM.require c e) :=
  cr_of_vr (vr_require c e) fun s _ _ h => by
    unfold SolanaM.require at h
    cases c
    · cases h
    · cases h
      exact SameClock.rfl' s

theorem cr_rawLoadU8 (p : Ptr) : ClockReplaySafe (rawLoadU8 p) :=
  cr_of_vr (vr_rawLoadU8 p) fun s _ _ h => by
    cases h
    exact SameClock.rfl' s

theorem cr_loadU8 (p off : Ptr) : ClockReplaySafe (loadU8 p off) := cr_rawLoadU8 (p + off)

theorem cr_rawLoadU32 (p : Ptr) : ClockReplaySafe (rawLoadU32 p) :=
  cr_of_vr (vr_rawLoadU32 p) fun s _ _ h => by
    cases h
    exact SameClock.rfl' s

theorem cr_loadU32 (p off : Ptr) : ClockReplaySafe (loadU32 p off) := cr_rawLoadU32 (p + off)

theorem cr_rawLoadU64 (p : Ptr) : ClockReplaySafe (rawLoadU64 p) :=
  cr_of_vr (vr_rawLoadU64 p) fun s _ _ h => by
    cases h
    exact SameClock.rfl' s

theorem cr_loadU64 (p off : Ptr) : ClockReplaySafe (loadU64 p off) := cr_rawLoadU64 (p + off)

theorem cr_storeU8 (p off : Ptr) (v : UInt8) : ClockReplaySafe (storeU8 p off v) :=
  cr_of_vr (vr_storeU8 p off v) fun _ _ _ h => by
    unfold storeU8 rawStoreU8 at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cr_storeU32 (p off : Ptr) (v : UInt32) : ClockReplaySafe (storeU32 p off v) :=
  cr_of_vr (vr_storeU32 p off v) fun _ _ _ h => by
    unfold storeU32 rawStoreU32 at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cr_storeU64 (p off : Ptr) (v : UInt64) : ClockReplaySafe (storeU64 p off v) :=
  cr_of_vr (vr_storeU64 p off v) fun _ _ _ h => by
    unfold storeU64 rawStoreU64 at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cr_stackAlloc (n : UInt64) : ClockReplaySafe (stackAlloc n) :=
  cr_of_vr (vr_stackAlloc n) fun _ _ _ h => by
    unfold stackAlloc rawStackAlloc at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ck_sysInvokeSignedC (ix infos n seeds ns : UInt64) : ClockKeep (sysInvokeSignedC ix infos n seeds ns) := by
  intro s rc t h
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h
       exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | cases h

theorem cr_sysInvokeSignedC (ix infos n seeds ns : UInt64) :
    ClockReplaySafe (sysInvokeSignedC ix infos n seeds ns) :=
  cr_of_vr (vr_sysInvokeSignedC ix infos n seeds ns) (ck_sysInvokeSignedC ix infos n seeds ns)

/-- The Clock syscall replays under `ClockStateEq`: both states write the same five sysvar words. -/
theorem cr_sysGetClock (p : Ptr) : ClockReplaySafe (sysGetClock p) :=
  ⟨fun s1 s2 rc t1 hEq hRun => by
    obtain ⟨⟨hMem, hSp, hPid, hPriv, hCpi, hLk, hAlloc, hBase2⟩, hSl, hEs, hEp, hLe, hUt, hRe⟩ := hEq
    unfold sysGetClock at hRun ⊢
    by_cases c0 : (p == 0) = true
    · rw [ite_eq_left c0] at hRun ⊢
      cases hRun
      exact ⟨s2, rfl, ⟨hMem, hSp, hPid, hPriv, hCpi, hLk, hAlloc, hBase2⟩, hSl, hEs, hEp, hLe, hUt, hRe⟩
    · rw [ite_eq_right c0] at hRun ⊢
      by_cases c1 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = true
      · rw [ite_eq_left c1] at hRun
        cases hRun
      · rw [ite_eq_right c1] at hRun ⊢
        cases hRun
        refine ⟨_, rfl, ⟨?_, hSp, hPid, hPriv, hCpi, hLk, hAlloc, hBase2⟩, hSl, hEs, hEp, hLe, hUt, hRe⟩
        dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
        rw [hMem, hSl, hEs, hEp, hLe, hUt]⟩

theorem cr_getClockSlot : ClockReplaySafe Kernels.getClockSlot := by
  unfold Kernels.getClockSlot
  exact cr_bind (cr_stackAlloc _) fun _ => cr_bind (cr_sysGetClock _) fun _ =>
    cr_bind (cr_require ..) fun _ => cr_loadU64 ..

theorem cr_pubkeyEq (p1 p2 : Ptr) : ClockReplaySafe (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  exact cr_bind (cr_rawLoadU64 _) fun _ => cr_bind (cr_rawLoadU64 _) fun _ =>
    cr_ite _ (cr_pure _) (cr_bind (cr_rawLoadU64 _) fun _ => cr_bind (cr_rawLoadU64 _) fun _ =>
      cr_ite _ (cr_pure _) (cr_bind (cr_rawLoadU64 _) fun _ => cr_bind (cr_rawLoadU64 _) fun _ =>
        cr_ite _ (cr_pure _) (cr_bind (cr_rawLoadU64 _) fun _ => cr_bind (cr_rawLoadU64 _) fun _ =>
          cr_pure _)))

theorem cr_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) :
    ClockReplaySafe (CPI.writeMeta p a w sg) := by
  unfold CPI.writeMeta
  exact cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU8 ..) fun _ => cr_storeU8 ..

theorem cr_writeInfo (p : Ptr) (a : AccountView) :
    ClockReplaySafe (CPI.writeAccountInfo p a) := by
  unfold CPI.writeAccountInfo
  exact cr_bind (cr_rawLoadU64 _) fun _ => cr_bind (cr_rawLoadU8 _) fun _ =>
    cr_bind (cr_rawLoadU8 _) fun _ => cr_bind (cr_rawLoadU8 _) fun _ =>
    cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU64 ..) fun _ =>
    cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU64 ..) fun _ =>
    cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU64 ..) fun _ =>
    cr_bind (cr_storeU8 ..) fun _ => cr_bind (cr_storeU8 ..) fun _ => cr_storeU8 ..

theorem cr_execXfer (tok accs4 amt : UInt64) (dec : UInt8) (signPtr : Ptr) :
    ClockReplaySafe (SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signPtr) := by
  unfold SplTokenSpecs.mirrorExecTransferChecked CPI.writeInstruction
  exact cr_bind (cr_loadU64 ..) fun _ => cr_bind (cr_loadU64 ..) fun _ =>
    cr_bind (cr_loadU64 ..) fun _ => cr_bind (cr_loadU64 ..) fun _ =>
    cr_bind (cr_stackAlloc _) fun _ => cr_bind (cr_storeU8 ..) fun _ =>
    cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU8 ..) fun _ =>
    cr_bind (cr_writeMeta ..) fun _ => cr_bind (cr_writeMeta ..) fun _ =>
    cr_bind (cr_writeMeta ..) fun _ => cr_bind (cr_writeMeta ..) fun _ =>
    cr_bind (cr_writeInfo ..) fun _ => cr_bind (cr_writeInfo ..) fun _ =>
    cr_bind (cr_writeInfo ..) fun _ => cr_bind (cr_writeInfo ..) fun _ =>
    cr_bind (cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU64 ..) fun _ =>
      cr_bind (cr_storeU64 ..) fun _ => cr_bind (cr_storeU64 ..) fun _ => cr_storeU64 ..) fun _ =>
    cr_bind (cr_sysInvokeSignedC ..) fun _ => cr_require ..

/-- The marshaled callee state with the caller's sysvars installed is `ClockStateEq` to the top-level
    `serializeTx` state of any commit of `c` (a commit keeps the chain's Clock and Rent). -/
theorem clockStateEq_callee {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {sMid cs : SvmState}
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {cpiIx : ByteArray} {coreId : Pubkey}
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId)) :
    ClockStateEq (withChainClock c cs) (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) :=
  ⟨hEq, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A clock-reading Core run on the clock-carrying callee state replays on the top-level state. -/
theorem clock_replay {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {sMid cs cs' : SvmState}
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {cpiIx : ByteArray} {coreId : Pubkey}
    {m : SolanaM Unit} (hm : ClockReplaySafe m)
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId))
    (hRun : m (withChainClock c cs) = .ok () cs') :
    ∃ t, m (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) = .ok () t ∧
      cs'.mem = t.mem :=
  let ⟨t, h, hE⟩ := hm.replay _ _ _ _ (clockStateEq_callee hEq) hRun
  ⟨t, h, hE.1.1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCoreClock."
end Percolator.Verify.AbstractLinkedCoreClock
