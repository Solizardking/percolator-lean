import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardLinkedDefs

/-!
Bidirectional handler-stripping equivalence (`setLink`, `mapLink`, `Agnostic`,
`sysInvokeSignedC_link_eq`): whenever a CPI targets a program `≠ coreProgId`, execution under
`rewardLinkedCpi coreProgId` with `linkedCalleeProgs = [pubkeyToBytes coreProgId]` matches
`defaultCpiHandler` with `[]`.
-/
namespace Percolator.Verify.TypedRewardLinkedStrip

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs

/-- Rewrite `cpiHandler` and `linkedCalleeProgs` on a `SvmState`. -/
def setLink (h : VerifyCpiHandler) (l : List (List UInt8)) (s : SvmState) : SvmState :=
  { s with cpiHandler := h, linkedCalleeProgs := l }

/-- Lift `setLink` over `SvmStep`. -/
def mapLink {α : Type} (h : VerifyCpiHandler) (l : List (List UInt8)) : SvmStep α → SvmStep α
  | .ok a s => .ok a (setLink h l s)
  | .err e s => .err e (setLink h l s)

/-- Add `coreProgId` CalleeLink configuration to an unlinked state. -/
abbrev addLink (coreProgId : Pubkey) (s : SvmState) : SvmState :=
  setLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] s

theorem addLink_serialize (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c : AccountDb) :
    addLink coreProgId (tx.serialize L c) = serializeLinked tx L coreProgId c := rfl

theorem setLink_unlinked (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) :
    (tx.serialize L c).cpiHandler = defaultCpiHandler ∧
    (tx.serialize L c).linkedCalleeProgs = [] := by
  refine ⟨rfl, ?_⟩
  unfold RewardDbTxn.serialize serializeTxWithCpi serializeTx
  rfl

theorem commitTx_setLink (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (h : VerifyCpiHandler) (l : List (List UInt8)) (u : SvmState) :
    commitTx c metas signers (setLink h l u) = commitTx c metas signers u := by
  have hGo : ∀ (specs : List SerializedAccSpec) (idx : Nat) (ms : List TxAccMeta)
      (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      commitAcctsGo metas specs (setLink h l u) idx ms ss acc =
        commitAcctsGo metas specs u idx ms ss acc := by
    intro specs idx ms
    induction ms generalizing idx with
    | nil =>
      intro ss acc
      cases ss
      · rfl
      · rfl
    | cons m ms' ih =>
      intro ss acc
      cases ss with
      | nil => rfl
      | cons sp ss' =>
        unfold commitAcctsGo
        exact ih (idx + 1) ss' _
  unfold commitTx
  dsimp only
  congr 1
  exact hGo _ 0 metas _ c.accts

theorem mapLink_ok_iff {α : Type} {h : VerifyCpiHandler} {l : List (List UInt8)}
    {r : SvmStep α} {a : α} {t : SvmState} :
    mapLink h l r = .ok a t ↔ ∃ t0, r = .ok a t0 ∧ t = setLink h l t0 := by
  cases r with
  | ok a0 s0 =>
    simp only [mapLink, SvmStep.ok.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨s0, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨t0, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  | err e0 s0 =>
    simp only [mapLink, reduceCtorEq, false_iff, not_exists, not_and]
    intro _ h1
    cases h1

/-- A `SolanaM` action that neither reads nor modifies `cpiHandler` or `linkedCalleeProgs`. -/
def Agnostic {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (h : VerifyCpiHandler) (l : List (List UInt8)),
    m (setLink h l s) = mapLink h l (m s)

theorem agnostic_pure {α : Type} (a : α) : Agnostic (pure a) := fun _ _ _ => rfl

theorem agnostic_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Agnostic m) (hf : ∀ a, Agnostic (f a)) : Agnostic (m >>= f) := by
  intro s h l
  change (match m (setLink h l s) with | .ok a s' => f a s' | .err e s' => .err e s') =
    mapLink h l (match m s with | .ok a s' => f a s' | .err e s' => .err e s')
  rw [hm s h l]
  cases m s with
  | ok a t => exact hf a t h l
  | err e t => rfl

theorem agnostic_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : Agnostic a) (hb : Agnostic b) : Agnostic (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem agnostic_require (c : Bool) (err : UInt64) : Agnostic (SolanaM.require c err) := by
  intro s h l
  unfold SolanaM.require
  cases c
  · rfl
  · rfl

theorem writeU32_setLink (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (p : Ptr) (v : UInt32) :
    (setLink h l s).writeU32 p v = setLink h l (s.writeU32 p v) := rfl

theorem writeU64_setLink (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (p : Ptr) (v : UInt64) :
    (setLink h l s).writeU64 p v = setLink h l (s.writeU64 p v) := by
  unfold SvmState.writeU64
  rw [writeU32_setLink, writeU32_setLink]

theorem agnostic_rawLoadU8 (p : Ptr) : Agnostic (rawLoadU8 p) := fun _ _ _ => rfl
theorem agnostic_rawLoadU32 (p : Ptr) : Agnostic (rawLoadU32 p) := fun _ _ _ => rfl
theorem agnostic_rawLoadU64 (p : Ptr) : Agnostic (rawLoadU64 p) := fun _ _ _ => rfl
theorem agnostic_rawStoreU8 (p : Ptr) (v : UInt8) : Agnostic (rawStoreU8 p v) := fun _ _ _ => rfl
theorem agnostic_rawStoreU32 (p : Ptr) (v : UInt32) : Agnostic (rawStoreU32 p v) := fun _ _ _ => rfl
theorem agnostic_rawStoreU64 (p : Ptr) (v : UInt64) : Agnostic (rawStoreU64 p v) := by
  intro s h l
  unfold rawStoreU64
  rw [writeU64_setLink]
  rfl
theorem agnostic_loadU8 (p o : Ptr) : Agnostic (loadU8 p o) := agnostic_rawLoadU8 _
theorem agnostic_loadU32 (p o : Ptr) : Agnostic (loadU32 p o) := agnostic_rawLoadU32 _
theorem agnostic_loadU64 (p o : Ptr) : Agnostic (loadU64 p o) := agnostic_rawLoadU64 _
theorem agnostic_storeU8 (p o : Ptr) (v : UInt8) : Agnostic (storeU8 p o v) := agnostic_rawStoreU8 _ _
theorem agnostic_storeU32 (p o : Ptr) (v : UInt32) : Agnostic (storeU32 p o v) := agnostic_rawStoreU32 _ _
theorem agnostic_storeU64 (p o : Ptr) (v : UInt64) : Agnostic (storeU64 p o v) := agnostic_rawStoreU64 _ _
theorem agnostic_stackAlloc (n : UInt64) : Agnostic (stackAlloc n) := fun _ _ _ => rfl
theorem agnostic_log64 (a b c d e : UInt64) : Agnostic (log64 a b c d e) := fun _ _ _ => rfl
theorem agnostic_isSigner (v : AccountView) : Agnostic (AccountView.isSigner v) := fun _ _ _ => rfl
theorem agnostic_isWritable (v : AccountView) : Agnostic (AccountView.isWritable v) := fun _ _ _ => rfl
theorem agnostic_lamports (v : AccountView) : Agnostic (AccountView.lamports v) := fun _ _ _ => rfl
theorem agnostic_setLamports (v : AccountView) (n : UInt64) :
    Agnostic (AccountView.setLamports v n) := agnostic_rawStoreU64 _ _
theorem agnostic_dataLen (v : AccountView) : Agnostic (AccountView.dataLen v) := fun _ _ _ => rfl
theorem agnostic_nextCursor (v : AccountView) : Agnostic (AccountView.nextCursor v) := by
  unfold AccountView.nextCursor
  exact agnostic_bind (agnostic_rawLoadU8 _) fun _ =>
    agnostic_ite _ (agnostic_bind (agnostic_rawLoadU64 _) fun _ => agnostic_pure _) (agnostic_pure _)
theorem agnostic_requireNonDup (v : AccountView) : Agnostic (RewardModule.requireNonDup v) :=
  agnostic_bind (agnostic_rawLoadU8 _) fun _ => agnostic_require _ _
theorem agnostic_pubkeyEq (a b : Ptr) : Agnostic (pubkeyEq a b) := by
  unfold pubkeyEq
  exact agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_ite _ (agnostic_pure _) (agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
      agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
      agnostic_ite _ (agnostic_pure _) (agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
        agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
        agnostic_ite _ (agnostic_pure _) (agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
          agnostic_bind (agnostic_rawLoadU64 _) fun _ => agnostic_pure _)))
theorem agnostic_pubkeyCopy (a b : Ptr) : Agnostic (pubkeyCopy a b) := by
  unfold pubkeyCopy
  exact agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_bind (agnostic_rawStoreU64 _ _) fun _ =>
    agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_bind (agnostic_rawStoreU64 _ _) fun _ =>
    agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_bind (agnostic_rawStoreU64 _ _) fun _ =>
    agnostic_bind (agnostic_rawLoadU64 _) fun _ =>
    agnostic_rawStoreU64 _ _
theorem agnostic_checkedAdd64 (a b : UInt64) : Agnostic (checkedAdd64 a b) := by
  unfold checkedAdd64
  exact agnostic_bind (agnostic_require _ _) fun _ => agnostic_pure _
theorem agnostic_checkedSub64 (a b e : UInt64) : Agnostic (checkedSub64 a b e) := by
  unfold checkedSub64
  exact agnostic_bind (agnostic_require _ _) fun _ => agnostic_pure _
theorem agnostic_requireKeyEq (a b e : Ptr) : Agnostic (requireKeyEq a b e) :=
  agnostic_bind (agnostic_pubkeyEq a b) fun _ => agnostic_require _ _
theorem agnostic_getSlot : Agnostic getSlot := by
  unfold getSlot
  refine agnostic_bind (agnostic_stackAlloc _) fun _ => agnostic_bind ?_ fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ => agnostic_loadU64 _ _
  intro s h l
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [writeU64_setLink, writeU64_setLink, writeU64_setLink, writeU64_setLink, writeU64_setLink]
      rfl

/-- Core bidirectional `sysInvokeSignedC` equivalence whenever the invoked program is `≠ coreProgId`. -/
theorem sysInvokeSignedC_link_eq {coreProgId : Pubkey} {s : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hNe : readPubkey s (s.readU64 ixPtr) ≠ coreProgId) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s) := by
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  have hProgPtr : inv.progKeyPtr = s.readU64 ixPtr := rfl
  have hNotCore : ¬ isProgInv coreProgId s.mem inv := by
    intro hIs
    apply hNe
    unfold readPubkey isProgInv at *
    rw [hProgPtr] at hIs
    cases coreProgId
    simp only [Pubkey.mk.injEq]
    exact hIs
  have hCpiEq : rewardLinkedCpi coreProgId s.mem inv = defaultCpiHandler s.mem inv := by
    unfold rewardLinkedCpi calleeLinkedProgramCpiHandler
    exact calleeLinkedCpiHandler_fallback coreProgId _ defaultCpiHandler s.mem inv hNotCore
  have hBytesNe : memReadBytes s.mem inv.progKeyPtr 32 ≠ pubkeyToBytes coreProgId := by
    intro hEq
    rw [hProgPtr, memReadBytes_32_eq_pubkeyToBytes s (s.readU64 ixPtr)] at hEq
    exact hNe (pubkeyToBytes_injective hEq)
  have hModeEq :
      cpiModeOf { s with
        cpiHandler := rewardLinkedCpi coreProgId,
        linkedCalleeProgs := [pubkeyToBytes coreProgId] } inv = cpiModeOf s inv := by
    unfold cpiModeOf
    rw [hNil]
    have hBeq : (memReadBytes s.mem inv.progKeyPtr 32 == pubkeyToBytes coreProgId) = false :=
      beq_false_of_ne hBytesNe
    have hCont : ([pubkeyToBytes coreProgId]).contains
        (memReadBytes s.mem inv.progKeyPtr 32) = false := by
      change (match (memReadBytes s.mem inv.progKeyPtr 32 == pubkeyToBytes coreProgId) with
        | true => true | false => false) = false
      rw [hBeq]
    change (if ([pubkeyToBytes coreProgId]).contains (memReadBytes s.mem inv.progKeyPtr 32)
      then CpiWritebackMode.committed else CpiWritebackMode.direct) = CpiWritebackMode.direct
    rw [hCont]
    rfl
  have hPairEq : rewardLinkedCpi coreProgId s.mem inv = s.cpiHandler s.mem inv := by
    rw [hDef, hCpiEq]
  have hMapIte : ∀ (p : Prop) [Decidable p] (a b : SvmStep UInt64),
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (if p then a else b) =
        if p then mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] a
        else mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] b := by
    intro p _ a b
    by_cases hp : p
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  dsimp only [inv] at hPairEq hModeEq
  change sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      { s with
        cpiHandler := rewardLinkedCpi coreProgId,
        linkedCalleeProgs := [pubkeyToBytes coreProgId] } =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s)
  unfold sysInvokeSignedC
  dsimp only
  simp only [hMapIte]
  simp only [hPairEq, hModeEq, mapLink, setLink]

end Percolator.Verify.TypedRewardLinkedStrip

#print axioms Percolator.Verify.TypedRewardLinkedStrip.sysInvokeSignedC_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedStrip."
