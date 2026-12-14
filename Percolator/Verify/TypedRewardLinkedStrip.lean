import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardLinkedDefs
import LeanSVM.Verify.LinkedCpiAuto

/-!
Bidirectional handler-stripping equivalence (`setLink`, `mapLink`, `Agnostic`,
`sysInvokeSignedC_link_eq`) backed by `LeanSVM.Verify.LinkedCpiAuto`.
-/
namespace Percolator.Verify.TypedRewardLinkedStrip

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs

/-- Rewrite `cpiHandler` and `linkedCalleeProgs` on a `SvmState`. -/
def setLink (h : VerifyCpiHandler) (l : List (List UInt8)) (s : SvmState) : SvmState :=
  swapCpi h l s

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
    (tx.serialize L c).linkedCalleeProgs = [] :=
  ⟨rfl, rfl⟩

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
      cases ss with
      | nil => rfl
      | cons _ _ => rfl
    | cons _ _ ih =>
      intro ss acc
      cases ss with
      | nil => rfl
      | cons _ ss' => exact ih (idx + 1) ss' _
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
  | err _ _ =>
    simp only [mapLink, reduceCtorEq, false_iff, not_exists, not_and]
    intro _ h1
    cases h1

/-- A `SolanaM` action that neither reads nor modifies `cpiHandler` or `linkedCalleeProgs`. -/
def Agnostic {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (h : VerifyCpiHandler) (l : List (List UInt8)),
    m (setLink h l s) = mapLink h l (m s)

/-- Bridge from `LeanSVM.Verify.LinkedCpiAuto.SwapCpiFree` to `Agnostic`. -/
theorem agnostic_of_swapCpiFree {α : Type} {m : SolanaM α} (hm : SwapCpiFree m) : Agnostic m := by
  intro s h l
  have h1 := hm h l s
  cases hms : m s with
  | ok a t =>
    rw [hms] at h1
    exact h1
  | err e t =>
    rw [hms] at h1
    exact h1

/-- Bridge from `Agnostic` to `LeanSVM.Verify.LinkedCpiAuto.SwapCpiFree`. -/
theorem swapCpiFree_of_agnostic {α : Type} {m : SolanaM α} (hm : Agnostic m) : SwapCpiFree m := by
  intro h l s
  have h1 := hm s h l
  cases hms : m s with
  | ok a t =>
    rw [hms] at h1
    exact h1
  | err e t =>
    rw [hms] at h1
    exact h1

theorem agnostic_pure {α : Type} (a : α) : Agnostic (pure a) := fun _ _ _ => rfl

theorem agnostic_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Agnostic m) (hf : ∀ a, Agnostic (f a)) : Agnostic (m >>= f) :=
  agnostic_of_swapCpiFree
    (SwapCpiFree.bind (swapCpiFree_of_agnostic hm) (fun a => swapCpiFree_of_agnostic (hf a)))

theorem agnostic_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : Agnostic a) (hb : Agnostic b) : Agnostic (if p then a else b) :=
  agnostic_of_swapCpiFree
    (SwapCpiFree.ite p (fun _ => swapCpiFree_of_agnostic ha) (fun _ => swapCpiFree_of_agnostic hb))

theorem agnostic_require (c : Bool) (err : UInt64) : Agnostic (SolanaM.require c err) :=
  agnostic_of_swapCpiFree (SwapCpiFree.require c err)

theorem writeU32_setLink (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (p : Ptr) (v : UInt32) :
    (setLink h l s).writeU32 p v = setLink h l (s.writeU32 p v) := rfl

theorem writeU64_setLink (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (p : Ptr) (v : UInt64) :
    (setLink h l s).writeU64 p v = setLink h l (s.writeU64 p v) := rfl

theorem agnostic_rawLoadU8 (p : Ptr) : Agnostic (rawLoadU8 p) := fun _ _ _ => rfl
theorem agnostic_rawLoadU32 (p : Ptr) : Agnostic (rawLoadU32 p) := fun _ _ _ => rfl
theorem agnostic_rawLoadU64 (p : Ptr) : Agnostic (rawLoadU64 p) := fun _ _ _ => rfl
theorem agnostic_rawStoreU8 (p : Ptr) (v : UInt8) : Agnostic (rawStoreU8 p v) := fun _ _ _ => rfl
theorem agnostic_rawStoreU32 (p : Ptr) (v : UInt32) : Agnostic (rawStoreU32 p v) := fun _ _ _ => rfl
theorem agnostic_rawStoreU64 (p : Ptr) (v : UInt64) : Agnostic (rawStoreU64 p v) :=
  agnostic_of_swapCpiFree (SwapCpiFree.rawStoreU64 p v)
theorem agnostic_loadU8 (p o : Ptr) : Agnostic (loadU8 p o) := fun _ _ _ => rfl
theorem agnostic_loadU32 (p o : Ptr) : Agnostic (loadU32 p o) := fun _ _ _ => rfl
theorem agnostic_loadU64 (p o : Ptr) : Agnostic (loadU64 p o) := fun _ _ _ => rfl
theorem agnostic_storeU8 (p o : Ptr) (v : UInt8) : Agnostic (storeU8 p o v) := fun _ _ _ => rfl
theorem agnostic_storeU32 (p o : Ptr) (v : UInt32) : Agnostic (storeU32 p o v) := fun _ _ _ => rfl
theorem agnostic_storeU64 (p o : Ptr) (v : UInt64) : Agnostic (storeU64 p o v) :=
  agnostic_of_swapCpiFree (SwapCpiFree.storeU64 p o v)
theorem agnostic_stackAlloc (n : UInt64) : Agnostic (stackAlloc n) := fun _ _ _ => rfl
theorem agnostic_log64 (a b c d e : UInt64) : Agnostic (log64 a b c d e) := fun _ _ _ => rfl
theorem agnostic_isSigner (v : AccountView) : Agnostic (AccountView.isSigner v) := fun _ _ _ => rfl
theorem agnostic_isWritable (v : AccountView) : Agnostic (AccountView.isWritable v) := fun _ _ _ => rfl
theorem agnostic_lamports (v : AccountView) : Agnostic (AccountView.lamports v) := fun _ _ _ => rfl
theorem agnostic_setLamports (v : AccountView) (n : UInt64) :
    Agnostic (AccountView.setLamports v n) :=
  agnostic_storeU64 v ABI.accLamportsOffset n
theorem agnostic_dataLen (v : AccountView) : Agnostic (AccountView.dataLen v) := fun _ _ _ => rfl
theorem agnostic_nextCursor (v : AccountView) : Agnostic (AccountView.nextCursor v) :=
  agnostic_of_swapCpiFree (SwapCpiFree.nextCursor v)
theorem agnostic_requireNonDup (v : AccountView) : Agnostic (RewardModule.requireNonDup v) :=
  agnostic_of_swapCpiFree (SwapCpiFree.requireNonDup v PErr.aliasedAccounts)
theorem agnostic_pubkeyEq (a b : Ptr) : Agnostic (pubkeyEq a b) :=
  agnostic_of_swapCpiFree (SwapCpiFree.pubkeyEq a b)
theorem agnostic_pubkeyCopy (a b : Ptr) : Agnostic (pubkeyCopy a b) :=
  agnostic_of_swapCpiFree (SwapCpiFree.pubkeyCopy a b)
theorem agnostic_checkedAdd64 (a b : UInt64) : Agnostic (checkedAdd64 a b) :=
  agnostic_of_swapCpiFree (SwapCpiFree.checkedAdd64 a b)
theorem agnostic_checkedSub64 (a b e : UInt64) : Agnostic (checkedSub64 a b e) :=
  agnostic_of_swapCpiFree (SwapCpiFree.checkedSub64 a b e)
theorem agnostic_requireKeyEq (a b e : Ptr) : Agnostic (requireKeyEq a b e) :=
  agnostic_of_swapCpiFree (SwapCpiFree.requireKeyEq a b e)
theorem agnostic_getSlot : Agnostic getSlot :=
  agnostic_of_swapCpiFree
    (SwapCpiFree.bind (SwapCpiFree.stackAlloc 40) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.sysGetClock _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
      SwapCpiFree.loadU64 _ _)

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
  have hNotCore : ¬ isProgInv coreProgId s.mem inv := by
    intro hIs
    apply hNe
    unfold readPubkey isProgInv at *
    cases coreProgId
    simp only [Pubkey.mk.injEq]
    exact hIs
  have hPairEq : rewardLinkedCpi coreProgId s.mem inv = s.cpiHandler s.mem inv := by
    rw [hDef]
    exact calleeLinkedCpiHandler_fallback coreProgId _ defaultCpiHandler s.mem inv hNotCore
  have hBytesNe : memReadBytes s.mem inv.progKeyPtr 32 ≠ pubkeyToBytes coreProgId := fun hEq =>
    hNe (pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes s (s.readU64 ixPtr)).symm.trans hEq))
  have hModeEq :
      cpiModeOf (addLink coreProgId s) inv = cpiModeOf s inv := by
    unfold cpiModeOf addLink setLink swapCpi
    rw [hNil]
    have hCont : ([pubkeyToBytes coreProgId]).contains (memReadBytes s.mem inv.progKeyPtr 32) = false := by
      change (match (memReadBytes s.mem inv.progKeyPtr 32 == pubkeyToBytes coreProgId) with
        | true => true | false => false) = false
      rw [beq_false_of_ne hBytesNe]
    simp only [hCont, Bool.false_eq_true, ↓reduceIte, List.contains_nil]
  have hMapIte : ∀ (p : Prop) [Decidable p] (a b : SvmStep UInt64),
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (if p then a else b) =
        if p then mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] a
        else mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] b := by
    intro p _ a b
    by_cases hp : p
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  dsimp only [inv, addLink, setLink, swapCpi] at hPairEq hModeEq
  change sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      { s with
        cpiHandler := rewardLinkedCpi coreProgId,
        linkedCalleeProgs := [pubkeyToBytes coreProgId] } =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s)
  unfold sysInvokeSignedC
  dsimp only
  simp only [hMapIte]
  simp only [hPairEq, hModeEq, mapLink, setLink, swapCpi]

end Percolator.Verify.TypedRewardLinkedStrip

#print axioms Percolator.Verify.TypedRewardLinkedStrip.sysInvokeSignedC_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedStrip."
