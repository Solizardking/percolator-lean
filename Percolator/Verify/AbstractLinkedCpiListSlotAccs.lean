import Percolator.Verify.AbstractLinkedCpiListSkelCpi
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

/-!
CPI account lists given by outer slot indices (Issue #176).

`slotAccs c metas sg idx` is the CPI account list whose entries are the outer slots listed in `idx` with
their write / sign flags. For pairwise distinct non-duplicate slot indices it satisfies the hypotheses of the
list-generic replay and commit equality: `OuterSlots`, distinct keys, and `SlotAgree` at any state with the
serialized skeleton (against the commit of that state).
-/
namespace Percolator.Verify.AbstractLinkedCpiListSlotAccs

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractLinkedCpiListSkel

/-- The CPI account at outer slot `e.1` with write flag `e.2.1` and sign flag `e.2.2`. -/
def slotAcc (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (e : Nat × Bool × Bool) : CpiAcc :=
  ⟨accPtr ACC_MEM_LO (txAccSpecs c metas sg) e.1, metaKeyOrZero metas e.1, e.2.1, e.2.2⟩

def slotAccs (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (idx : List (Nat × Bool × Bool)) :
    List CpiAcc := idx.map (slotAcc c metas sg)

/-- Every listed index is a non-duplicate slot of the outer transaction. -/
def GoodIdx (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (idx : List (Nat × Bool × Bool)) : Prop :=
  ∀ e ∈ idx, ∃ hj : e.1 < metas.length,
    ((txAccSpecs c metas sg)[e.1]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false

theorem metaKeyOrZero_lt {metas : List TxAccMeta} {j : Nat} (hj : j < metas.length) :
    metaKeyOrZero metas j = (metas[j]'hj).key := by
  simp [metaKeyOrZero, List.getElem?_eq_getElem hj]

theorem outerSlots_slotAccs {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {idx : List (Nat × Bool × Bool)} (hG : GoodIdx c metas sg idx) :
    OuterSlots c metas sg (slotAccs c metas sg idx) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj, hnd⟩ := hG e he
  exact ⟨e.1, hj, hnd, rfl, metaKeyOrZero_lt hj⟩

theorem keys_nodup {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {idx : List (Nat × Bool × Bool)} (hG : GoodIdx c metas sg idx) (hNd : (idx.map (·.1)).Nodup) :
    ((slotAccs c metas sg idx).map (·.key)).Nodup := by
  have hPw := List.pairwise_iff_getElem.mp hNd
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hiI : i < idx.length := by simpa [slotAccs] using hi
  have hjI : j < idx.length := by simpa [slotAccs] using hj
  obtain ⟨hi1, hndi⟩ := hG _ (List.getElem_mem hiI)
  obtain ⟨hj1, hndj⟩ := hG _ (List.getElem_mem hjI)
  have hne : (idx[i]'hiI).1 ≠ (idx[j]'hjI).1 := by
    have h := hPw i j (by simpa using hiI) (by simpa using hjI) hij
    rwa [List.getElem_map, List.getElem_map] at h
  simp only [slotAccs, slotAcc, List.getElem_map]
  rw [metaKeyOrZero_lt hi1, metaKeyOrZero_lt hj1]
  exact txAccSpecs_nonDup_key_ne c metas sg hi1 hj1 hne hndi hndj

theorem agree_slotAccs {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState} {idx : List (Nat × Bool × Bool)}
    (bounds : AgaveTxBounds c metas sg ix)
    (sk : Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    (hG : GoodIdx c metas sg idx) :
    ∀ a ∈ slotAccs c metas sg idx, SlotAgree (commitTx c metas sg q) q a.view a.key := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj, hnd⟩ := hG e he
  have h := sk.agree bounds hj hnd
  rw [← metaKeyOrZero_lt hj] at h
  exact h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListSlotAccs."
end Percolator.Verify.AbstractLinkedCpiListSlotAccs
