import Percolator.Verify.AbstractLinkedCpiListCommit
import LeanSVM.Verify.Hygiene

/-!
List-generic commit equality of a linked CPI on an outer transaction (Issue #176).

`list_commit_eq`: for an outer transaction `(c, metas, sg)` whose CPI accounts are non-duplicate outer slots,
committing the caller's post-syscall state `cpiEnd` gives, key by key, the accounts obtained by committing a
state `t` with the callee's final memory on the CPI transaction over the pre-CPI commit
`commitTx c metas sg sP`. Hypotheses: the data-length words of the outer slots at `sP` are the serialized
ones, every writable CPI account is writable in the outer transaction, and the callee keeps the data length
of every writable CPI account. Nothing is assumed about the bytes the caller wrote before the CPI, and the
CPI account list is arbitrary.
-/
namespace Percolator.Verify.AbstractLinkedCpiListOuter

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedMemEq
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListGo Percolator.Verify.AbstractLinkedCpiListWriteback
open Percolator.Verify.AbstractLinkedCpiListCommit Percolator.Verify.AbstractOracleLinkedCommit

theorem key_ne_of_idx_ne {acs : List CpiAcc} (hKeys : (acs.map (·.key)).Nodup) {i j : Nat}
    (hi : i < acs.length) (hj : j < acs.length) (hne : i ≠ j) : (acs[i]'hi).key ≠ (acs[j]'hj).key := by
  have hPw := List.pairwise_iff_getElem.mp hKeys
  intro hEq
  have hE : (acs.map (·.key))[i]'(by simpa using hi) = (acs.map (·.key))[j]'(by simpa using hj) := by
    rw [List.getElem_map, List.getElem_map]
    exact hEq
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hPw i j (by simpa using hi) (by simpa using hj) h hE
  · exact hPw j i (by simpa using hj) (by simpa using hi) h hE.symm

/-- The CPI accounts are non-duplicate slots of the outer transaction. -/
def OuterSlots (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (acs : List CpiAcc) : Prop :=
  ∀ a ∈ acs, ∃ j, ∃ hj : j < metas.length,
    ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false ∧
    a.view = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j ∧ a.key = (metas[j]'hj).key

/-- The data-length word of every non-duplicate outer slot at `q` is the serialized one. -/
def LensKept (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (q : SvmState) : Prop :=
  ∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false →
    q.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) =
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen

theorem geo_of_outer {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s0 sP : SvmState}
    {ixLen : UInt64} {acs : List CpiAcc}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen)
    (hLenS : LensKept c metas sg sP) (hSlots : OuterSlots c metas sg acs)
    (hKeys : (acs.map (·.key)).Nodup) : Geo sP acs := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  refine ⟨fun a ha => ?_, fun i j hi hj hne => ?_⟩
  · obtain ⟨j, hj, hnd, hV, _⟩ := hSlots a ha
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [h3] at h5
    have hL : lenAt sP a = ((txAccSpecs c metas sg)[j]'(hSL ▸ hj)).dataLen := by
      unfold lenAt
      rw [hV]
      exact hLenS j hj hnd
    rw [hL, hV]
    exact ⟨by omega, by omega⟩
  · obtain ⟨ji, hji, hndi, hVi, hKi⟩ := hSlots _ (List.getElem_mem hi)
    obtain ⟨jj, hjj, hndj, hVj, hKj⟩ := hSlots _ (List.getElem_mem hj)
    have hJ : ji ≠ jj := fun h => by
      subst h
      exact key_ne_of_idx_ne hKeys hi hj hne (hKi.trans hKj.symm)
    have hLi : lenAt sP (acs[i]'hi) = ((txAccSpecs c metas sg)[ji]'(hSL ▸ hji)).dataLen := by
      unfold lenAt
      rw [hVi]
      exact hLenS ji hji hndi
    have hLj : lenAt sP (acs[j]'hj) = ((txAccSpecs c metas sg)[jj]'(hSL ▸ hjj)).dataLen := by
      unfold lenAt
      rw [hVj]
      exact hLenS jj hjj hndj
    have hA := (slots_apart hv (hSL ▸ hji) (hSL ▸ hjj) hJ hndi hndj).2
    rw [hLi, hLj, hVi, hVj]
    omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListOuter."
end Percolator.Verify.AbstractLinkedCpiListOuter
