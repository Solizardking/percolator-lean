import Percolator.Verify.AbstractLinkedCpiListAgree
import LeanSVM.Verify.Hygiene

/-!
Serialized skeleton of an outer transaction across linked CPIs (Issue #176).

`Skel c metas sg s0 q` says that the state `q` still has the serialized skeleton of the entry state `s0`:
on every non-duplicate slot the header bytes `[p, p + 40)` and the data-length word are the entry ones, and
a slot that is not writable in the outer transaction is unchanged on `[p + 40, p + 88 + len)`. It holds
after any prefix that only writes below the account region (`skel_of_above`), it is preserved by a committed
linked CPI whose callee keeps the data length of the writable CPI accounts (`Skel.cpi`), and it gives the
slot agreement the list-generic replay needs at `q` against the commit of `q` (`Skel.agree`). So a second
linked CPI can start from the state after the first one.
-/
namespace Percolator.Verify.AbstractLinkedCpiListSkel

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListWriteback
open Percolator.Verify.AbstractLinkedCpiListCommit Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractLinkedCpiListAgree Percolator.Verify.AbstractOracleLinkedCommit

structure Skel (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (s0 q : SvmState) : Prop where
  hdr : ∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false →
    ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 → q.mem x = s0.mem x
  len : LensKept c metas sg q
  ro : ∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false →
    metaIsWritable metas (metas[j]'hj).key = false →
    ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen.toNat → q.mem x = s0.mem x

theorem skel_of_above {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s0 q : SvmState} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen)
    (h : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → q.mem x = s0.mem x) : Skel c metas sg s0 q := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  refine ⟨fun j hj hnd x hx _ => ?_, fun j hj hnd => ?_, fun j hj hnd _ x hx _ => ?_⟩
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    exact h x (by omega)
  · obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [← h3]
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hOff : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (s1 := q) (s2 := s0) (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact h x (by omega)
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    exact h x (by omega)

theorem Skel.agree {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (sk : Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    {j : Nat} (hj : j < metas.length)
    (hNd : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) :
    SlotAgree (commitTx c metas sg q) q (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (metas[j]'hj).key := by
  refine slotAgree_commit bounds hj hNd (sk.hdr j hj hNd) (sk.len j hj hNd) ?_
  cases hW : metaIsWritable metas (metas[j]'hj).key with
  | true => exact Or.inl rfl
  | false => exact Or.inr (sk.ro j hj hNd hW)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListSkel."
end Percolator.Verify.AbstractLinkedCpiListSkel
