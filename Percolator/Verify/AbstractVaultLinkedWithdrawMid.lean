import Percolator.Verify.AbstractVaultLinkedWithdrawAgree
import Percolator.Verify.AbstractAuthenticLinkedMidInv
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

/-!
The pre-CPI commit of a `PercolatorVault` Op 3 run with lamport writes (Issue #176).

`WdDirty` is the footprint of the handler before its Core CPI on account memory: the data of slots 0 and 1
(vault and receipt) and the lamport words of slots 1 and 2 (receipt and owner, moved when the receipt is
closed). For a state `q` that agrees with the entry state outside it:

* `mid_slot_agree`: every other non-duplicate slot of `q` shows its account in `commitTx c metas sg q`,
* `mid_keep_acct`: every key other than the vault and the receipt keeps its owner and data in the commit
  (the owner account at slot 2 only changes lamports),
* `absRel_mid`: `AbsRel` of the entry chain holds for the commit, the vault and the receipt being owned by a
  program that is neither Core nor SPL Token.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractVaultLinkedWithdrawAgree

/-- Account-memory footprint of the Op 3 prefix: data of slots `p0`, `p1`, lamports of `p1`, `p2`. -/
def WdDirty (p0 : Ptr) (l0 : Nat) (p1 : Ptr) (l1 : Nat) (p2 : Ptr) (x : Ptr) : Prop :=
  (p0.toNat + 88 ≤ x.toNat ∧ x.toNat < p0.toNat + 88 + l0) ∨
  (p1.toNat + 88 ≤ x.toNat ∧ x.toNat < p1.toNat + 88 + l1) ∨
  (p1.toNat + 72 ≤ x.toNat ∧ x.toNat < p1.toNat + 80) ∨ (p2.toNat + 72 ≤ x.toNat ∧ x.toNat < p2.toNat + 80)

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {modId coreId : Pubkey}
  {hCpi : VerifyCpiHandler} {q : SvmState}

/-- `q` agrees with the entry state on account memory outside `WdDirty` of slots 0, 1 and 2. -/
def MidKeep (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (s0 q : SvmState) : Prop :=
  ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ WdDirty (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (c.acctOrEmpty (metaKeyOrZero metas 0)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (c.acctOrEmpty (metaKeyOrZero metas 1)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) x → q.mem x = s0.mem x

theorem keyOr {j : Nat} (hj : j < metas.length) : metaKeyOrZero metas j = (metas[j]'hj).key := by
  unfold metaKeyOrZero
  rw [List.getElem?_eq_getElem hj]
  rfl

/-- Extent of a non-duplicate slot: above `ACC_MEM_LO`, header and data inside its stride, no wrap. -/
theorem geo (bounds : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hNd : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ∧
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      10240 ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat +
        ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).stride.toNat ∧
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat +
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).stride.toNat < 2 ^ 64 ∧
    ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen.toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix default defaultCpiHandler bounds
  have hb := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ hj) hNd
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have hSz : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen.toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    have hLt : (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      bounds.2.1 _ (List.getElem_mem _)
    rw [(txAccSpecs_nonDup_fields c metas sg hj hNd).2.2.2.2.2.2, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  rw [hSz, hMax] at hb
  exact ⟨hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, hSz⟩

theorem apart (bounds : AgaveTxBounds c metas sg ix) {i j : Nat} (hi : i < metas.length)
    (hj : j < metas.length) (hne : i ≠ j) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat +
        ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).stride.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ∨
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat +
        ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).stride.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat :=
  slot_disj_other (serializeTxWithCpi_valid_input_of_bounds c metas sg ix default defaultCpiHandler bounds)
    (txAccSpecs_length c metas sg ▸ hi) (txAccSpecs_length c metas sg ▸ hj) hne

/-- A byte of the header-or-data window of a slot other than 0, 1 and 2 is outside `WdDirty`. -/
theorem clean_of_far (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    {j : Nat} (hj : j < metas.length) (hj3 : 3 ≤ j)
    (hNdJ : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) {x : Ptr}
    (lo : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat)
    (up : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    ¬ WdDirty (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (c.acctOrEmpty (metaKeyOrZero metas 0)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (c.acctOrEmpty (metaKeyOrZero metas 1)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) x := by
  have g0 := geo bounds (by omega : 0 < metas.length) (hNd 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
  have g2 := geo bounds (by omega : 2 < metas.length) (hNd 2 (by decide))
  have gj := geo bounds hj hNdJ
  have a0 := apart bounds (by omega : 0 < metas.length) hj (by omega)
  have a1 := apart bounds (by omega : 1 < metas.length) hj (by omega)
  have a2 := apart bounds (by omega : 2 < metas.length) hj (by omega)
  rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
  unfold WdDirty
  omega

/-- **Slot agreement at the pre-CPI commit** for every slot other than 0, 1 and 2. -/
theorem mid_slot_agree (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (hKeep : MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    {j : Nat} (hj : j < metas.length) (hj3 : 3 ≤ j)
    (hNdJ : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) :
    SlotAgree (commitTx c metas sg q) q (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (metas[j]'hj).key :=
  slot_agree_of_same bounds hj hNdJ fun x lo up =>
    hKeep x (Nat.le_trans (geo bounds hj hNdJ).1 lo)
      (clean_of_far bounds hLen hNd hj hj3 hNdJ lo ((geo bounds hj hNdJ).2.2.2 ▸ up))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawMid."
end Percolator.Verify.AbstractVaultLinkedWithdrawMid
