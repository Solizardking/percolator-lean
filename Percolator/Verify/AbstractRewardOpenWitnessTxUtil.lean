import Percolator.Verify.AbstractRewardOpenTrace
import LeanSVM.Verify.AgaveAuto

/-!
Generic transaction serialization bounds, non-duplicate slot readback, span disjointness,
header-preservation, and persistent `commitTx` frame helpers for concrete `RewardDbTxn` steps.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessTxUtil

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs

theorem txBounds_of_le500 {c : Chain} {tx : RewardDbTxn}
    (hLen : tx.metas.length ≤ 16) (hIx : tx.ix.size ≤ 64)
    (hSz : ∀ m ∈ tx.metas, (c.acctOrEmpty m.key).data.size ≤ 500) :
    AgaveTxBounds c tx.metas tx.signers tx.ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (Nat.le_trans hLen (by decide))
    (Nat.le_trans hIx (by decide)) fun m hm => Nat.le_trans (hSz m hm) (by decide)

theorem txNonDup_of_nodup {c : Chain} {ms : List TxAccMeta} {sigs : List Pubkey}
    (hNd : (ms.map TxAccMeta.key).Nodup) {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sigs)[j]'(txAccSpecs_length c ms sigs ▸ hj)).isDup = false :=
  ChainLiveness.txAccSpecs_all_nonDup_of_nodup c ms sigs hNd j hj

theorem txValid {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) :
    ValidSerializedInput (tx.serialize L c) ACC_MEM_LO (txAccSpecs c tx.metas tx.signers)
      (UInt64.ofNat tx.ix.size) := by
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact serializeTx_valid_input_of_bounds c tx.metas tx.signers tx.ix L.progId hB

theorem txSlot_info {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false) :
    ACC_MEM_LO.toNat ≤ (V tx c j).toNat ∧
    (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    (tx.serialize L c).mem (V tx c j) = ABI.nonDupMarker ∧
    accKey (tx.serialize L c) (V tx c j) = (tx.metas[j]'hj).key ∧
    accOwner (tx.serialize L c) (V tx c j) = (c.acctOrEmpty (tx.metas[j]'hj).key).owner ∧
    (tx.serialize L c).readU64 (V tx c j + ABI.accLamportsOffset) = (c.acctOrEmpty (tx.metas[j]'hj).key).lamports ∧
    (tx.serialize L c).readU64 (V tx c j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (tx.metas[j]'hj).key).data.size ∧
    ((tx.serialize L c).mem (V tx c j + ABI.accIsSignerOffset) ≠ 0 ↔ (tx.metas[j]'hj).key ∈ tx.signers) ∧
    ((tx.serialize L c).mem (V tx c j + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable tx.metas (tx.metas[j]'hj).key = true) ∧
    (∀ off, off < (c.acctOrEmpty (tx.metas[j]'hj).key).data.size →
      (tx.serialize L c).mem ((V tx c j).dataPtr + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (tx.metas[j]'hj).key).data off) := by
  have h := serializeTx_slot_info c tx.metas tx.signers tx.ix L.progId hB hj hNd
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact h

theorem txSlot_u64 {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 8 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).readU64 ((V tx c j).dataPtr + off) = dbWord c (tx.metas[j]'hj).key off := by
  have h := serializeTx_slot_readU64 c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat, ← serializeTxWithCpi_default c tx.metas tx.signers tx.ix L.progId] at h
  exact h

theorem txSlot_u32 {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 4 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).readU32 ((V tx c j).dataPtr + off) =
      byteArrayReadU32 (dbData c (tx.metas[j]'hj).key) off.toNat := by
  have h := serializeTx_slot_readU32 c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat, ← serializeTxWithCpi_default c tx.metas tx.signers tx.ix L.progId] at h
  exact h

theorem txSlot_pk {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 32 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    readPubkey (tx.serialize L c) ((V tx c j).dataPtr + off) =
      byteArrayReadPubkey (dbData c (tx.metas[j]'hj).key) off.toNat := by
  have h := serializeTx_slot_readPubkey c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat, ← serializeTxWithCpi_default c tx.metas tx.signers tx.ix L.progId] at h
  exact h

theorem txSlot_u8 {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat < (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).mem ((V tx c j).dataPtr + off) = dbByte c (tx.metas[j]'hj).key off := by
  have h := (txSlot_info (L := L) hB hj hNd).2.2.2.2.2.2.2.2.2 off.toNat hfit
  rwa [UInt64.ofNat_toNat] at h

theorem txSlot_dataSpan {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {w : UInt64} (hw : w.toNat ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    SpanValid (V tx c j).dataPtr w := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hD : (V tx c j).dataPtr.toNat = (V tx c j).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  exact ⟨by omega, by omega⟩

theorem txSlot_slotInAcc {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {w : Nat} (hw : w ≤ 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    inAccMem (V tx c j) w := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem txSlot_disj {c : AccountDb} {tx : RewardDbTxn} (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {i j : Nat} (hi : i < tx.metas.length) (hj : j < tx.metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c tx.metas tx.signers)[i]'(txAccSpecs_length c tx.metas tx.signers ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false) :
    (V tx c i).toNat + 88 + (c.acctOrEmpty (tx.metas[i]'hi).key).data.size ≤ (V tx c j).toNat ∨
    (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size ≤ (V tx c i).toNat := by
  have hD := serializeTx_nonDup_disj_slots c tx.metas tx.signers tx.ix Pubkey.zero hB hi hj hne hNdi hNdj
  dsimp only [V]
  omega

theorem txSlot_spansDisjoint {c : AccountDb} {tx : RewardDbTxn} (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {i j : Nat} (hi : i < tx.metas.length) (hj : j < tx.metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c tx.metas tx.signers)[i]'(txAccSpecs_length c tx.metas tx.signers ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {pi pj wi wj : UInt64}
    (hPi : (V tx c i).toNat ≤ pi.toNat ∧
      pi.toNat + wi.toNat ≤ (V tx c i).toNat + 88 + (c.acctOrEmpty (tx.metas[i]'hi).key).data.size)
    (hPj : (V tx c j).toNat ≤ pj.toNat ∧
      pj.toNat + wj.toNat ≤ (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    spansDisjoint pi wi pj wj := by
  have hD := txSlot_disj hB hi hj hne hNdi hNdj
  unfold spansDisjoint
  omega

theorem txSlot_callerAccount {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    (hNdAll : ∀ (k : Nat) (hk : k < tx.metas.length),
      ((txAccSpecs c tx.metas tx.signers)[k]'(txAccSpecs_length c tx.metas tx.signers ▸ hk)).isDup = false)
    {j : Nat} (hj : j < tx.metas.length) :
    CallerAccount (tx.serialize L c) (V tx c j) := by
  have hI := txSlot_info (L := L) hB hj (hNdAll j hj)
  let bun : TxSlotBundle c tx.metas tx.signers tx.ix L.progId tx.metas.length :=
    { hB := hB, hLen := Nat.le_refl _, hNonDup := fun i _ => hNdAll i.val i.isLt }
  have hP := bun.bundle_callerSlotPrivileges_at (i := ⟨j, hj⟩) rfl
  refine ⟨hI.1, by omega, ?_⟩
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  dsimp only [TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.specs, bun] at hP
  dsimp only [V]
  rw [hP]
  simp

theorem txSlot_commit_word {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {sPost : SvmState}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {k : Pubkey} (hk : (tx.metas[j]'hj).key = k) (hw : metaIsWritable tx.metas k = true)
    (hLenP : sPost.readU64 (V tx c j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty k).data.size)
    (off : UInt64) (hFit : off.toNat + 8 ≤ (c.acctOrEmpty k).data.size) :
    dbWord (commitTx c tx.metas tx.signers sPost) k off = sPost.readU64 ((V tx c j).dataPtr + off) := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hC := commitTx_writable_at_slot c tx.metas tx.signers sPost hw hj hk hNd
  have hLtK : (c.acctOrEmpty k).data.size < 2 ^ 64 := by
    rw [← hk]
    omega
  have hLenN : (sPost.readU64 (V tx c j + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
    rw [hLenP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLtK]
  have hD : (V tx c j).dataPtr.toNat = (V tx c j).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hFitJ : off.toNat + 8 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size := hk ▸ hFit
  have hR := readChainAcctFromSlot_readU64 sPost k (V tx c j) (c.acctOrEmpty k).executable
    off.toNat (hLenN.symm ▸ hFit) (by omega)
  rw [UInt64.ofNat_toNat] at hR
  unfold dbWord dbData Chain.acctOrEmpty
  rw [hC]
  exact hR

theorem txSlot_commit_byte_eq {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {sPost : SvmState}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {k : Pubkey} (hk : (tx.metas[j]'hj).key = k) (hw : metaIsWritable tx.metas k = true)
    (hLenP : sPost.readU64 (V tx c j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty k).data.size)
    {i : Nat} (hi : i < (c.acctOrEmpty k).data.size)
    (hMem : sPost.mem ((V tx c j).dataPtr + UInt64.ofNat i) =
      (tx.serialize L c).mem ((V tx c j).dataPtr + UInt64.ofNat i)) :
    byteArrayRead (dbData (commitTx c tx.metas tx.signers sPost) k) i = byteArrayRead (dbData c k) i := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hC := commitTx_writable_at_slot c tx.metas tx.signers sPost hw hj hk hNd
  have hLtK : (c.acctOrEmpty k).data.size < 2 ^ 64 := by
    rw [← hk]
    omega
  have hLenN : (sPost.readU64 (V tx c j + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
    rw [hLenP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLtK]
  unfold dbData Chain.acctOrEmpty
  rw [hC, readChainAcctFromSlot_byte sPost k (V tx c j) (c.acctOrEmpty k).executable i (hLenN.symm ▸ hi), hMem]
  have hLtI : i < 2 ^ 64 := by
    rw [← hk] at hi
    omega
  have hMod : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt hLtI
  have hFitI : (UInt64.ofNat i).toNat < (c.acctOrEmpty (tx.metas[j]'hj).key).data.size := by
    rw [hk, hMod]
    exact hi
  have hT := txSlot_u8 (L := L) hB hj hNd (UInt64.ofNat i) hFitI
  unfold SvmState.readU8 dbByte dbData at hT
  rw [hk, hMod] at hT
  exact hT

theorem txSlot_hdr_unchanged {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    {sPost : SvmState} (W : Ptr → Prop)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = (tx.serialize L c).mem x)
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (hNoHdr : ∀ x, (V tx c j).toNat ≤ x.toNat → x.toNat < (V tx c j).toNat + 88 → ¬ W x) :
    sPost.readU64 (V tx c j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (tx.metas[j]'hj).key).data.size ∧
    readPubkey sPost (V tx c j).ownerPtr = (c.acctOrEmpty (tx.metas[j]'hj).key).owner ∧
    sPost.readU64 (V tx c j + ABI.accLamportsOffset) = (c.acctOrEmpty (tx.metas[j]'hj).key).lamports := by
  have hI := txSlot_info (L := L) hB hj hNd
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h40 : ((V tx c j).ownerPtr).toNat = (V tx c j).toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hRd64 (off : UInt64) (ho : off.toNat + 8 ≤ 88) :
      sPost.readU64 (V tx c j + off) = (tx.serialize L c).readU64 (V tx c j + off) := by
    have hP : (V tx c j + off).toNat = (V tx c j).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact hFr x (by omega) (hNoHdr x (by omega) (by omega))
  have hOwn : readPubkey sPost (V tx c j).ownerPtr = readPubkey (tx.serialize L c) (V tx c j).ownerPtr := by
    refine readPubkey_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact hFr x (by omega) (hNoHdr x (by omega) (by omega))
  exact ⟨(hRd64 ABI.accDataLenOffset (by decide)).trans hI.2.2.2.2.2.2.1,
    hOwn.trans hI.2.2.2.2.1, (hRd64 ABI.accLamportsOffset (by decide)).trans hI.2.2.2.2.2.1⟩

theorem txSlot_next {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix) {k : Nat} (hk : k < tx.metas.length) :
    AccountView.nextCursor (V tx c k) (tx.serialize L c) = .ok (V tx c (k + 1)) (tx.serialize L c) := by
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact (serializeTx_valid_input_of_bounds c tx.metas tx.signers tx.ix L.progId hB).nextCursor_at (k := k)
    (by rwa [txAccSpecs_length])

theorem txSlot_not_in_other_data {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j k : Nat} (hj : j < tx.metas.length) (hk : k < tx.metas.length) (hne : j ≠ k)
    (hNdj : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (hNdk : ((txAccSpecs c tx.metas tx.signers)[k]'(txAccSpecs_length c tx.metas tx.signers ▸ hk)).isDup = false)
    (off w : UInt64) (hInK : off.toNat + w.toNat ≤ (c.acctOrEmpty (tx.metas[k]'hk).key).data.size)
    {x : Ptr} (hxLo : (V tx c j).toNat ≤ x.toNat)
    (hxHi : x.toNat < (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    ¬ inSpan ((V tx c k).dataPtr + off) w x := by
  intro hIn
  have hIk := serializeTx_slot_info c tx.metas tx.signers tx.ix Pubkey.zero hB hk hNdk
  have hD := txSlot_disj hB hj hk hne hNdj hNdk
  dsimp only [V] at hIn hxLo hxHi hD
  have hDk : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k) =
      accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k + 88 := rfl
  have hDkN : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k).toNat + 88 := by
    rw [hDk]
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hAk : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k) + off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDkN]
  unfold inSpan at hIn
  omega

theorem txSlot_not_in_other_lam {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j k : Nat} (hj : j < tx.metas.length) (hk : k < tx.metas.length) (hne : j ≠ k)
    (hNdj : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (hNdk : ((txAccSpecs c tx.metas tx.signers)[k]'(txAccSpecs_length c tx.metas tx.signers ▸ hk)).isDup = false)
    {x : Ptr} (hxLo : (V tx c j).toNat ≤ x.toNat)
    (hxHi : x.toNat < (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    ¬ inSpan (V tx c k + ABI.accLamportsOffset) 8 x := by
  intro hIn
  have hIk := serializeTx_slot_info c tx.metas tx.signers tx.ix Pubkey.zero hB hk hNdk
  have hD := txSlot_disj hB hj hk hne hNdj hNdk
  dsimp only [V] at hIn hxLo hxHi hD
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLk : (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) k).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hIn
  omega

end Percolator.Verify.AbstractRewardOpenWitnessTxUtil

#print axioms Percolator.Verify.AbstractRewardOpenWitnessTxUtil.txSlot_hdr_unchanged
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessTxUtil."
