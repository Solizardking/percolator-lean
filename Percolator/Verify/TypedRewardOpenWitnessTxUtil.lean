import Percolator.Verify.TypedRewardOpenWitnessPost2

/-!
Generic serialization, slot-readback, span-disjointness, and commit-readback helpers for
concrete `RewardDbTxn` transactions (`SubmitBid`, `SettleEpoch`, `ClaimQuote`) on persistent
`AccountDb` states.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessTxUtil

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardLinkedDefs

private theorem stride_le500 (s : SerializedAccSpec) (h : s.dataLen.toNat ≤ 500) :
    s.stride.toNat ≤ 11000 := by
  unfold SerializedAccSpec.stride
  cases s.isDup with
  | true =>
    simp only [↓reduceIte]
    decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAnd : ((s.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
        (s.dataLen + ABI.accStrideRoundAdd).toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_left
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hAdd : (s.dataLen + ABI.accStrideRoundAdd).toNat = s.dataLen.toNat + 10343 := by
      rw [u64_add_toNat_noWrap (by omega), hR]
    omega

private theorem totalAccsBytes_le500 (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ 500) →
      totalAccsBytes (txAccSpecsAux c allMetas signers seenRev ms) ≤ ms.length * 11000 := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil =>
    intro _
    exact Nat.zero_le _
  | cons m rest ih =>
    intro hSz
    unfold txAccSpecsAux totalAccsBytes
    have hRest := ih (m.key :: seenRev) (fun x hx => hSz x (by simp [hx]))
    have hHead : (match findKeyIdx m.key seenRev.reverse with
        | some j => ({ isDup := true, dupIdx := UInt8.ofNat j } : SerializedAccSpec)
        | none =>
          let a := c.acctOrEmpty m.key
          { isDup := false, dupIdx := ABI.nonDupMarker,
            isSigner := if signers.contains m.key then 1 else 0,
            isWritable := if metaIsWritable allMetas m.key then 1 else 0,
            isExecutable := if a.executable then 1 else 0,
            key := m.key, owner := a.owner, lamports := a.lamports,
            dataLen := UInt64.ofNat a.data.size }).stride.toNat ≤ 11000 := by
      cases findKeyIdx m.key seenRev.reverse with
      | some j =>
        simp only [SerializedAccSpec.stride, ↓reduceIte]
        decide
      | none =>
        refine stride_le500 _ ?_
        have hm := hSz m (by simp)
        change (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat ≤ 500
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hm
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (rest.length * 11000) 11000]
    exact Nat.add_le_add hHead hRest

theorem txBounds_of_le500 {c : Chain} {tx : RewardDbTxn}
    (hLen : tx.metas.length ≤ 16) (hIx : tx.ix.size ≤ 64)
    (hSz : ∀ m ∈ tx.metas, (c.acctOrEmpty m.key).data.size ≤ 500) :
    AgaveTxBounds c tx.metas tx.signers tx.ix := by
  refine ⟨by omega, fun m hm => ?_, ?_⟩
  · have h := hSz m hm
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    omega
  · have hT := totalAccsBytes_le500 c tx.metas tx.signers [] tx.metas hSz
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c tx.metas tx.signers) +
      8 + tx.ix.size + 32 < 2 ^ 64
    unfold txAccSpecs
    omega

private theorem findKeyIdx_none (k : Pubkey) : ∀ xs : List Pubkey, k ∉ xs → findKeyIdx k xs = none
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.mem_cons, not_or] at h
    unfold findKeyIdx
    simp [beq_false_of_ne (Ne.symm h.1), findKeyIdx_none k rest h.2]

private theorem txAccSpecsAux_nd (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (ms.map TxAccMeta.key).Nodup → (∀ m ∈ ms, m.key ∉ seenRev) →
      ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecsAux c allMetas signers seenRev ms)[j]'(by
          rw [txAccSpecsAux_length]
          exact hj)).isDup = false := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil =>
    intro _ _ _ hj
    cases hj
  | cons m rest ih =>
    intro hnd hdisj j hj
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux]
      rw [findKeyIdx_none m.key seenRev.reverse (by
        rw [List.mem_reverse]
        exact hdisj m (by simp))]
      rfl
    | succ j' =>
      dsimp only [txAccSpecsAux]
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact ih (m.key :: seenRev) hnd.2 (fun x hx => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hx), hdisj x (by simp [hx])⟩) j'
        (Nat.lt_of_succ_lt_succ hj)

theorem txNonDup_of_nodup {c : Chain} {ms : List TxAccMeta} {sigs : List Pubkey}
    (hNd : (ms.map TxAccMeta.key).Nodup) {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sigs)[j]'(txAccSpecs_length c ms sigs ▸ hj)).isDup = false :=
  txAccSpecsAux_nd c ms sigs [] ms hNd (fun _ _ => by simp) j hj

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
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 8 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).readU64 ((V tx c j).dataPtr + off) =
      dbWord c (tx.metas[j]'hj).key off := by
  have h := serializeTx_slot_readU64 c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact h

theorem txSlot_u32 {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 4 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).readU32 ((V tx c j).dataPtr + off) =
      byteArrayReadU32 (dbData c (tx.metas[j]'hj).key) off.toNat := by
  have h := serializeTx_slot_readU32 c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact h

theorem txSlot_pk {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat + 32 ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    readPubkey (tx.serialize L c) ((V tx c j).dataPtr + off) =
      byteArrayReadPubkey (dbData c (tx.metas[j]'hj).key) off.toNat := by
  have h := serializeTx_slot_readPubkey c tx.metas tx.signers tx.ix L.progId hB hj hNd off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact h

theorem txSlot_u8 {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (off : UInt64) (hfit : off.toNat < (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    (tx.serialize L c).mem ((V tx c j).dataPtr + off) =
      dbByte c (tx.metas[j]'hj).key off := by
  have h := (txSlot_info (L := L) hB hj hNd).2.2.2.2.2.2.2.2.2 off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  exact h

theorem txSlot_dataSpan {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {w : UInt64} (hw : w.toNat ≤ (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    SpanValid (V tx c j).dataPtr w := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hD : (V tx c j).dataPtr.toNat = (V tx c j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  exact ⟨by omega, by omega⟩

theorem txSlot_slotInAcc {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {j : Nat} (hj : j < tx.metas.length)
    (hNd : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {w : Nat} (hw : w ≤ 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size) :
    inAccMem (V tx c j) w := by
  have hI := txSlot_info (L := L) hB hj hNd
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩
theorem txSlot_disj {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {i j : Nat} (hi : i < tx.metas.length) (hj : j < tx.metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c tx.metas tx.signers)[i]'(txAccSpecs_length c tx.metas tx.signers ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false) :
    (V tx c i).toNat + 88 + (c.acctOrEmpty (tx.metas[i]'hi).key).data.size ≤ (V tx c j).toNat ∨
    (V tx c j).toNat + 88 + (c.acctOrEmpty (tx.metas[j]'hj).key).data.size ≤ (V tx c i).toNat := by
  have hD := serializeTx_nonDup_disj_slots c tx.metas tx.signers tx.ix Pubkey.zero hB hi hj hne hNdi hNdj
  dsimp only [V]
  omega

theorem txSlot_spansDisjoint {c : AccountDb} {tx : RewardDbTxn}
    (hB : AgaveTxBounds c tx.metas tx.signers tx.ix)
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
  have hLenN : (sPost.readU64 (V tx c j + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
    rw [hLenP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      rw [← hk]
      omega)]
  have hD : (V tx c j).dataPtr.toNat = (V tx c j).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hR := readChainAcctFromSlot_readU64 sPost k (V tx c j) (c.acctOrEmpty k).executable
    off.toNat (hLenN.symm ▸ hFit) (by
      rw [← hk] at hFit
      omega)
  rw [UInt64.ofNat_toNat] at hR
  unfold dbWord dbData Chain.acctOrEmpty
  rw [hC]
  exact hR

end Percolator.Verify.TypedRewardOpenWitnessTxUtil

#print axioms Percolator.Verify.TypedRewardOpenWitnessTxUtil.txSlot_commit_word
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessTxUtil."
