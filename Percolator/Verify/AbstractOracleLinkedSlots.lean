import Percolator.Verify.AbstractAuthenticLinkedMarshal
import LeanSVM.Verify.Hygiene

/-!
Clean-slot readback for a caller prefix that writes only the data of account 0 (Issue #176).

`clean_slot` reads a non-duplicate serialized slot `j ≠ 0` at a state `q` whose memory above the stack
differs from the transaction entry state only inside the data span of slot 0: its header and data bytes are
those of the chain account `c.acctOrEmpty key`. Unlike `AbstractAuthenticLinkedMarshal.cMid_slot_agree`
there is no account-count bound, no writability premise, and the readback is against `c` itself.
-/
namespace Percolator.Verify.AbstractOracleLinkedSlots

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims

/-- Memory at or above the stack ceiling agrees with the entry state outside the data span of slot 0
    extended by its 10240-byte realloc padding (a window that stays inside the slot). -/
def CleanAbove (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (s0 q : SvmState) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
    ¬ (∃ h0 : 0 < (txAccSpecs c metas sg).length,
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat +
        ((txAccSpecs c metas sg)[0]'h0).dataLen.toNat + 10240) → q.mem x = s0.mem x

theorem clean_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hClean : CleanAbove c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    {j : Nat} (hj : j < metas.length) (hj0 : j ≠ 0)
    (hNd : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false) :
    let specs := txAccSpecs c metas sg
    let p : AccountView := accPtr ACC_MEM_LO specs j
    let key := (metas[j]'hj).key
    let a := c.acctOrEmpty key
    let specK := specs[j]'(txAccSpecs_length c metas sg ▸ hj)
    a.key = key ∧ a.owner = readPubkey q p.ownerPtr ∧
    a.lamports = q.readU64 (p + ABI.accLamportsOffset) ∧
    a.data.size = specK.dataLen.toNat ∧
    q.readU64 (p + ABI.accDataLenOffset) = specK.dataLen ∧
    q.mem p = ABI.nonDupMarker ∧
    (q.mem (p + ABI.accIsExecutableOffset) == 0) = !a.executable ∧
    readPubkey q p.keyPtr = key ∧
    (∀ d, d < specK.dataLen.toNat → byteArrayRead a.data d = q.mem (p.dataPtr + UInt64.ofNat d)) ∧
    (STACK_MEM_HI.toNat < p.toNat ∧ p.toNat + 88 + specK.dataLen.toNat < 2 ^ 64) ∧
    ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + specK.dataLen.toNat →
      q.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x := by
  intro specs p key a specK
  let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
  have hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have hjS : j < specs.length := hSL ▸ hj
  have h0S : 0 < specs.length := by omega
  obtain ⟨hbk1, hbk2, hbk3, _, hbk5, hbk6⟩ := nonDup_slot_bounds hv hjS hNd
  rw [hbk3] at hbk5
  obtain ⟨_, _, h03, _, h05, h06⟩ := nonDup_slot_bounds hv h0S hNd0
  rw [h03] at h05
  have hDisj := slot_disj_other hv hjS h0S hj0
  have hPDef : p = accPtr ACC_MEM_LO specs j := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
    rfl
  have hReg : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + specK.dataLen.toNat →
      q.mem x = s.mem x := fun x hlo hhi => by
    have hhi' : x.toNat < (accPtr ACC_MEM_LO specs j).toNat + 88 + (specs[j]'hjS).dataLen.toNat := hhi
    have hlo' : (accPtr ACC_MEM_LO specs j).toNat ≤ x.toNat := hlo
    refine hClean x (by omega) ?_
    rintro ⟨_, hIn⟩
    have hIn' : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + (specs[0]'h0S).dataLen.toNat +
          10240 := hIn
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [hD0] at hIn'
    omega
  have hPreInfo := txAccSpecs_nonDup_fields c metas sg hj hNd
  have hKeySp : specK.key = key := hPreInfo.1
  have hSlotVal := hv.slotsValid j hjS
  simp only [ValidAccSlot, show (specs[j]'hjS).isDup = false from hNd, Bool.false_eq_true, ↓reduceIte] at hSlotVal
  have hPkHi : p.toNat + 88 + specK.dataLen.toNat < 2 ^ 64 := by
    change (accPtr ACC_MEM_LO specs j).toNat + 88 + (specs[j]'hjS).dataLen.toNat < 2 ^ 64
    omega
  have hHdrEq : ∀ off : Nat, off < 88 → q.mem (p + UInt64.ofNat off) = s.mem (p + UInt64.ofNat off) := by
    intro off hoff
    have hA : (p + UInt64.ofNat off).toNat = p.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
    exact hReg _ (by omega) (by omega)
  have hRdU64 (off : UInt64) (ho : off.toNat + 8 ≤ 88) : q.readU64 (p + off) = s.readU64 (p + off) := by
    have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hOff, h8] at hx
    exact hReg x (by omega) (by omega)
  have hRdPk (off : UInt64) (ho : off.toNat + 32 ≤ 88) : readPubkey q (p + off) = readPubkey s (p + off) := by
    have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [hOff, h32] at hx
    exact hReg x (by omega) (by omega)
  have hM0 : q.mem p = ABI.nonDupMarker := by
    have h0 := hHdrEq 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    exact h0.trans hSlotVal.1
  have hKeyEq : readPubkey q p.keyPtr = key :=
    (hRdPk ABI.accKeyOffset (by decide)).trans (hSlotVal.2.2.2.2.1.trans hKeySp)
  have hOwnEq : readPubkey q p.ownerPtr = specK.owner :=
    (hRdPk ABI.accOwnerOffset (by decide)).trans hSlotVal.2.2.2.2.2.1
  have hLamEq : q.readU64 (p + ABI.accLamportsOffset) = specK.lamports :=
    (hRdU64 ABI.accLamportsOffset (by decide)).trans hSlotVal.2.2.2.2.2.2.1
  have hDlEq : q.readU64 (p + ABI.accDataLenOffset) = specK.dataLen :=
    (hRdU64 ABI.accDataLenOffset (by decide)).trans hbk3
  have hExByte : q.mem (p + ABI.accIsExecutableOffset) = specK.isExecutable :=
    (hHdrEq 3 (by decide)).trans hSlotVal.2.2.2.1
  have hExEq : (q.mem (p + ABI.accIsExecutableOffset) == 0) = !a.executable := by
    rw [hExByte, hPreInfo.2.2.2.2.2.1]
    cases (c.acctOrEmpty key).executable
    · decide
    · decide
  have hSzEq : a.data.size = specK.dataLen.toNat := by
    have hBnd : (c.acctOrEmpty key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      bounds.2.1 (metas[j]'hj) (List.getElem_mem _)
    have hLt : (c.acctOrEmpty key).data.size < 2 ^ 64 := by omega
    change (c.acctOrEmpty key).data.size = (specs[j]'hjS).dataLen.toNat
    rw [hPreInfo.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
  refine ⟨?_, by rw [hOwnEq, hPreInfo.2.1], by rw [hLamEq, hPreInfo.2.2.1], hSzEq, hDlEq, hM0, hExEq, hKeyEq,
    fun d hd => ?_,
    ⟨show STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO specs j).toNat by omega, hPkHi⟩, hReg⟩
  · change (c.acctOrEmpty key).key = key
    unfold Chain.acctOrEmpty
    cases hc : c.accts key with
    | none => rfl
    | some ac => exact c.keysConsistent key ac hc
  · have hD : (AccountView.dataPtr p + UInt64.ofNat d).toNat = p.toNat + 88 + d := by
      rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega), u64_add_toNat_noWrap (by omega)]
      rfl
    rw [hReg _ (by omega) (by omega)]
    exact (serializeTx_data_byte c metas sg ix modId bounds.2.1 bounds.2.2 hj hNd (hSzEq.symm ▸ hd)).symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedSlots."
end Percolator.Verify.AbstractOracleLinkedSlots
