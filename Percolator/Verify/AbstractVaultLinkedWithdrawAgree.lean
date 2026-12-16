import Percolator.Verify.AbstractAuthenticLinkedMarshal
import Percolator.Verify.AbstractLinkedCpiListSpec
import LeanSVM.Verify.Hygiene

/-!
Slot agreement from byte equality (Issue #176).

`slot_agree_of_same`: if the 88-byte header and the data of the non-duplicate serialized slot `j` are
byte-equal in a state `q` and in the entry state of the transaction, then slot `j` of `q` shows the account of
its key in `commitTx c metas sg q` (`AbstractLinkedCpiListSpec.SlotAgree`). It is
`AbstractAuthenticLinkedMarshal.cMid_slot_agree` without any assumption on where the other slots were
written, so it holds when the caller moved lamports or data in other accounts before the CPI.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawAgree

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers
open Percolator.Verify.AbstractAuthenticCorePoolVm Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticCoreReplay Percolator.Verify.AbstractLinkedCpiListSpec

theorem slot_agree_of_same {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hNd : ((txAccSpecs c metas sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hSame : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        ((txAccSpecs c metas sg)[j]'(by
          rw [txAccSpecs_length]
          exact hj)).dataLen.toNat →
      q.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x) :
    SlotAgree (commitTx c metas sg q) q (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (metas[j]'hj).key := by
  let specs := txAccSpecs c metas sg
  let p : AccountView := accPtr ACC_MEM_LO specs j
  let key := (metas[j]'hj).key
  let a := (commitTx c metas sg q).acctOrEmpty key
  let specK := specs[j]'(by
    rw [txAccSpecs_length]
    exact hj)
  have core : a.key = key ∧ a.owner = readPubkey q p.ownerPtr ∧
      a.lamports = q.readU64 (p + ABI.accLamportsOffset) ∧
      a.data.size = specK.dataLen.toNat ∧
      q.readU64 (p + ABI.accDataLenOffset) = specK.dataLen ∧
      a.executable = (specK.isExecutable != 0) ∧
      q.mem p = ABI.nonDupMarker ∧
      (q.mem (p + ABI.accIsExecutableOffset) == 0) = !a.executable ∧
      readPubkey q p.keyPtr = key ∧
      (∀ d, d < specK.dataLen.toNat → byteArrayRead a.data d = q.mem (p.dataPtr + UInt64.ofNat d)) ∧
      ACC_MEM_LO.toNat + 8 ≤ p.toNat ∧ p.toNat + 88 + specK.dataLen.toNat < 2 ^ 64 := by
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    have hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
      serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
    have hjS : j < specs.length := by
      rw [txAccSpecs_length]
      exact hj
    obtain ⟨hbk1, hbk2, hbk3, _, hbk5, hbk6⟩ := nonDup_slot_bounds hv hjS hNd
    rw [hbk3] at hbk5
    have hPDef : p = accPtr ACC_MEM_LO specs j := rfl
    have hPkLo : STACK_MEM_HI.toNat ≤ p.toNat := by
      rw [hPDef]
      omega
    have hPkHi : p.toNat + 88 + specK.dataLen.toNat < 2 ^ 64 := by
      rw [hPDef]
      change (accPtr ACC_MEM_LO specs j).toNat + 88 +
        (specs[j]'hjS).dataLen.toNat < 2 ^ 64
      omega
    have hLoP : ACC_MEM_LO.toNat + 8 ≤ p.toNat := by
      rw [hPDef, hv.accPtr_toNat (Nat.le_of_lt hjS)]
      omega
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hPreInfo := txAccSpecs_nonDup_fields c metas sg hj hNd
    have hKeySp : specK.key = key := hPreInfo.1
    have hNdK : (specs[j]'hjS).isDup = false := hNd
    have hSlotVal := hv.slotsValid j hjS
    simp only [ValidAccSlot, hNdK, Bool.false_eq_true, ↓reduceIte] at hSlotVal
    have hHdrEq : ∀ off : Nat, off < 88 → q.mem (p + UInt64.ofNat off) = s.mem (p + UInt64.ofNat off) := by
      intro off hoff
      have hE : (p + UInt64.ofNat off).toNat = p.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
      refine hSame _ ?_ ?_
      · show p.toNat ≤ (p + UInt64.ofNat off).toNat
        omega
      · show (p + UInt64.ofNat off).toNat < p.toNat + 88 + specK.dataLen.toNat
        omega
    have hRdU64 (off : UInt64) (ho : off.toNat + 8 ≤ 88) : q.readU64 (p + off) = s.readU64 (p + off) := by
      have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [hOff, h8] at hx
      have hX : x = p + UInt64.ofNat (x.toNat - p.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [hX]
      exact hHdrEq _ (by omega)
    have hRdPk (off : UInt64) (ho : off.toNat + 32 ≤ 88) : readPubkey q (p + off) = readPubkey s (p + off) := by
      have h8 (j : Nat) (hj : j < 4) : q.readU64 (p + off + UInt64.ofNat (8 * j)) =
          s.readU64 (p + off + UInt64.ofNat (8 * j)) := by
        rw [u64_add_assoc]
        have hOf : (off + UInt64.ofNat (8 * j)).toNat = off.toNat + 8 * j := u64_add_ofNat_toNat_noWrap (by omega)
        exact hRdU64 _ (by omega)
      unfold readPubkey
      have r0 := h8 0 (by decide)
      rw [show UInt64.ofNat (8 * 0) = 0 from rfl, u64_add_0] at r0
      rw [r0, show (8 : UInt64) = UInt64.ofNat (8 * 1) from rfl, h8 1 (by decide),
        show (16 : UInt64) = UInt64.ofNat (8 * 2) from rfl, h8 2 (by decide),
        show (24 : UInt64) = UInt64.ofNat (8 * 3) from rfl, h8 3 (by decide)]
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
    have hSpEx : (specK.isExecutable != 0) = (c.acctOrEmpty key).executable := by
      rw [hPreInfo.2.2.2.2.2.1]
      cases (c.acctOrEmpty key).executable
      · decide
      · decide
    have hExEq : (q.mem (p + ABI.accIsExecutableOffset) == 0) = !(specK.isExecutable != 0) := by
      rw [hExByte, hPreInfo.2.2.2.2.2.1]
      cases (c.acctOrEmpty key).executable
      · decide
      · decide
    by_cases hWrt : metaIsWritable metas key = true
    · have hCom := commitTx_writable_at_slot c metas sg q hWrt hj rfl hNd
      have hAEq : a = readChainAcctFromSlot q key p (c.acctOrEmpty key).executable := by
        dsimp only [a]
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup hCom]
      refine ⟨?_, ?_, ?_, ?_, hDlEq, ?_, hM0, ?_, hKeyEq, ?_, hLoP, hPkHi⟩
      · rw [hAEq]
        rfl
      · rw [hAEq]
        rfl
      · rw [hAEq]
        rfl
      · rw [hAEq, readChainAcctFromSlot_size, hDlEq]
      · rw [hAEq]
        exact hSpEx.symm
      · rw [hAEq]
        exact hSpEx ▸ hExEq
      · intro d hd
        rw [hAEq]
        exact readChainAcctFromSlot_byte q key p _ d (hDlEq ▸ hd)
    · have hRO : metaIsWritable metas key = false := Bool.eq_false_iff.mpr hWrt
      have hCom := commitTx_readOnly_eq c metas sg q hRO
      have hAEq : a = c.acctOrEmpty key := by
        dsimp only [a, Chain.acctOrEmpty]
        rw [hCom]
      have hDataEq : ∀ d, d < specK.dataLen.toNat →
          q.mem (AccountView.dataPtr p + UInt64.ofNat d) =
            s.mem (AccountView.dataPtr p + UInt64.ofNat d) := by
        intro d hd
        have hd2 : d < (specs[j]'hjS).dataLen.toNat := hd
        have hD : (AccountView.dataPtr p + UInt64.ofNat d).toNat = p.toNat + 88 + d := by
          rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
            rw [u64_add_toNat_noWrap (by omega)]
            have : ABI.accDataOffset.toNat = 88 := rfl
            omega), u64_add_toNat_noWrap (by omega)]
          rfl
        refine hSame _ ?_ ?_
        · show p.toNat ≤ (AccountView.dataPtr p + UInt64.ofNat d).toNat
          omega
        · show (AccountView.dataPtr p + UInt64.ofNat d).toNat < p.toNat + 88 + specK.dataLen.toNat
          omega
      have hSzEq : (c.acctOrEmpty key).data.size = specK.dataLen.toNat := by
        have hBnd : (c.acctOrEmpty key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
          bounds.2.1 (metas[j]'hj) (List.getElem_mem _)
        have hLt : (c.acctOrEmpty key).data.size < 2 ^ 64 := by omega
        rw [hPreInfo.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      refine ⟨?_, by rw [hAEq, hOwnEq, hPreInfo.2.1], by rw [hAEq, hLamEq, hPreInfo.2.2.1],
        by rw [hAEq, hSzEq], hDlEq, by rw [hAEq, hSpEx], hM0, ?_, hKeyEq, fun d hd => ?_, hLoP, hPkHi⟩
      · rw [hAEq]
        unfold Chain.acctOrEmpty
        cases hc : c.accts key with
        | none => rfl
        | some ac => exact c.keysConsistent key ac hc
      · rw [hAEq, ← hSpEx]
        exact hExEq
      · rw [hAEq, hDataEq d hd]
        exact (serializeTx_data_byte c metas sg ix modId bounds.2.1 bounds.2.2
          hj hNd (hSzEq.symm ▸ hd)).symm
  obtain ⟨-, hO, hL, hSz, hDl, -, hM, hE, hK, hDat, hLo, hHi⟩ := core
  exact ⟨hO, hL, by rw [hDl, hSz, UInt64.ofNat_toNat], hM, hE, hK, fun d hd => hDat d (hSz ▸ hd), hLo,
    hSz ▸ hHi⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawAgree."
end Percolator.Verify.AbstractVaultLinkedWithdrawAgree
