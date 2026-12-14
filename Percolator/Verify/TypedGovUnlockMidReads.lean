import Percolator.Verify.TypedGovUnlockPrefix

/-!
# Post-Prefix Memory Readback Lemmas for Disjoint Slots

Clean, O(1) readback lemmas showing that any slot `i ≠ j` retains its exact header (`accKey`,
`accOwner`, `dataLen`, `accCallerWritable`, `CallerAccount`) and data (`mem`, `readU32`,
`readPubkey`, `splBalance`) across a write confined to `inSpan (b.dataPtr j.val + off) w`.
-/

namespace Percolator.Verify.TypedGovUnlockMidReads

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrefix

private theorem slot_full_toNat {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) (i : Fin n) :
    (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  exact Nat.mod_eq_of_lt (by omega)

theorem mid_agrees_on_slot {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) w)) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) := by
  have hDisj : spansDisjoint (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size))
      (b.dataPtr j.val + off) w := by
    have hWi := slot_full_toNat b i
    have hi : WithinSlot b i (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) :=
      slot_base_span (by
        unfold slotSize
        omega)
    have hj : WithinSlot b j (b.dataPtr j.val + off) w :=
      slot_data_subspan ndj (by omega)
    exact slots_disjoint hi hj hne ndi ndj
  have hInfoI := b.slot_info ndi
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  intro x hx
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
    unfold inSpan at hx
    have := hInfoI.1
    omega
  have hNotW : ¬ inSpan (b.dataPtr j.val + off) w x := by
    intro hIn
    unfold spansDisjoint at hDisj
    unfold inSpan at hx hIn
    omega
  exact (hFr x (fun h => h.elim hNotSt hNotW)).symm

private theorem slot_spanValid_prefix {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {w : UInt64} (hw : w.toNat ≤ 88 + (b.acct i).data.size) :
    SpanValid (b.slotPtr i.val) w := by
  have info := b.slot_info nd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨Nat.le_trans hSt info.1, by
    have := info.2.1
    omega⟩

private theorem mid_unchanged_prefix {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj wi : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) wi := by
  have hBase := mid_agrees_on_slot ndi ndj hne hFit hFr
  have hFull := slot_full_toNat b i
  intro x hx
  exact hBase x ⟨hx.1, by
    unfold inSpan at hx
    omega⟩

theorem mid_accKey_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accKey mid (b.slotPtr i.val) = b.key i := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := 88) (by omega) hFr).readPubkey
    (slot_spanValid_prefix b ndi (by omega)) (off := 8) (by decide)
  exact hu.symm.trans (slotHeader b ndi).key

theorem mid_accOwner_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := 88) (by omega) hFr).readPubkey
    (slot_spanValid_prefix b ndi (by omega)) (off := 40) (by decide)
  exact hu.symm.trans (slotHeader b ndi).owner

theorem mid_dataLen_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := 88) (by omega) hFr).readU64
    (slot_spanValid_prefix b ndi (by omega)) (off := 80) (by decide)
  exact hu.symm.trans (b.slot_info ndi).2.2.2.2.2.2.1

theorem mid_callerWritable_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hw : metaIsWritable metas (b.key i) = true)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accCallerWritable mid (b.slotPtr i.val) = true := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hPre := bundle_callerWritable b ndi hw
  have hu : b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) =
      mid.mem (b.slotPtr i.val + ABI.accIsWritableOffset) :=
    (mid_unchanged_prefix ndi ndj hne hFit (wi := 88) (by omega) hFr).readU8
      (slot_spanValid_prefix b ndi (by omega)) (off := 2) (by decide)
  unfold accCallerWritable at hPre ⊢
  rw [hPriv, ← hu]
  exact hPre

theorem mid_callerAccount {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i : Fin n} (ndi : b.nonDup i = true)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    CallerAccount mid (b.slotPtr i.val) := by
  have hc := bundle_callerAccount b ndi
  unfold CallerAccount at hc ⊢
  rw [hPriv]
  exact hc

theorem mid_dataByte_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {offJ wj wi : UInt64} (hFit : offJ.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off < wi.toNat)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + offJ) wj)) :
    mid.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayRead (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off =
      b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc,
      show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := wi) hwi hFr).readU8
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have hWlt := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataU8 b ndi (by omega))

theorem mid_dataU32_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {offJ wj wi : UInt64} (hFit : offJ.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 4 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + offJ) wj)) :
    mid.readU32 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadU32 (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off =
      b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc,
      show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := wi) hwi hFr).readU32
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have hWlt := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataU32 b ndi (by omega))

theorem mid_dataPubkey_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {offJ wj wi : UInt64} (hFit : offJ.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 32 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + offJ) wj)) :
    readPubkey mid (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off =
      b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc,
      show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := wi) hwi hFr).readPubkey
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have hWlt := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataPubkey b ndi (by omega))

theorem mid_splBalance_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hSz : 165 ≤ (b.acct i).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    splBalance mid (b.slotPtr i.val) = splTokenAmount c (b.key i) := by
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hu := (mid_unchanged_prefix ndi ndj hne hFit (wi := 253) (by omega) hFr).readU64
    (slot_spanValid_prefix b ndi (by omega)) (off := 152) (by decide)
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + 64 = b.slotPtr i.val + 152 := by
    rw [AccountView.dataPtr, UInt64.add_assoc]
    rfl
  unfold splBalance
  rw [hAdd, ← hu, ← hAdd]
  exact bundle_splBalance b ndi (by omega)

end Percolator.Verify.TypedGovUnlockMidReads

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockMidReads."
