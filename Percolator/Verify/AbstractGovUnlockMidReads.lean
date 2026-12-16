import Percolator.Verify.AbstractGovUnlockPrefix

/-!
# Post-Prefix Memory Readback Lemmas for Disjoint Slots

Clean, O(1) readback lemmas showing that any slot `i ≠ j` retains its exact header (`accKey`,
`accOwner`, `dataLen`, `accCallerWritable`, `CallerAccount`) and data (`mem`, `readU32`,
`readPubkey`, `splBalance`) across a write confined to `inSpan (b.dataPtr j.val + off) w`.
-/

namespace Percolator.Verify.AbstractGovUnlockMidReads

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrefix

/-- Core frame fact: any prefix `wi` of slot `i` is a valid span that a write confined to the data of a
    different slot `j` leaves unchanged. Every readback below is a corollary. -/
private theorem mid_prefix {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj wi : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) wi ∧ SpanValid (b.slotPtr i.val) wi := by
  have hi : WithinSlot b i (b.slotPtr i.val) wi :=
    slot_base_span (by
      unfold slotSize
      omega)
  have hv := FrameAuto.slot_spanValid hi ndi
  exact ⟨hFr.accMemUnchanged hv (WireAuto.CpiBufAuto.Avoids.span
    (slots_disjoint hi (slot_data_subspan ndj (by omega)) hne ndi ndj)), hv⟩

theorem mid_agrees_on_slot {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) w)) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) :=
  (mid_prefix ndi ndj hne hFit (Nat.mod_le _ _) hFr).1

/-- The 88-byte header of slot `i` is a valid span that the write leaves unchanged. -/
private theorem mid_hdr {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) 88 ∧ SpanValid (b.slotPtr i.val) 88 :=
  mid_prefix ndi ndj hne hFit (Nat.le_add_right 88 _) hFr

private theorem dataPtr_add (p : Ptr) (off : Nat) :
    AccountView.dataPtr p + UInt64.ofNat off = p + UInt64.ofNat (88 + off) := by
  rw [AccountView.dataPtr, UInt64.add_assoc,
    show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]

private theorem ofNat_fit {k w : Nat} {wi : UInt64} (h : k + w ≤ wi.toNat) :
    (UInt64.ofNat k).toNat + w ≤ wi.toNat :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) w) h

theorem mid_accKey_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accKey mid (b.slotPtr i.val) = b.key i := by
  have h := mid_hdr ndi ndj hne hFit hFr
  exact (h.1.readPubkey h.2 (off := 8) (by decide)).symm.trans (slotHeader b ndi).key

theorem mid_accOwner_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner := by
  have h := mid_hdr ndi ndj hne hFit hFr
  exact (h.1.readPubkey h.2 (off := 40) (by decide)).symm.trans (slotHeader b ndi).owner

theorem mid_dataLen_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have h := mid_hdr ndi ndj hne hFit hFr
  exact (h.1.readU64 h.2 (off := 80) (by decide)).symm.trans (b.slot_info ndi).2.2.2.2.2.2.1

theorem mid_callerWritable_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hw : metaIsWritable metas (b.key i) = true)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    accCallerWritable mid (b.slotPtr i.val) = true := by
  have h := mid_hdr ndi ndj hne hFit hFr
  have hPre := bundle_callerWritable b ndi hw
  unfold accCallerWritable at hPre ⊢
  rw [hPriv, ← show b.sPre.mem _ = mid.mem _ from h.1.readU8 h.2 (off := 2) (by decide)]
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
  obtain ⟨hu, hv⟩ := mid_prefix ndi ndj hne hFit hwi hFr
  rw [dataPtr_add]
  refine (hu.readU8 hv (ofNat_fit hOff)).symm.trans ?_
  rw [← dataPtr_add]
  exact bundle_readDataU8 b ndi (by omega)

theorem mid_dataU32_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {offJ wj wi : UInt64} (hFit : offJ.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 4 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + offJ) wj)) :
    mid.readU32 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadU32 (b.acct i).data off := by
  obtain ⟨hu, hv⟩ := mid_prefix ndi ndj hne hFit hwi hFr
  rw [dataPtr_add]
  refine (hu.readU32 hv (ofNat_fit hOff)).symm.trans ?_
  rw [← dataPtr_add]
  exact bundle_readDataU32 b ndi (by omega)

theorem mid_dataPubkey_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {offJ wj wi : UInt64} (hFit : offJ.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 32 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + offJ) wj)) :
    readPubkey mid (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  obtain ⟨hu, hv⟩ := mid_prefix ndi ndj hne hFit hwi hFr
  rw [dataPtr_add]
  refine (hu.readPubkey hv (ofNat_fit hOff)).symm.trans ?_
  rw [← dataPtr_add]
  exact bundle_readDataPubkey b ndi (by omega)

theorem mid_splBalance_eq {c metas sg ix pid n}
    {b : TxSlotBundle c metas sg ix pid n} {mid : SvmState}
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {off wj : UInt64} (hFit : off.toNat + wj.toNat ≤ (b.acct j).data.size)
    (hSz : 165 ≤ (b.acct i).data.size)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr j.val + off) wj)) :
    splBalance mid (b.slotPtr i.val) = splTokenAmount c (b.key i) := by
  have h253 : (253 : UInt64).toNat = 253 := rfl
  obtain ⟨hu, hv⟩ := mid_prefix ndi ndj hne hFit (wi := 253) (by omega) hFr
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + 64 = b.slotPtr i.val + 152 := by
    rw [AccountView.dataPtr, UInt64.add_assoc]
    rfl
  unfold splBalance
  rw [hAdd, ← hu.readU64 hv (off := 152) (by decide), ← hAdd]
  exact bundle_splBalance b ndi (by omega)

end Percolator.Verify.AbstractGovUnlockMidReads

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockMidReads."
