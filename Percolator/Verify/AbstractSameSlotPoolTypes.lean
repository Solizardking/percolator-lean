import Percolator.Verify.AbstractSameSlotPoolTypesBase

namespace Percolator.Verify.AbstractSameSlotPoolTypes

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace

section SlotHelpers

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}

theorem slot_size_toNat (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
  UInt64.toNat_ofNat_of_lt' (by
    have := (b.slot_info nd).2.1
    change (b.acct i).data.size < 2 ^ 64
    omega)

theorem progId_span (b : TxSlotBundle c metas signers ix progId n) (h0 : 0 < n) (nd0 : b.nonDup ⟨0, h0⟩ = true) :
    SpanValid b.progIdPtr 32 := by
  have hb := b.disj_progId nd0
  have hl := (b.slot_info nd0).1
  have hs : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, hb.2⟩

theorem progId_read_of_mem (b : TxSlotBundle c metas signers ix progId n) (h0 : 0 < n)
    (nd0 : b.nonDup ⟨0, h0⟩ = true) {s : SvmState} (hMem : s.mem = b.sPre.mem) :
    readPubkey s b.progIdPtr = progId := by
  have hUnch : AccMemUnchanged s b.sPre b.progIdPtr 32 := fun x _ => congrFun hMem x
  have hEq := hUnch.readPubkey (progId_span b h0 nd0) (off := 0) (by decide)
  simp only [u64_add_0] at hEq
  exact hEq.trans (serializeTx_progId_eq c metas signers ix progId b.hB)

theorem slot_owner_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hOwn : accOwner s (b.slotPtr i.val) = progId) : (b.acct i).owner = progId :=
  ((b.slot_hdr_info_of_unchanged nd hdr).2.1).symm.trans hOwn

theorem slot_size_eq_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) {sz : UInt64}
    (hSz : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) : (b.acct i).data.size = sz.toNat := by
  rw [(b.slot_hdr_info_of_unchanged nd hdr).2.2.1] at hSz
  exact (slot_size_toNat b nd).symm.trans (congrArg UInt64.toNat hSz)

theorem slot_size_ge_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) {sz : UInt64}
    (hSz : sz ≤ s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)) : sz.toNat ≤ (b.acct i).data.size := by
  have h1 := UInt64.le_iff_toNat_le.mp hSz
  rwa [(b.slot_hdr_info_of_unchanged nd hdr).2.2.1, slot_size_toNat b nd] at h1

theorem slot_writable_of_mem (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem)
    (hWr : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) : TxCommitFrame.WritableSlot b i :=
  ⟨nd, (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp (by
    change s.mem _ ≠ 0 at hWr
    simpa only [hMem, TxSlotBundle.sPre] using hWr)⟩

theorem slot_subspan_zero (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {w : UInt64} (hFit : w.toNat ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w := by
  simpa only [UInt64.add_zero] using
    FrameAuto.slot_subspan (b := b) (i := i) (off := 0) (w := w) nd (by
      simp only [FrameAuto.slotSize, UInt64.toNat_zero, Nat.zero_add]
      exact hFit)

theorem slot_pre_readU64 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    s.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat :=
  (congrArg (memReadU64 · _) hMem).trans (pre_u64_eq b nd fit).symm

theorem slot_pre_readU32 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    s.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat :=
  (congrArg (memReadU32 · _) hMem).trans (pre_u32_eq b nd fit).symm

theorem slot_pre_readU8 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat < (b.acct i).data.size) :
    s.readU8 (b.dataPtr i.val + off) = byteArrayRead (b.acct i).data off.toNat :=
  (congrFun hMem _).trans (pre_u8_eq b nd fit).symm

theorem slot_pre_readPubkey (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    readPubkey s (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat :=
  (congrArg (memReadPubkey · _) hMem).trans (pre_pubkey_eq b nd fit).symm

theorem slot_post_readU64 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU64 (b.dataPtr i.val + off) := by
  have := rb.span_valid.2
  rw [rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  exact (unch.readU64 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readU32 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit rb.span_valid.2, UInt64.ofNat_toNat]
  exact (unch.readU32 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readU8 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat < (b.acct i).data.size) :
    byteArrayRead ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU8 (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayRead_readByteArray _ _ _ _ fit, UInt64.ofNat_toNat]
  exact (unch.readU8 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readPubkey {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey written (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ fit rb.span_valid.2, UInt64.ofNat_toNat]
  exact (unch.readPubkey (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

end SlotHelpers

theorem ins_rights_zero_of_not_live {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hnl : liveReceiptB insReceiptLayout p.program p.key c r = false) : rights p c r = 0 := by
  rcases hk with h | h
  all_goals simp only [rights, receipt, h, hnl, Bool.false_and, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem ins_rights_zero_of_not_owner {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hno : (byteArrayReadPubkey (c.acctOrEmpty r).data InsRecOff.owner.toNat == p.owner) = false) :
    rights p c r = 0 := by
  rcases hk with h | h
  all_goals simp only [rights, receipt, h, hno, Bool.and_false, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem vault_rights_zero_of_not_live {p : Pool} {c : Chain} {r : Pubkey} (hk : p.kind = .vault)
    (hnl : liveReceiptB vaultReceiptLayout p.program p.key c r = false) : rights p c r = 0 := by
  simp only [rights, receipt, hk, hnl, Bool.false_and, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem vault_rights_zero_of_not_owner {p : Pool} {c : Chain} {r : Pubkey} (hk : p.kind = .vault)
    (hno : (byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner) = false) :
    rights p c r = 0 := by
  simp only [rights, receipt, hk, hno, Bool.and_false, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem zeroWords_slot_linked (p o c : UInt64) {s t : SvmState}
    (run : CPI.zeroWords p o c s = .ok () t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction hn : c.toNat generalizing o c s with
  | zero =>
      have hc0 : c = 0 := UInt64.toNat_inj.mp hn
      rw [CPI.zeroWords.eq_def] at run
      simp only [beq_iff_eq.mpr hc0, ↓reduceDIte] at run
      cases run
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hne : (c == 0) = false := beq_false_of_ne fun h => by
        rw [h] at hn
        contradiction
      rw [CPI.zeroWords.eq_def] at run
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, hs, rest⟩ := (bind_ok_iff ..).mp run
      cases hs
      exact ih (o + 8) (c - 1) (s := s.writeU64 (p + o) 0) rest (by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega)

end Percolator.Verify.AbstractSameSlotPoolTypes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolTypes."
