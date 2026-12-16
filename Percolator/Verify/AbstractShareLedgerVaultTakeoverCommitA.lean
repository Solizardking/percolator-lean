import Percolator.Verify.AbstractShareLedgerVaultTakeoverE
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.UInt64ArithAuto
/-!
Committed share-ledger preservation for the compiled vault takeover.
`CpiAgaveStrict` supplies the per-call policy. `CpiTxReallocBounded` separately
bounds every accepted proposal by the immutable transaction-entry capacities.
Accepted original-slot calls preserve caller-owned accounts and exclude receipt magic
on new owner assignments. Concrete marshaling, including all sixteen possible readonly
trail accounts, connects the compiled liquidation and optional fee sweep to those facts.
The counter suffix preserves every ledger field, and reverted execution rolls back.
The final dispatch theorem covers every vault opcode except deposit and withdrawal.
The repeated-growth calculation records why the transaction-wide capacity condition
is needed in addition to Agave's individual-call growth allowance.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover
/-- The transaction-entry geometry, shared by every CPI rather than rebuilt after each call. -/
def txSlotLayout (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)
/-- Agave's per-call owner policy together with its transaction-wide original-length cap. -/
def CpiAgaveTxStrict {ι : Type} (progId : Pubkey) (L : OriginalSlotLayout ι) (hCpi : VerifyCpiHandler) : Prop :=
  CpiAgaveStrict progId hCpi ∧ CpiTxReallocBounded L hCpi
/-- Serialization starts within every original slot's single realloc allowance. -/
theorem txSlotLayout_capacity (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix) :
    (txSlotLayout c metas signers ix progId hCpi bounds).Capacity (serializeTxWithCpi c metas signers ix progId hCpi) :=
  originalSlotLayoutOfValid_capacity _
private theorem slot_len_addr {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
  change _ = L.slotPtr i + ABI.accLamportsOffset + 8
  rw [u64_add_assoc]
  rfl
theorem not_inSpan_of {p q w m : Ptr} {pN qN : Nat} (hp : p.toNat = pN) (hq : q.toNat = qN)
    (disj : pN + w.toNat ≤ qN ∨ qN + m.toNat ≤ pN) {x : Ptr} (hx : inSpan p w x) :
    ¬ inSpan q m x := by
  unfold inSpan at hx ⊢
  omega
theorem not_inSpan_pt_of {p q m : Ptr} {pN qN : Nat} (hp : p.toNat = pN) (hq : q.toNat = qN)
    (disj : pN < qN ∨ qN + m.toNat ≤ pN) : ¬ inSpan q m p := by
  unfold inSpan
  omega
theorem slot_protected_bytes {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (exec : Bool) (cap : L.Capacity s) {Exc : Ptr → Prop}
    (frame : ∀ x, L.inWindow i x → ¬ Exc x → t.mem x = s.mem x) (noOwn : ∀ x, inSpan (L.ownerPtr i) 32 x → ¬ Exc x)
    (noLen : ∀ x, inSpan (L.lamportsPtr i + 8) 8 x → ¬ Exc x) : (readChainAcctFromSlot t key (L.slotPtr i) exec).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) exec).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) exec).data.size =
        (readChainAcctFromSlot s key (L.slotPtr i) exec).data.size ∧
      ∀ off, off < (readChainAcctFromSlot s key (L.slotPtr i) exec).data.size →
        ((L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off →
          ¬ Exc (L.dataPtr i + UInt64.ofNat off)) →
        byteArrayRead (readChainAcctFromSlot t key (L.slotPtr i) exec).data off =
          byteArrayRead (readChainAcctFromSlot s key (L.slotPtr i) exec).data off := by
  have fits := L.fits i
  have len := L.lengthPtr_toNat i
  have cpiCap := cap i
  rw [← slot_len_addr L i] at cpiCap
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
    rw [slot_len_addr L i]
    refine readU64_eq_of_memEqRange (by omega) fun x hit => frame x ?_ (noLen x hit)
    unfold inSpan at hit
    unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    omega
  refine ⟨?_, ?_, ?_⟩
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    exact readPubkey_eq_of_memEqRange (by
      rw [L.ownerPtr_toNat]
      omega)
      (fun x hit => frame x (originalSlot_owner_region L i hit).1 (noOwn x hit))
  · simp only [readChainAcctFromSlot_size, length]
  · intro off fit clean
    simp only [readChainAcctFromSlot_size] at fit
    rw [readChainAcctFromSlot_byte _ _ _ _ _ (length ▸ fit), readChainAcctFromSlot_byte _ _ _ _ _ fit]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [L.dataPtr_toNat]
        unfold OriginalSlotLayout.capacity at cpiCap
        omega), L.dataPtr_toNat]
    refine frame _ ?_ (clean addr)
    unfold OriginalSlotLayout.inWindow
    unfold OriginalSlotLayout.capacity at cpiCap ⊢
    rw [addr]
    omega
/-- A protected original window retains its owner, serialized length, and complete data. -/
theorem originalSlot_protected_readback {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool) (capacity : L.Capacity s)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  have lp := L.lamportsPtr_toNat i
  have len := L.lengthPtr_toNat i
  have h8 : (8 : Ptr).toNat = 8 := rfl
  obtain ⟨hOwn, hSz, hByte⟩ := slot_protected_bytes i key executable capacity frame
    (fun x hit => (originalSlot_owner_region L i hit).2)
    (fun x hit => not_inSpan_of len lp (Or.inr (by omega)) hit)
  exact ⟨hOwn, byteArray_ext_of_read_eq hSz fun off bound =>
    hByte off (hSz ▸ bound) (fun addr => not_inSpan_pt_of addr lp (Or.inr (by omega)))⟩
/-- A successful original-slot CPI preserves the complete data of every caller-owned slot. -/
theorem takeover_one_cpi_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data :=
  originalSlot_protected_readback i key executable capacity (takeover_one_cpi_owned_frame i env step capacity owner)
theorem commitTx_writable_slot_rel {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) {t : SvmState} {key : Pubkey} {b : ChainAcct}
    (writable : metaIsWritable metas key = true) (post : (commitTx c metas signers t).accts key = some b) :
    ∃ i : OriginalSlotIndex (txAccSpecs c metas signers), readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i) (c.acctOrEmpty key).executable = b ∧
      ∀ s, (commitTx c metas signers s).accts key = some (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
          (c.acctOrEmpty key).executable) := by
  obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
  exact ⟨⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩, Option.some.inj (lookup.symm.trans post),
    fun s => commitTx_writable_at_slot c metas signers s writable hj keyEq nd⟩
theorem commitTx_writable_owned_of_slot_rel {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) {s t : SvmState} {R : ChainAcct → ChainAcct → Prop} (hRefl : ∀ a, R a a)
    (hSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId →
      R (readChainAcctFromSlot s key ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i) exec)
        (readChainAcctFromSlot t key ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i) exec))
    (key : Pubkey) (a : ChainAcct) (old : (commitTx c metas signers s).accts key = some a) (owner : a.owner = progId) :
    ∃ b, (commitTx c metas signers t).accts key = some b ∧ R a b := by
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨i, same, atS⟩ := commitTx_writable_slot_rel bounds writable old
    have initial : readPubkey s
        ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId := by
      change (readChainAcctFromSlot s key ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
        (c.acctOrEmpty key).executable).owner = progId
      rw [same, owner]
    exact ⟨_, atS t, same ▸ hSlot i key (c.acctOrEmpty key).executable initial⟩
  · have readonly := Bool.eq_false_iff.mpr writable
    rw [commitTx_readOnly_eq c metas signers s readonly] at old
    exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old, hRefl a⟩
/-- External owner assignment retains zero magic after syscall writeback and length capping. -/
theorem takeover_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo} (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) : byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := vault_cpi_owned_header ok member writable owned ownerFit lengthFit
  have canonical := vault_rejected_cpi_external env reject ok.success
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    canonical.1 canonical.2 ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have oldMax := lengths.1.1.1.2
  have newLen := lengths.1.1.2
  have growth := lengths.1.2
  have maxLen := lengths.2
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← newLen]
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by
        have hOld := UInt64.le_iff_toNat_le.mp oldMax
        change info.dataLen.toNat ≤ 10485760 at hOld
        change info.dataLen.toNat + 10240 < 2 ^ 64
        omega)]
      exact growth
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, maxLen]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, oldMax, ite_true]
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grow
      exact UInt64.le_iff_toNat_le.mpr (by omega)
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · rw [byteArrayRead_readByteArray _ _ _ _ fit]
      have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat := header.2 ▸ fit
      have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
        have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
        change j < 2 ^ 64
        omega)
      have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
          cpiWritebackDataLen info.dataLen (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, j64]
        exact Nat.lt_of_lt_of_le jFit (UInt64.le_iff_toNat_le.mp bound)
      have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s)
          (info.dataPtr + UInt64.ofNat j) = true := by
        refine List.any_eq_true.mpr ⟨info, member, ?_⟩
        simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
          Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
          Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
      rw [ok.writeback _, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
      exact zero j jFit
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl
/-- A slot without writable callee-owned infos retains its owner and data bytes. -/
theorem takeover_cpi_unowned_fields_frame {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {i : ι} (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct) (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j) (before : L.Capacity s)
    (inactive : ∀ info ∈ (call.inv s).infos, L.Binds info i → cpiMetaAllowsWrite s.mem (call.inv s) info = true →
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr ≠ true) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds⟩ := binding info member
    have write : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases flag : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, flag, Bool.not_false, ite_true] at writable
        cases writable
      · rfl
    have bound (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j :=
      originalSlot_cpi_data_bound ok before binds member write owned (binds.2.2.1 ▸ after info member j binds)
    by_cases same : j = i
    · subst j
      rcases (originalSlot_cpi_write_fields binds bound writable).2 with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · exact False.elim (inactive info member binds write owned)
    · exact False.elim (L.window_disjoint same (originalSlot_cpi_write_in_window binds high bound writable) inside)
  · rfl
/-- A foreign original slot assigned to the caller has zero receipt magic after writeback. -/
theorem takeover_one_cpi_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t) (capacity : L.Capacity s)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem)) (before : readPubkey s (L.ownerPtr i) ≠ progId)
    (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  by_cases active : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
      cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
  · obtain ⟨info, member, binds, writable, owned⟩ := active
    have := L.fits i
    have zero := takeover_external_cpi_assigned_zero env step.ok reject member writable owned
      (by
        rw [binds.2.1, L.ownerPtr_toNat]
        omega)
      (by
        rw [binds.2.2.1, L.lengthPtr_toNat]
        omega)
      (binds.2.1 ▸ before) (binds.2.1 ▸ after)
    rwa [binds.2.2.1, binds.2.2.2.1, ← slot_len_addr L i] at zero
  · have frame := takeover_cpi_unowned_fields_frame step.ok step.direct step.bounded
      step.binding capacity (fun info member binds writable owned => active ⟨info, member, binds, writable, owned⟩)
    exact False.elim (before ((originalSlot_protected_readback i key executable capacity frame).1.symm.trans after))
/-- A stack-only interval retains the original slot's complete account data and owner. -/
theorem takeover_stack_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s) (scratch : MemStackOr s t (fun _ => False)) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data :=
  originalSlot_protected_readback i key executable capacity
    (fun x inside _ => originalSlot_stack_bytes scratch i x inside)
/-- Account fields observed by the vault ledger, allowing only the two takeover counters to vary. -/
structure TakeoverAccountEq (a b : ChainAcct) : Prop where
  owner : b.owner = a.owner
  size : b.data.size = a.data.size
  bytes : ∀ off, off < a.data.size → (off < 280 ∨ 296 ≤ off) → byteArrayRead b.data off = byteArrayRead a.data off
namespace TakeoverAccountEq
theorem of_data {a b : ChainAcct} (owner : b.owner = a.owner) (data : b.data = a.data) : TakeoverAccountEq a b :=
  ⟨owner, congrArg ByteArray.size data, fun _ _ _ => congrArg (fun d => byteArrayRead d _) data⟩
end TakeoverAccountEq
end Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit."
