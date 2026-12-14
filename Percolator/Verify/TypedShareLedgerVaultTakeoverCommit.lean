import Percolator.Verify.TypedShareLedgerVaultTakeover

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

namespace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover

/-- The transaction-entry geometry, shared by every CPI rather than rebuilt after each call. -/
def txSlotLayout (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)

/-- Agave's per-call owner policy together with its transaction-wide original-length cap. -/
def CpiAgaveTxStrict {ι : Type} (progId : Pubkey) (L : OriginalSlotLayout ι)
    (hCpi : VerifyCpiHandler) : Prop :=
  CpiAgaveStrict progId hCpi ∧ CpiTxReallocBounded L hCpi

/-- Serialization starts within every original slot's single realloc allowance. -/
theorem txSlotLayout_capacity (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    (txSlotLayout c metas signers ix progId hCpi bounds).Capacity
      (serializeTxWithCpi c metas signers ix progId hCpi) :=
  originalSlotLayoutOfValid_capacity _

/-- A bundle and the transaction layout have exactly the same immutable slot geometry. -/
theorem txSlotLayout_of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    txSlotLayout c metas signers ix progId hCpi b.hB = originalSlotLayoutOfBundle b hCpi := rfl

/-- The original layout is independent of the callback and proof witnesses. -/
theorem txSlotLayout_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix ix' : ByteArray} {progId progId' : Pubkey} {hCpi hCpi' : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (bounds' : AgaveTxBounds c metas signers ix') :
    txSlotLayout c metas signers ix progId hCpi bounds =
      txSlotLayout c metas signers ix' progId' hCpi' bounds' := by
  unfold txSlotLayout originalSlotLayoutOfValid
  congr

/-- A protected original window retains its owner, serialized length, and complete data. -/
theorem originalSlot_protected_readback {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  have fits := L.fits i
  have lengthAddr : L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
    change _ = L.slotPtr i + ABI.accLamportsOffset + 8
    rw [u64_add_assoc]
    rfl
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
    rw [lengthAddr]
    apply readU64_eq_of_memEqRange (by
      rw [L.lengthPtr_toNat]
      omega)
    intro x hit
    have lp := L.lamportsPtr_toNat i
    have len := L.lengthPtr_toNat i
    have inside : L.inWindow i x := by
      unfold inSpan at hit
      rw [len] at hit
      unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
      omega
    apply frame x inside
    intro lamports
    unfold inSpan at hit lamports
    rw [len] at hit
    rw [lp] at lamports
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit lamports
    omega
  constructor
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    apply readPubkey_eq_of_memEqRange (by
      rw [L.ownerPtr_toNat]
      omega)
    intro x hit
    have region := originalSlot_owner_region L i hit
    exact frame x region.1 region.2
  · change readByteArray t (L.dataPtr i) (t.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat =
      readByteArray s (L.dataPtr i) (s.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat
    rw [length]
    apply byteArray_ext_of_read_eq (by simp only [readByteArray_size])
    intro off bound
    simp only [readByteArray_size] at bound
    rw [byteArrayRead_readByteArray _ _ _ _ bound, byteArrayRead_readByteArray _ _ _ _ bound]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have cap := capacity i
    rw [← lengthAddr] at cap
    have dp := L.dataPtr_toNat i
    have lp := L.lamportsPtr_toNat i
    have off64 : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
      have := (s.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat_lt
      change off < 2 ^ 64
      omega)
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_toNat_noWrap (by
        rw [dp, off64]
        unfold OriginalSlotLayout.capacity at cap
        omega), dp, off64]
    apply frame
    · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      rw [addr]
      unfold OriginalSlotLayout.capacity at cap
      omega
    · intro lamports
      unfold inSpan at lamports
      rw [lp, addr] at lamports
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
      omega

/-- A successful original-slot CPI preserves the complete data of every caller-owned slot. -/
theorem takeover_one_cpi_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (takeover_one_cpi_owned_frame i env step capacity owner)

/-- Two successful original-slot CPIs retain caller-owned data using one entry capacity. -/
theorem takeover_two_cpis_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot s3 key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (takeover_two_cpis_owned_frame i env1 env2 call1 call2 scratch capacity owner)

/-- Commit reads both CPI results through the original slots, retaining caller-owned account data. -/
theorem takeover_two_cpis_commit_owned {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) first s0 s1)
    (call2 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (capacity : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s0)
    (key : Pubkey) (a : ChainAcct)
    (old : (commitTx c metas signers s0).accts key = some a) (owner : a.owner = progId) :
    ∃ b, (commitTx c metas signers s3).accts key = some b ∧ b.owner = a.owner ∧ b.data = a.data := by
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s0 writable
    let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
      ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
    have same : readChainAcctFromSlot s0 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable = a :=
      Option.some.inj (lookup.symm.trans old)
    have initialOwner : readPubkey s0
        ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId := by
      change (readChainAcctFromSlot s0 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner = progId
      rw [same, owner]
    have readback := takeover_two_cpis_owned_readback i key (c.acctOrEmpty key).executable
      env1 env2 call1 call2 scratch capacity initialOwner
    change (readChainAcctFromSlot s3 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner =
        (readChainAcctFromSlot s0 key
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner ∧
      (readChainAcctFromSlot s3 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).data =
        (readChainAcctFromSlot s0 key
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).data at readback
    rw [same] at readback
    exact ⟨_, commitTx_writable_at_slot c metas signers s3 writable hj keyEq nd,
      readback.1, readback.2⟩
  · have readonly := Bool.eq_false_iff.mpr writable
    rw [commitTx_readOnly_eq c metas signers s0 readonly] at old
    exact ⟨a, (commitTx_readOnly_eq c metas signers s3 readonly).trans old, rfl, rfl⟩

/-- External owner assignment retains zero magic after syscall writeback and length capping. -/
theorem takeover_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := vault_cpi_owned_header ok member writable owned ownerFit lengthFit
  have canonical := vault_rejected_cpi_external env reject ok.success
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    canonical.1 canonical.2 ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have newLen := lengths.1.1.2
  have growth := lengths.1.2
  have maxLen := lengths.2
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← newLen]
    have oldMax := lengths.1.1.1.2
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by
        have oldMax := UInt64.le_iff_toNat_le.mp lengths.1.1.1.2
        change info.dataLen.toNat ≤ 10485760 at oldMax
        change info.dataLen.toNat + 10240 < 2 ^ 64
        omega)]
      exact growth
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, maxLen]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, oldMax, ite_true]
      apply UInt64.le_iff_toNat_le.mpr
      have ng := grow
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at ng
      omega
  have bytes (j : Nat) (fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat) :
      t.mem (info.dataPtr + UInt64.ofNat j) = 0 := by
    have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat := by
      rwa [header.2] at fit
    have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
      omega)
    have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
        cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
      have sub : info.dataPtr + UInt64.ofNat j - info.dataPtr = UInt64.ofNat j := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel]
      rw [sub, UInt64.lt_iff_toNat_lt, j64]
      have := UInt64.le_iff_toNat_le.mp bound
      omega
    have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s)
        (info.dataPtr + UInt64.ofNat j) = true := by
      apply List.any_eq_true.mpr
      refine ⟨info, member, ?_⟩
      simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
        Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
    rw [ok.writeback _, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    exact zero j jFit
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · rw [byteArrayRead_readByteArray _ _ _ _ fit]
      exact bytes j fit
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl

/-- A slot without writable callee-owned infos retains its owner and data bytes. -/
theorem takeover_cpi_unowned_fields_frame {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s)
    (inactive : ∀ info ∈ (call.inv s).infos, L.Binds info i →
      cpiMetaAllowsWrite s.mem (call.inv s) info = true →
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
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j := by
      apply originalSlot_cpi_data_bound ok before binds member write owned
      rw [binds.2.2.1]
      exact after info member j binds
    by_cases same : j = i
    · subst j
      obtain ⟨_, regions⟩ := originalSlot_cpi_write_fields binds bound writable
      rcases regions with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · exact False.elim (inactive info member binds write owned)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl

/-- A foreign original slot assigned to the caller has zero receipt magic after writeback. -/
theorem takeover_one_cpi_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (before : readPubkey s (L.ownerPtr i) ≠ progId)
    (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  by_cases active : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
      cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
  · obtain ⟨info, member, binds, writable, owned⟩ := active
    have zero := takeover_external_cpi_assigned_zero env step.ok reject member writable owned
      (by
        rw [binds.2.1, L.ownerPtr_toNat]
        have := L.fits i
        omega)
      (by
        rw [binds.2.2.1, L.lengthPtr_toNat]
        have := L.fits i
        omega)
      (binds.2.1 ▸ before) (binds.2.1 ▸ after)
    rw [binds.2.2.1, binds.2.2.2.1] at zero
    have lengthAddr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
      change L.slotPtr i + ABI.accLamportsOffset + 8 = _
      rw [u64_add_assoc]
      rfl
    rw [lengthAddr] at zero
    exact zero
  · have frame := takeover_cpi_unowned_fields_frame step.ok step.direct step.bounded
      step.binding capacity (fun info member binds writable owned =>
        active ⟨info, member, binds, writable, owned⟩)
    have same := (originalSlot_protected_readback i key executable capacity frame).1
    change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i) at same
    exact False.elim (before (same.symm.trans after))

/-- A stack-only interval retains the original slot's complete account data and owner. -/
theorem takeover_stack_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s) (scratch : MemStackOr s t (fun _ => False)) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (fun x inside _ => originalSlot_stack_bytes scratch i x inside)

/-- Assignments in either CPI cannot introduce a receipt owned by the caller. -/
theorem takeover_two_cpis_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (reject1 : defaultCpiHandler s0.mem (first.inv s0) = (1, s0.mem))
    (reject2 : defaultCpiHandler s2.mem (second.inv s2) = (1, s2.mem))
    (before : readPubkey s0 (L.ownerPtr i) ≠ progId)
    (after : readPubkey s3 (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data 0 = 0 := by
  have cap1 := (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding capacity).1
  have cap2 := originalSlot_capacity_of_stack_frame scratch cap1
  by_cases owned : readPubkey s2 (L.ownerPtr i) = progId
  · have middle := takeover_stack_readback i key executable cap1 scratch
    have owner1 : readPubkey s1 (L.ownerPtr i) = progId := middle.1.symm.trans owned
    have zero := takeover_one_cpi_assigned_zero i key executable env1 call1 capacity reject1 before owner1
    have keep := takeover_one_cpi_owned_readback i key executable env2 call2 cap2 owned
    rw [keep.2, middle.2]
    exact zero
  · exact takeover_one_cpi_assigned_zero i key executable env2 call2 cap2 reject2 owned after

/-- Account fields observed by the vault ledger, allowing only the two takeover counters to vary. -/
structure TakeoverAccountEq (a b : ChainAcct) : Prop where
  owner : b.owner = a.owner
  size : b.data.size = a.data.size
  bytes : ∀ off, off < a.data.size → (off < 280 ∨ 296 ≤ off) →
    byteArrayRead b.data off = byteArrayRead a.data off

namespace TakeoverAccountEq

theorem of_data {a b : ChainAcct} (owner : b.owner = a.owner) (data : b.data = a.data) :
    TakeoverAccountEq a b :=
  ⟨owner, congrArg ByteArray.size data, fun _ _ _ => congrArg (fun d => byteArrayRead d _) data⟩

theorem trans {a b c : ChainAcct} (ab : TakeoverAccountEq a b) (bc : TakeoverAccountEq b c) :
    TakeoverAccountEq a c := by
  refine ⟨bc.owner.trans ab.owner, bc.size.trans ab.size, ?_⟩
  intro off fit outside
  exact (bc.bytes off (ab.size ▸ fit) outside).trans (ab.bytes off fit outside)

theorem byte {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (outside : off < 280 ∨ 296 ≤ off) : byteArrayRead b.data off = byteArrayRead a.data off := by
  by_cases fit : off < a.data.size
  · exact eq.bytes off fit outside
  · simp only [byteArrayRead, eq.size, fit, dite_false]

theorem magic {a b : ChainAcct} (eq : TakeoverAccountEq a b) :
    byteArrayReadU32 b.data 0 = byteArrayReadU32 a.data 0 := by
  apply byteArrayReadU32_eq_of_bytes
  intro i hi
  exact eq.byte (0 + i) (Or.inl (by omega))

theorem word {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (fit : off + 8 ≤ a.data.size) (outside : off + 8 ≤ 280 ∨ 296 ≤ off) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off := by
  apply byteArrayReadU64_eq_of_bytes
  intro i hi
  apply eq.bytes (off + i) (by omega)
  omega

theorem receipt_data {a b : ChainAcct} (eq : TakeoverAccountEq a b)
    (size : a.data.size = PvRecOff.size.toNat) : b.data = a.data := by
  apply byteArray_ext_of_read_eq eq.size
  intro off fit
  rw [eq.size] at fit
  apply eq.bytes off fit
  left
  change a.data.size = 152 at size
  omega

end TakeoverAccountEq

/-- The exact ledger follows from preserved owned fields and exclusion of new receipt magic. -/
theorem takeover_ledger_of_account_fields {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId →
      ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ TakeoverAccountEq a b) ∨
        byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, eq⟩ | zero
      · have size : a.data.size = PvRecOff.size.toNat := eq.size.symm.trans bs
        have data := eq.receipt_data size
        exact ⟨a, ha, ao, size, data ▸ bm, data ▸ bv⟩
      · change byteArrayReadU32 b.data 0 = MAGIC_PVREC at bm
        rw [zero] at bm
        exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) bm)
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      obtain ⟨b, hb, eq⟩ := owned k a ha ao
      have data := eq.receipt_data size
      exact ⟨b, hb, eq.owner.trans ao, eq.size.trans size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  obtain ⟨b, hb, eq⟩ := owned vault a ha ao
  have receiptData (k : Pubkey) (hk : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨r, hr, ro, rs, _, _⟩ := inv.receipts.sound k hk
    obtain ⟨r', hr', req⟩ := owned k r hr ro
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hr, AgaveAuto.acctOrEmpty_eq_of_lookup hr']
    exact req.receipt_data rs
  apply vault_ledger_of_fields receipts ⟨b, hb, eq.owner.trans ao, eq.size.trans size,
    eq.magic.trans magic⟩
  · unfold vaultTotalShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalShares.toNat (by
      rw [size]
      decide) (by decide)]
  · unfold vaultTotalPendingShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalPendingShares.toNat (by
      rw [size]
      decide) (by decide)]
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData k hk)
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData k hk)
  · exact inv

/-- Every counter byte remains inside the vault's immutable original slot window. -/
theorem takeover_counter_in_window {ι : Type} (L : OriginalSlotLayout ι) (i : ι) {x : Ptr}
    (hit : inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : L.inWindow i x := by
  have dp := L.dataPtr_toNat i
  have fits := L.fits i
  have addr : (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
    rw [u64_add_toNat_noWrap (by
      rw [dp]
      change (L.slotPtr i).toNat + 88 + 280 < 2 ^ 64
      omega), dp]
    rfl
  unfold inSpan at hit
  rw [addr] at hit
  change _ ≤ _ ∧ _ < _ + (16 : Nat) at hit
  unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
  omega

/-- Counter-only writes preserve a slot byte whenever it is outside that slot's counter offsets. -/
theorem takeover_counter_clean {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    {x : Ptr} (inside : L.inWindow i x)
    (outside : ¬ inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : t.mem x = s.mem x := by
  apply frame x
  rintro (stack | counter)
  · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) inside.1) stack
  · by_cases same : vault = i
    · exact outside (same ▸ counter)
    · exact L.window_disjoint same (takeover_counter_in_window L vault counter) inside

/-- Readback of a counter-only suffix preserves all ledger-observed fields in every original slot. -/
theorem takeover_counter_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (key : Pubkey) (executable : Bool) (capacity : L.Capacity s)
    (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16)) :
    TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) executable)
      (readChainAcctFromSlot t key (L.slotPtr i) executable) := by
  have fits := L.fits i
  have dp := L.dataPtr_toNat i
  have op := L.ownerPtr_toNat i
  have lp := L.lengthPtr_toNat i
  have counterAddr : (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
    rw [u64_add_toNat_noWrap (by
      rw [dp]
      change (L.slotPtr i).toNat + 88 + 280 < 2 ^ 64
      omega), dp]
    rfl
  have header (x : Ptr) (low : (L.slotPtr i).toNat ≤ x.toNat)
      (high : x.toNat < (L.slotPtr i).toNat + 88) : t.mem x = s.mem x := by
    apply takeover_counter_clean vault i frame
    · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      omega
    · intro hit
      unfold inSpan at hit
      rw [counterAddr] at hit
      omega
  have len : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
    apply readU64_eq_of_memEqRange (by
      rw [lp]
      omega)
    intro x hit
    unfold inSpan at hit
    rw [lp] at hit
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    exact header x (by omega) (by omega)
  have lengthAddr : L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
    change _ = L.slotPtr i + ABI.accLamportsOffset + 8
    rw [u64_add_assoc]
    rfl
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by rw [lengthAddr, len]
  refine ⟨?_, ?_, ?_⟩
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    apply readPubkey_eq_of_memEqRange (by
      rw [op]
      omega)
    intro x hit
    unfold inSpan at hit
    rw [op] at hit
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at hit
    exact header x (by omega) (by omega)
  · simp only [readChainAcctFromSlot_size, length]
  · intro off fit outside
    simp only [readChainAcctFromSlot_size] at fit
    rw [readChainAcctFromSlot_byte _ _ _ _ _ (by
      rw [length]
      exact fit),
      readChainAcctFromSlot_byte _ _ _ _ _ fit]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have cap := capacity i
    rw [← lengthAddr] at cap
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [dp]
        unfold OriginalSlotLayout.capacity at cap
        omega), dp]
    apply takeover_counter_clean vault i frame
    · unfold OriginalSlotLayout.inWindow
      rw [addr]
      omega
    · intro hit
      unfold inSpan at hit
      rw [counterAddr, addr] at hit
      change _ ≤ _ ∧ _ < _ + (16 : Nat) at hit
      omega

/-- Stack intervals and accepted external original-slot calls, without ledger assumptions. -/
inductive TakeoverCalls {ι : Type} (L : OriginalSlotLayout ι) (progId : Pubkey) :
    SvmState → SvmState → Prop where
  | stack {s t} (frame : MemStackOr s t (fun _ => False)) : TakeoverCalls L progId s t
  | cpi {s t call} (env : CpiAgaveStrict progId s.cpiHandler)
      (step : OriginalSlotCall L call s t)
      (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem)) : TakeoverCalls L progId s t
  | seq {s u t} (first : TakeoverCalls L progId s u) (second : TakeoverCalls L progId u t) :
      TakeoverCalls L progId s t

namespace TakeoverCalls

theorem capacity {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s) : L.Capacity t := by
  induction calls with
  | stack frame => exact originalSlot_capacity_of_stack_frame frame before
  | cpi env step reject =>
    exact (originalSlot_cpi_preserves step.ok step.direct step.bounded step.binding before).1
  | seq first second ih1 ih2 => exact ih2 (ih1 before)

theorem owned {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  induction calls with
  | stack frame => exact takeover_stack_readback i key executable before frame
  | cpi env step reject => exact takeover_one_cpi_owned_readback i key executable env step before owner
  | seq first second ih1 ih2 =>
    have ab := ih1 before owner
    have bc := ih2 (first.capacity before) (ab.1.trans owner)
    exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem assigned_zero {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (capacity : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool)
    (before : readPubkey s (L.ownerPtr i) ≠ progId) (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  induction calls with
  | stack frame =>
    have same := (takeover_stack_readback i key executable capacity frame).1
    exact False.elim (before (same.symm.trans after))
  | cpi env step reject =>
    exact takeover_one_cpi_assigned_zero i key executable env step capacity reject before after
  | @seq s u t first second ih1 ih2 =>
    by_cases owner : readPubkey u (L.ownerPtr i) = progId
    · have zero := ih1 capacity before owner
      have keep := second.owned (first.capacity capacity) i key executable owner
      rw [keep.2]
      exact zero
    · exact ih2 (first.capacity capacity) owner after

end TakeoverCalls

/-- Committing the unchanged entry serialization preserves the exact receipt ledger. -/
theorem takeover_entry_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) := by
  have frame : AgaveAuto.AccountFrame c
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) (fun _ => False) := by
    apply AgaveAuto.accountFrame_of_avoid (pid := progId)
      (s := serializeTxWithCpi c metas signers ix progId hCpi)
      (t := serializeTxWithCpi c metas signers ix progId hCpi)
      bounds rfl (W := fun _ => False) (fun _ _ => rfl)
    intro j hj nd clean x inside
    exact id
  apply takeover_ledger_of_account_fields
  · intro k a old owner
    obtain ⟨b, post, bo, bd, _⟩ := frame.present k a (by simp) old
    exact ⟨b, post, TakeoverAccountEq.of_data bo bd⟩
  · intro k b post owner
    cases old : c.accts k with
    | none =>
      right
      have empty := ByteArray.size_eq_zero_iff.mp (frame.absent k (by simp) old b post).2
      rw [empty]
      rfl
    | some a =>
      obtain ⟨d, hd, ho, data, _⟩ := frame.present k a (by simp) old
      have same := Option.some.inj (post.symm.trans hd)
      subst d
      exact Or.inl ⟨a, rfl, ho ▸ owner, TakeoverAccountEq.of_data ho data⟩
  · exact inv

/-- Accepted original-slot CPIs and the counter suffix preserve the exact committed share ledger. -/
theorem takeover_cpi_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (counterSlot : OriginalSlotIndex (txAccSpecs c metas signers))
    (calls : TakeoverCalls (txSlotLayout c metas signers ix progId hCpi bounds) progId
      (serializeTxWithCpi c metas signers ix progId hCpi) u)
    (counter : MemStackOr u t
      (inSpan ((txSlotLayout c metas signers ix progId hCpi bounds).dataPtr counterSlot +
        PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have capU := calls.capacity cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey pre (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot pre key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) := by
    have keep := calls.owned cap i key exec owner
    exact (TakeoverAccountEq.of_data keep.1 keep.2).trans
      (takeover_counter_readback counterSlot i key exec capU counter)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey pre (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 := by
    have eq := takeover_counter_readback counterSlot i key exec capU counter
    have owner : readPubkey u (L.ownerPtr i) = progId := eq.owner.symm.trans after
    exact eq.magic.trans (calls.assigned_zero cap i key exec before owner)
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers pre)
  · intro key a old owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers pre writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
        Option.some.inj (lookup.symm.trans old)
      have initial : readPubkey pre (L.ownerPtr i) = progId := by
        change (readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
        rw [same, owner]
      have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
      rw [same] at eq
      exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers pre readonly] at old
      exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old,
        TakeoverAccountEq.of_data rfl rfl⟩
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = b :=
        Option.some.inj (lookup.symm.trans post)
      by_cases initial : readPubkey pre (L.ownerPtr i) = progId
      · left
        have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
        rw [same] at eq
        exact ⟨_, commitTx_writable_at_slot c metas signers pre writable hj keyEq nd, initial, eq⟩
      · right
        have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        have zero := assignedSlot i key (c.acctOrEmpty key).executable initial final
        rwa [same] at zero
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers pre readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact takeover_entry_commit_preserves bounds inv

theorem takeover_cursor_stack {s v : SvmState} {cur next : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree (x : Ptr) (above : STACK_MEM_HI.toNat ≤ x.toNat) : v.mem x = s.mem x := by
    apply frame x
    rintro (low | impossible)
    · omega
    · exact impossible
  have byte : v.readU8 cur = s.readU8 cur := agree cur window.1
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      have := window.2
      omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply agree x
    unfold inSpan at hit
    rw [addr] at hit
    omega
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]

/-- Successful readonly-trail marshaling certifies nonduplicate original slots for every iteration. -/
theorem takeover_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 16) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 184) (buf + 944)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  have headers : ∀ j, j < specs.length → 0 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s =
        .ok (accPtr ACC_MEM_LO specs (j + 1)) s := by
    intro j hj _
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt hj)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hMem : s.mem (accPtr ACC_MEM_LO specs j) = pre.mem (accPtr ACC_MEM_LO specs j) :=
      prep _ (fun h => h.elim (fun lt => Nat.not_lt_of_ge above lt) False.elim)
    refine ⟨hMem, ?_⟩
    apply LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree hMem _ (valid.nextCursor_at hj)
    intro hMarker
    have nd := nonDup_of_marker_on_validInput valid hj hMarker
    let L := originalSlotLayoutOfValid valid
    let idx : OriginalSlotIndex specs := ⟨⟨j, hj⟩, nd⟩
    have window : AccWindow (accPtr ACC_MEM_LO specs j) := by
      refine ⟨L.above idx, ?_⟩
      have := L.fits idx
      dsimp only [L, idx, originalSlotLayoutOfValid] at this
      omega
    have addr : (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (by
        change (accPtr ACC_MEM_LO specs j).toNat + 80 < 2 ^ 64
        have := window.2
        omega)
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply prep x
    unfold inSpan at hit
    rw [addr] at hit
    exact fun h => h.elim (fun lt => by omega) False.elim
  exact vault_trail_nondup (budget := 1928) (mOff := 184) (iOff := 944) (maxTrail := 16)
    (lowBound := 0) valid headers bg sc (by decide) (by decide) (by decide)
    start remaining (Nat.zero_le _) length bound fit run

private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

/-- The compiled liquidation helper checks every trailing marker before its actual syscall. -/
theorem takeover_liquidate_trail_checked
    {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (start : Nat) (fit : start + count.toNat ≤ specs.length)
    (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs start)
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    count.toNat ≤ 16 ∧ ∀ j, ∀ (_ : start ≤ j) (_ : j < start + count.toNat),
      (specs[j]'(by omega)).isDup = false := by
  obtain ⟨buf, s22, bound, bg, sc22, _, _, _, _, run⟩ :=
    takeover_liquidate_prefix room hi windows run
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact takeover_trail_nondup valid prep bg sc22 start count.toNat (by simp) bound fit trailRun
  · have zero : count.toNat = 0 := by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    intro j low high
    omega

/-- Successful syscalls retain callback, linked-program configuration and the caller stack pointer. -/
theorem takeover_call_config {call : CpiCallArgs} {s t : SvmState}
    (run : CpiStep call 0 s t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.stackSp = s.stackSp := by
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t 0 run
  refine ⟨metadata.2.2.2.2.2.2.2.2, ?_, metadata.1⟩
  unfold CpiStep sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run
                rfl

/-- Callback and linked-program configuration, independent of account-memory writes. -/
def TakeoverConfig {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

namespace TakeoverConfig

theorem pureM {α : Type} {m : SolanaM α} (pure : PureM m) : TakeoverConfig m := by
  intro s a t run
  rw [pure s a t run]
  exact ⟨rfl, rfl⟩

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (first : TakeoverConfig m) (second : ∀ a, TakeoverConfig (f a)) : TakeoverConfig (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have ab := first s a u head
  have bc := second a u b t tail
  exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem ite {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
    (left : p → TakeoverConfig m) (right : ¬ p → TakeoverConfig n) :
    TakeoverConfig (if p then m else n) := by
  split
  · exact left ‹p›
  · exact right ‹¬ p›

theorem store8 (p off : Ptr) (value : UInt8) : TakeoverConfig (storeU8 p off value) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem store64 (p off value : Ptr) : TakeoverConfig (storeU64 p off value) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem alloc (size : Ptr) : TakeoverConfig (stackAlloc size) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem write_meta (p a : Ptr) (w sg : UInt8) : TakeoverConfig (writeMeta p a w sg) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem info (p a : Ptr) : TakeoverConfig (writeAccountInfo p a) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem instruction (p k m n d len : Ptr) : TakeoverConfig (writeInstruction p k m n d len) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem seeds (p k : Ptr) (bump : UInt8) : TakeoverConfig (writePvPdaSeeds p k bump) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem syscall (p infos n seeds ns : Ptr) : TakeoverConfig (sysInvokeSignedC p infos n seeds ns) := by
  intro s rc t run
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t rc run
  refine ⟨metadata.2.2.2.2.2.2.2.2, ?_⟩
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run
                rfl

end TakeoverConfig

theorem TakeoverConfig.mulDiv (a b d : UInt64) : TakeoverConfig (Math.mulDiv64 a b d) := by
  intro s q t run
  rcases MathSpecs.mulDiv64_state_eq a b d q s t run with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem TakeoverConfig.mulDivCeil (a b d : UInt64) : TakeoverConfig (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDiv _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)

theorem TakeoverConfig.clock (p : Ptr) : TakeoverConfig (sysGetClock p) := by
  intro s a t run
  unfold sysGetClock at run
  split at run
  · cases run
    exact ⟨rfl, rfl⟩
  · split at run
    · cases run
    · cases run
      exact ⟨rfl, rfl⟩

/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_config {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs :=
  takeover_spot_config_core _room _hi run

theorem takeover_handler_commit_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t :=
  takeover_handler_commit_phases_core room hi run

/-- Parsing and all twelve fixed cursors identify the thirteen nonduplicate entry slots. -/
theorem takeover_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {vault pfl perc fee victim : AccountView}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)
      vault pfl perc fee victim) :
    ∃ b : TxSlotBundle c metas signers ix progId 13,
      (∀ i, b.nonDup i = true) ∧
      [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map b.slotPtr ∧
      entry.count.toNat = metas.length := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans valid.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have vaultEq := congrArg (fun p => p.2.1) fields
  dsimp only at countEq vaultEq
  have count : entry.count.toNat = metas.length := by
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  have enough : 13 ≤ (txAccSpecs c metas signers).length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    rw [count, ← txAccSpecs_length] at le
    exact le
  have e0 : vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := vaultEq
  have c1 := entry.cursor0
  conv at c1 =>
    lhs
    rw [e0]
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  have e1 : entry.amm = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 :=
    (SvmStep.ok.inj c1).1.symm
  have c2 := entry.cursor1
  conv at c2 =>
    lhs
    rw [e1]
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  have e2 : entry.dex = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 :=
    (SvmStep.ok.inj c2).1.symm
  have c3 := entry.cursor2
  conv at c3 =>
    lhs
    rw [e2]
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  have e3 : entry.market = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 :=
    (SvmStep.ok.inj c3).1.symm
  have c4 := entry.cursor3
  conv at c4 =>
    lhs
    rw [e3]
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  have e4 : victim = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 :=
    (SvmStep.ok.inj c4).1.symm
  have c5 := entry.cursor4
  conv at c5 =>
    lhs
    rw [e4]
  rw [valid.nextCursor_at (by omega : 4 < (txAccSpecs c metas signers).length)] at c5
  have e5 : fee = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 :=
    (SvmStep.ok.inj c5).1.symm
  have c6 := entry.cursor5
  conv at c6 =>
    lhs
    rw [e5]
  rw [valid.nextCursor_at (by omega : 5 < (txAccSpecs c metas signers).length)] at c6
  have e6 : entry.mint = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 :=
    (SvmStep.ok.inj c6).1.symm
  have c7 := entry.cursor6
  conv at c7 =>
    lhs
    rw [e6]
  rw [valid.nextCursor_at (by omega : 6 < (txAccSpecs c metas signers).length)] at c7
  have e7 : entry.dexVault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 :=
    (SvmStep.ok.inj c7).1.symm
  have c8 := entry.cursor7
  conv at c8 =>
    lhs
    rw [e7]
  rw [valid.nextCursor_at (by omega : 7 < (txAccSpecs c metas signers).length)] at c8
  have e8 : entry.token = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 :=
    (SvmStep.ok.inj c8).1.symm
  have c9 := entry.cursor8
  conv at c9 =>
    lhs
    rw [e8]
  rw [valid.nextCursor_at (by omega : 8 < (txAccSpecs c metas signers).length)] at c9
  have e9 : pfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 9 :=
    (SvmStep.ok.inj c9).1.symm
  have c10 := entry.cursor9
  conv at c10 =>
    lhs
    rw [e9]
  rw [valid.nextCursor_at (by omega : 9 < (txAccSpecs c metas signers).length)] at c10
  have e10 : entry.auth = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10 :=
    (SvmStep.ok.inj c10).1.symm
  have c11 := entry.cursor10
  conv at c11 =>
    lhs
    rw [e10]
  rw [valid.nextCursor_at (by omega : 10 < (txAccSpecs c metas signers).length)] at c11
  have e11 : perc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 11 :=
    (SvmStep.ok.inj c11).1.symm
  have c12 := entry.cursor11
  conv at c12 =>
    lhs
    rw [e11]
  rw [valid.nextCursor_at (by omega : 11 < (txAccSpecs c metas signers).length)] at c12
  have e12 : entry.feed = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 12 :=
    (SvmStep.ok.inj c12).1.symm
  have markers := entry.markers
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at markers
  let b : TxSlotBundle c metas signers ix progId 13 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using enough
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
          i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by
        omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
      all_goals simp [eq] }
  refine ⟨b, fun _ => rfl, ?_, count⟩
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  rfl

/-- Stack intervals transport the canonical readonly cursor path unchanged. -/
theorem takeover_trail_path_stack {s t : SvmState} {cur : AccountView} {trail : List AccountView}
    (frame : MemStackOr s t (fun _ => False)) (path : TakeoverTrailPath s cur trail) :
    TakeoverTrailPath t cur trail := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | step window cursor tail ih => exact .step window (takeover_cursor_stack frame window cursor) ih

/-- Readonly trail marshaling retains callback and linked-program configuration. -/
theorem takeover_trail_config (cur : AccountView) (metas infos : Ptr) (i count : UInt64) :
    TakeoverConfig (appendTrailReadonlyLoop cur metas infos i count) := by
  induction cur, i using appendTrailReadonlyLoop.induct count with
  | case1 cur i small more ih =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_left more]
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
    apply TakeoverConfig.ite
    · intro _
      exact TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) ih
    · intro _
      exact TakeoverConfig.pureM (PureM.pure ())
  | case2 cur i small done =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())
  | case3 cur i done =>
    rw [appendTrailReadonlyLoop, dite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())

/-- The actual liquidation helper retains callback and linked-program configuration. -/
theorem takeover_liquidate_config (perc trail : AccountView) (accs qty vk count : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiTakeoverLiquidateSigned perc accs qty vk bump trail count) := by
  unfold cpiTakeoverLiquidateSigned
  iterate 10
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

theorem takeover_append_trail_payload {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView} {n : Nat}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < 25) (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (440 + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + 440) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
  obtain ⟨m, i, sc', pay⟩ := vault_trail_append (budget := 1928) (infoBase := 440) (payOff := 1840)
    (maxTotal := 25) bg sc metas infos ne nv bound (by decide) (by decide) (by decide) window rM rI
  exact ⟨m, i, sc', pay (buf + 1840) (Nat.le_refl _)⟩

theorem takeover_liquidate_trail_loop_payload
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 440) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
  obtain ⟨m, i', sc', pay⟩ := vault_trail_loop (budget := 1928) (infoBase := 440) (mOff := 184)
    (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run
  exact ⟨m, i', sc', pay (buf + 1840) (Nat.le_refl _)⟩

theorem takeover_liquidate_finish_payload
    {s v w u t : SvmState} {buf seed vk count : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s 1928 buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length ≤ 25) (nv : views.length ≤ 25)
    (ec : UInt64.ofNat entries.length = 9 + count)
    (vc : UInt64.ofNat views.length = 9 + count)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10 v = .ok () w)
    (seeds : writePvPdaSeeds (buf + 1856) vk bump w = .ok seed u)
    (payload : v.mem (buf + 1840) = IxOp.liquidate)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate := by
  obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish (budget := 1928) (infoBase := 440)
    (payOff := 1840) (payLen := 10) (seedOff := 1856) (maxTotal := 25)
    bg sc metas infos ne nv (by decide) (by decide) (by decide) (by decide) ec vc hdrRun seeds tail
  exact ⟨wire, ok, scU, payU.trans payload⟩

theorem takeover_liquidate_payload_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧ buf.toNat + 1928 = s.stackSp.toNat :=
  takeover_liquidate_payload_wire_core room hi windows trailing trailLength trailPath run

theorem takeover_deposit_tail_payload_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat :=
  takeover_deposit_tail_payload_wire_core room hi windows run

/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_payload_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32))
          (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  apply takeover_deposit_tail_payload_wire room hi _ run
  intro a member
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk

/-- The compiled liquidation wire instantiates the accepted-call relation and its stack budget. -/
theorem takeover_liquidate_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (marketLen : s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1928 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_liquidate_payload_wire room hi
    windows trailing trailLength trailPath run
  let call : CpiCallArgs := ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
  have cfg := takeover_liquidate_config perc trail accs qty vk count bump s () t run
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have binding : ∀ a ∈ takeoverBaseViews s accs ++ trails, ∃ i, a = L.slotPtr i := by
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have step : OriginalSlotCall L call u t :=
    originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have infos : (call.inv u).infos =
      expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0)) ::
      expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8)) ::
      expectedCpiInfosList s (buf + 552)
        ([s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
          s.readU64 (accs + 40), s.readU64 (accs + 48), s.readU64 (accs + 56),
          s.readU64 (accs + 64)] ++ trails) := by
    rw [wire.infos]
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, List.cons_append,
      expectedCpiInfosList, u64_add_assoc, UInt64.reduceAdd]
  have reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) := by
    apply vault_takeover_cpi_default_rejects wire.dataLen _ infos
    · change s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) ≠ 82
      rw [marketLen]
      decide
    · rw [wire.dataPtr]
      exact opcode
  have scratch : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply sc.agreeAccMem hi
    by_cases high : STACK_MEM_HI.toNat ≤ x.toNat
    · exact high
    · exact False.elim (outside (Or.inl (Nat.lt_of_not_ge high)))
  have stack : MathSpecs.StackStep s t 1928 := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    constructor
    · omega
    · omega
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩

/-- Fee checks preserve callback and linked-program configuration. -/
theorem takeover_fee_config (fee : AccountView) (victim mid gap preFee preRaw : Ptr) :
    TakeoverConfig (pvCheckTakeoverFee fee victim mid gap preFee preRaw) := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDivCeil _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)

/-- Allocating the sweep pointer array preserves runtime configuration. -/
theorem takeover_sweep_config (dex pfl auth fee mint dv tok : AccountView) :
    TakeoverConfig (takeoverSweepAccounts dex pfl auth fee mint dv tok) := by
  unfold takeoverSweepAccounts
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The seven-account sweep tail preserves callback and linked-program configuration. -/
theorem takeover_deposit_tail_config (perc dex pfl auth fee mint dv tok : AccountView)
    (amount vk : Ptr) (bump : UInt8) :
    TakeoverConfig (Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump) := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The optional compiled sweep instantiates the same original-slot accepted-call relation. -/
theorem takeover_deposit_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc : AccountView} {accs amount vk : Ptr} {bump : UInt8} {s t : SvmState}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1208 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_deposit_payload_wire room hi windows run
  let call : CpiCallArgs := ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩
  have tail := run
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at tail
  have cfg := takeover_deposit_tail_config _ _ _ _ _ _ _ _ _ _ _ s () t tail
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have binding : ∀ a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)), ∃ i, a = L.slotPtr i := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact slots k hk
  have step : OriginalSlotCall L call u t :=
    originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) := by
    apply vault_deposit_cpi_default_rejects wire.dataLen
    rw [wire.dataPtr]
    exact opcode
  have scratch : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply sc.agreeAccMem hi
    by_cases high : STACK_MEM_HI.toNat ≤ x.toNat
    · exact high
    · exact False.elim (outside (Or.inl (Nat.lt_of_not_ge high)))
  have stack : MathSpecs.StackStep s t 1208 := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    constructor
    · omega
    · omega
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩

/-- The successful compiled handler refines to original-slot calls followed by its counter-only suffix. -/
theorem takeover_handler_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
    handler0, linked0, marketSize, liquidate, feeRun, sweep, finish⟩ :=
    takeover_handler_commit_phases (by
      change 256 ≤ pre.stackSp.toNat
      omega) (by exact Nat.le_of_eq initSp) run
  obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle bounds entry
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11, b.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, ammEq, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq,
    percEq, feedEq⟩ := fixed
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have slot (j : Fin 13) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have window (j : Fin 13) : AccWindow (b.slotPtr j.val) := by
    rw [slot]
    refine ⟨L.above _, ?_⟩
    have := L.fits (idx j)
    omega
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have low0 := prefixStack.1
  have high0 := prefixStack.2
  change pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat at low0
  change s0.stackSp.toNat ≤ pre.stackSp.toNat at high0
  have minimum := b.hLen
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i := by
    intro k member
    have hit : s0.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
          (fun off => s0.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq | eq | eq
    · exact ⟨idx 2, eq.trans dexEq⟩
    · exact ⟨idx 3, eq.trans marketEq⟩
    · exact ⟨idx 4, eq.trans victimEq⟩
    · exact ⟨idx 5, eq.trans feeEq⟩
    · exact ⟨idx 6, eq.trans mintEq⟩
    · exact ⟨idx 7, eq.trans dvEq⟩
    · exact ⟨idx 8, eq.trans tokenEq⟩
    · exact ⟨idx 9, eq.trans pflEq⟩
    · exact ⟨idx 10, eq.trans authEq⟩
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  have countNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have countFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [countNat, txAccSpecs_length]
    omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have original := b.nextCursor_at_cpi hCpi (i := 12) (by omega)
      have current := takeover_cursor_stack prep (window 12) original
      change AccountView.nextCursor (b.slotPtr 12) s0 = .ok (b.slotPtr 13) s0 at current
      rw [feedEq, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)
    prep 13 countFit trailEq room0 hi0 windows liquidate
  let full := mkCanonBundle (progId := progId) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (low : 13 ≤ j.val) (high : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    have nondup := checked.2 j.val low high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have trailLength : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
  have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat (by simpa only [txAccSpecs_length] using countFit) trailNd
  have path : TakeoverTrailPath s0 trail trails := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep
        (takeover_bundle_trail_path full hCpi 13 count.toNat
          (by simpa only [txAccSpecs_length] using countFit) trailNd)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  have marketPtr := fields.2.1
  have readback := takeover_stack_readback (idx 3) Pubkey.zero false cap prep
  have lengthEq := congrArg ByteArray.size readback.2
  simp only [readChainAcctFromSlot_size] at lengthEq
  have lengthWord := UInt64.toNat_inj.mp lengthEq
  change s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
    pre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) at lengthWord
  have marketLen : s0.readU64 (s0.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size := by
    rw [marketPtr, marketEq, lengthWord]
    simpa only [marketEq] using marketSize
  have env0 : CpiAgaveTxStrict progId L s0.cpiHandler := handler0 ▸ env
  have unlinked0 : s0.linkedCalleeProgs = [] := linked0.trans rfl
  obtain ⟨calls1, stack1, handler1, linked1⟩ := takeover_liquidate_calls env0 unlinked0 room0 hi0
    slots checked.1 trailLength path trailSlots marketLen liquidate
  have low1 := stack1.1
  have high1 := stack1.2
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeRun
  have low2 := feeStack.1
  have high2 := feeStack.2
  have vaultSpan : SpanValid v.dataPtr PvOff.size := by
    rw [vEq]
    apply b.slot_dataSpanValid_of_eq (nd 0)
    have len : (b.sPreCpi hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      simpa only [TxSlotBundle.sPreCpi, vEq] using entry.size
    have same := b.sPreCpi_readU64 hCpi (b.slotPtr 0 + ABI.accDataLenOffset)
    simpa using same.symm.trans len
  have vaultData : v.dataPtr = L.dataPtr (idx 0) := by
    rw [vEq]
    simpa only [OriginalSlotLayout.dataPtr, Fin.val_zero] using congrArg AccountView.dataPtr (slot 0)
  rcases sweep with ⟨gained, accs7, u, sweepPrep, deposit⟩ | ⟨noGain, same⟩
  · obtain ⟨sweepFrame, sweepStack, sweepPointers⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config entry.dex pfl entry.auth fee entry.mint entry.dexVault
      entry.token s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have envU : CpiAgaveTxStrict progId L u.cpiHandler := by
      rw [sweepCfg.1, feeCfg.1, handler1]
      exact env0
    have unlinkedU : u.linkedCalleeProgs = [] := by
      rw [sweepCfg.2, feeCfg.2, linked1]
      exact unlinked0
    have sweepSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, u.readU64 (accs7 + k) = L.slotPtr i := by
      intro k member
      have hit : u.readU64 (accs7 + k) ∈
          ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun off => u.readU64 (accs7 + off)) :=
        List.mem_map.mpr ⟨k, member, rfl⟩
      rw [sweepPointers] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with eq | eq | eq | eq | eq | eq | eq
      · exact ⟨idx 2, eq.trans dexEq⟩
      · exact ⟨idx 9, eq.trans pflEq⟩
      · exact ⟨idx 10, eq.trans authEq⟩
      · exact ⟨idx 5, eq.trans feeEq⟩
      · exact ⟨idx 6, eq.trans mintEq⟩
      · exact ⟨idx 7, eq.trans dvEq⟩
      · exact ⟨idx 8, eq.trans tokenEq⟩
    obtain ⟨calls2, stack2, _, _⟩ := takeover_deposit_calls envU unlinkedU (by omega) (by omega)
      sweepSlots deposit
    have high3 := stack2.2
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s3 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_cpi_counter_commit_preserves bounds (idx 0)
      (.seq (.stack prep) (.seq calls1 (.seq (.stack feeFrame) (.seq (.stack sweepFrame) calls2))))
      counterFrame inv
  · subst s3
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s2 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_cpi_counter_commit_preserves bounds (idx 0)
      (.seq (.stack prep) (.seq calls1 (.stack feeFrame))) counterFrame inv

/-- Opcode four preserves the exact receipt enumeration and dead shares, including CPI rollback. -/
theorem vault_compiled_takeover_liq_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 4)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact takeover_handler_commit_preserves bounds env (vault_dispatch_takeover_run parsed read run) inv

/-- Every vault opcode other than deposit and withdrawal preserves the exact committed share ledger. -/
theorem vault_compiled_nonliquidity_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  exact vault_compiled_nonliquidity_preserves_of_takeover bounds env.1
    (fun _ run => takeover_handler_commit_preserves bounds env run inv) opcode inv

/-- Two per-call growth allowances can exceed the portfolio's original slot capacity. -/
theorem takeover_portfolio_repeated_growth_exceeds_original_capacity :
    cpiWritebackDataLen PflOff.size (PflOff.size + MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + MAX_PERMITTED_DATA_INCREASE ∧
    cpiWritebackDataLen (PflOff.size + MAX_PERMITTED_DATA_INCREASE)
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE ∧
    PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat <
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE).toNat := by
  decide

end Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTakeoverCommit."
