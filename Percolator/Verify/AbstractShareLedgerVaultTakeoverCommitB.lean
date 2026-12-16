import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitA
namespace Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover
namespace TakeoverAccountEq
theorem trans {a b c : ChainAcct} (ab : TakeoverAccountEq a b) (bc : TakeoverAccountEq b c) : TakeoverAccountEq a c :=
  ⟨bc.owner.trans ab.owner, bc.size.trans ab.size,
    fun off fit out => (bc.bytes off (ab.size ▸ fit) out).trans (ab.bytes off fit out)⟩
theorem byte {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (outside : off < 280 ∨ 296 ≤ off) : byteArrayRead b.data off = byteArrayRead a.data off := by
  by_cases fit : off < a.data.size
  · exact eq.bytes off fit outside
  · simp only [byteArrayRead, eq.size, fit, dite_false]
theorem magic {a b : ChainAcct} (eq : TakeoverAccountEq a b) : byteArrayReadU32 b.data 0 = byteArrayReadU32 a.data 0 :=
  byteArrayReadU32_eq_of_bytes fun i hi => eq.byte (0 + i) (Or.inl (by omega))
theorem word {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (fit : off + 8 ≤ a.data.size) (outside : off + 8 ≤ 280 ∨ 296 ≤ off) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off :=
  byteArrayReadU64_eq_of_bytes fun i hi => eq.bytes (off + i) (by omega) (by omega)
theorem receipt_data {a b : ChainAcct} (eq : TakeoverAccountEq a b)
    (size : a.data.size = PvRecOff.size.toNat) : b.data = a.data := by
  have h152 : PvRecOff.size.toNat = 152 := rfl
  rw [h152] at size
  exact byteArray_ext_of_read_eq eq.size fun off fit => by
    rw [eq.size] at fit
    exact eq.bytes off fit (Or.inl (by omega))
end TakeoverAccountEq
/-- The exact ledger follows from preserved owned fields and exclusion of new receipt magic. -/
theorem takeover_ledger_of_account_fields {progId vault : Pubkey} {c post : Chain} {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId → ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ TakeoverAccountEq a b) ∨ byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, eq⟩ | zero
      · have size : a.data.size = PvRecOff.size.toNat := eq.size.symm.trans bs
        have data := eq.receipt_data size
        exact ⟨a, ha, ao, size, data ▸ bm, data ▸ bv⟩
      · exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) (zero ▸ bm))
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
  apply vault_ledger_of_fields receipts ⟨b, hb, eq.owner.trans ao, eq.size.trans size, eq.magic.trans magic⟩
  · unfold vaultTotalShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalShares.toNat (size ▸ by decide) (by decide)]
  · unfold vaultTotalPendingShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalPendingShares.toNat (size ▸ by decide) (by decide)]
  · exact fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat)
      (receiptData k hk)
  · exact fun k hk => congrArg
      (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat) (receiptData k hk)
  · exact inv
private theorem counter_span_addr {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
  have dp := L.dataPtr_toNat i
  have fits := L.fits i
  rw [u64_add_toNat_noWrap (by
    change (L.dataPtr i).toNat + 280 < 2 ^ 64
    omega), dp]
  rfl
/-- Every counter byte remains inside the vault's immutable original slot window. -/
theorem takeover_counter_in_window {ι : Type} (L : OriginalSlotLayout ι) (i : ι) {x : Ptr}
    (hit : inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : L.inWindow i x := by
  have fits := L.fits i
  unfold inSpan at hit
  rw [counter_span_addr L i] at hit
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
  have op := L.ownerPtr_toNat i
  have lp := L.lengthPtr_toNat i
  have ca := counter_span_addr L i
  have h32 : (32 : Ptr).toNat = 32 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have h16 : (16 : Ptr).toNat = 16 := rfl
  obtain ⟨hOwn, hSz, hByte⟩ := slot_protected_bytes i key executable capacity
    (fun x inside out => takeover_counter_clean vault i frame inside out)
    (fun x hit => not_inSpan_of op ca (Or.inl (by omega)) hit)
    (fun x hit => not_inSpan_of lp ca (Or.inl (by omega)) hit)
  exact ⟨hOwn, hSz, fun off fit outside => hByte off fit
    (fun addr => not_inSpan_pt_of addr ca (by omega))⟩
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
    (calls : TakeoverCalls L progId s t) (capacity : L.Capacity s) (i : ι) (key : Pubkey) (executable : Bool)
    (before : readPubkey s (L.ownerPtr i) ≠ progId) (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  induction calls with
  | stack frame =>
    exact False.elim (before ((takeover_stack_readback i key executable capacity frame).1.symm.trans after))
  | cpi env step reject =>
    exact takeover_one_cpi_assigned_zero i key executable env step capacity reject before after
  | @seq s u t first second ih1 ih2 =>
    by_cases owner : readPubkey u (L.ownerPtr i) = progId
    · rw [(second.owned (first.capacity capacity) i key executable owner).2]
      exact ih1 capacity before owner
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
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) (fun _ => False) :=
    AgaveAuto.accountFrame_of_avoid (pid := progId)
      (s := serializeTxWithCpi c metas signers ix progId hCpi)
      (t := serializeTxWithCpi c metas signers ix progId hCpi)
      bounds rfl (W := fun _ => False) (fun _ _ => rfl) (fun _ _ _ _ _ _ => id)
  apply takeover_ledger_of_account_fields
  · intro k a old _
    obtain ⟨b, post, bo, bd, _⟩ := frame.present k a (by simp) old
    exact ⟨b, post, TakeoverAccountEq.of_data bo bd⟩
  · intro k b post owner
    cases old : c.accts k with
    | none =>
      right
      rw [ByteArray.size_eq_zero_iff.mp (frame.absent k (by simp) old b post).2]
      rfl
    | some a =>
      obtain ⟨d, hd, ho, data, _⟩ := frame.present k a (by simp) old
      obtain rfl := Option.some.inj (post.symm.trans hd)
      exact Or.inl ⟨a, rfl, ho ▸ owner, TakeoverAccountEq.of_data ho data⟩
  · exact inv
/-- Accepted original-slot CPIs and the counter suffix preserve the exact committed share ledger. -/
theorem takeover_cpi_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (counterSlot : OriginalSlotIndex (txAccSpecs c metas signers))
    (calls : TakeoverCalls (txSlotLayout c metas signers ix progId hCpi bounds) progId
      (serializeTxWithCpi c metas signers ix progId hCpi) u) (counter : MemStackOr u t
      (inSpan ((txSlotLayout c metas signers ix progId hCpi bounds).dataPtr counterSlot + PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have capU := calls.capacity cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey pre (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot pre key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) :=
    let keep := calls.owned cap i key exec owner
    (TakeoverAccountEq.of_data keep.1 keep.2).trans (takeover_counter_readback counterSlot i key exec capU counter)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey pre (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 :=
    let eq := takeover_counter_readback counterSlot i key exec capU counter
    eq.magic.trans (calls.assigned_zero cap i key exec before (eq.owner.symm.trans after))
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers pre)
  · exact commitTx_writable_owned_of_slot_rel bounds (fun _ => TakeoverAccountEq.of_data rfl rfl)
      ownedSlot
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨i, same, atS⟩ := commitTx_writable_slot_rel bounds writable post
      by_cases initial : readPubkey pre (L.ownerPtr i) = progId
      · exact Or.inl ⟨_, atS pre, initial, same ▸ ownedSlot i key (c.acctOrEmpty key).executable initial⟩
      · have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        exact Or.inr (same ▸ assignedSlot i key (c.acctOrEmpty key).executable initial final)
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers pre readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact takeover_entry_commit_preserves bounds inv
theorem slot_accWindow {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    AccWindow (L.slotPtr i) := by
  have := L.fits i
  exact ⟨L.above i, by omega⟩
private theorem stack_readU64_dataLen {s v : SvmState} {cur : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur) :
    v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
  have hw := window.2
  have h1 := window.1
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      omega)
  refine readU64_eq_of_memEqRange (by
    rw [addr]
    omega) (fun x hit => frame x ?_)
  unfold inSpan at hit
  rw [addr] at hit
  exact fun h => h.elim (fun lt => by omega) False.elim
theorem takeover_cursor_stack {s v : SvmState} {cur next : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v :=
  LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree
    (frame cur (fun h => h.elim (fun lt => Nat.not_lt_of_ge window.1 lt) False.elim))
    (fun _ => stack_readU64_dataLen frame window) cursor
/-- Successful readonly-trail marshaling certifies nonduplicate original slots for every iteration. -/
theorem takeover_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64} (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 16) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 184) (buf + 944) i count v = .ok () w) :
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
    refine ⟨hMem, LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree hMem
      (fun hMarker => stack_readU64_dataLen prep
        (slot_accWindow (originalSlotLayoutOfValid valid) ⟨⟨j, hj⟩, nonDup_of_marker_on_validInput valid hj hMarker⟩))
      (valid.nextCursor_at hj)⟩
  exact vault_trail_nondup (budget := 1928) (mOff := 184) (iOff := 944) (maxTrail := 16)
    (lowBound := 0) valid headers bg sc (by decide) (by decide) (by decide)
    start remaining (Nat.zero_le _) length bound fit run
def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))
end Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit."
