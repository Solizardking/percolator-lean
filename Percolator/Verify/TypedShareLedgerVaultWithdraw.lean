import Percolator.Verify.TypedShareLedgerVaultTakeover
import Percolator.Verify.TypedShareLedgerVaultDeposit

/-!
Withdrawal execution stages and exact share-ledger accounting.

Full burns close receipts and remove their keys. Partial burns retain the receipt and consume
only the burned part of its pending request. The ledger update below keeps dead shares fixed
and preserves the exact aggregate pending equation in both cases.

The account-check prefix, early queue aggregate update, stack-only NAV validation, receipt
mutations, checked signed invocation, and single-CPI owner frame are proved separately.
The serialized handler-to-commit composition remains outstanding.
-/

namespace Percolator.Verify.TypedShareLedgerVaultWithdraw

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto

/-- Successful opcode 3 dispatch reaches the withdrawal handler. -/
theorem vault_dispatch_withdraw_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 3) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleWithdrawVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

private theorem withdraw_compiled_cases_core {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      ∃ t, handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
        executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi =
          commitTx c metas signers t := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact Or.inl (by simp only [executeChainTxnWithCpi, dispatched])
  | ok result state =>
    cases result
    exact Or.inr ⟨state, vault_dispatch_withdraw_run parsed read dispatched,
      by simp only [executeChainTxnWithCpi, dispatched]⟩

/-- Every error path rolls back all account changes, including changes before CPI. -/
theorem vault_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (failed : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  rcases withdraw_compiled_cases_core bounds nonempty opcode with rev | ⟨_, ok, _⟩
  · exact rev
  · cases ok.symm.trans failed

/-- Rollback preserves the same keys, exact dead shares, and exact aggregate pending shares. -/
theorem vault_compiled_withdraw_revert_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (failed : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rw [vault_compiled_withdraw_revert bounds nonempty opcode failed]
  exact inv

/-- A covered burn preserves the exact dead contribution in the supply equation. -/
theorem vault_withdraw_exact_dead {progId vault rec : Pubkey} {c : Chain} {keys : List Pubkey}
    {dead burn : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec) (covered : burn ≤ vaultSharesOf c rec) :
    vaultTotalShares c vault - burn = (vaultSharesSum c keys - burn) + dead ∧
      dead ≤ vaultTotalShares c vault - burn := by
  have member := inv.receipts.complete rec receipt
  have bound : vaultSharesOf c rec ≤ vaultSharesSum c keys := le_sumMap_of_mem member
  have equation := inv.totalShares_eq
  omega

/-- Closed magic excludes a receipt from the live enumeration, even if its account remains present. -/
theorem vault_closed_not_receipt {progId vault rec : Pubkey} {c : Chain}
    (closed : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ¬ VaultRecBound progId vault c rec := by
  rintro ⟨a, lookup, _, _, magic, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at closed
  have different : MAGIC_CLOSED ≠ MAGIC_PVREC := by decide
  exact different (closed.symm.trans magic)

/-- Keeping a closed receipt in the original keys contradicts the required invariant. -/
theorem vault_closed_precludes_same_keys {progId vault rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec)
    (closed : byteArrayReadU32 (c'.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ¬ VaultShareLedgerInv progId vault keys dead c' := by
  intro after
  exact vault_closed_not_receipt closed
    (after.receipts.sound rec (inv.receipts.complete rec receipt))

/-- The real queue delta also covers partial burns and removal of an empty receipt. -/
theorem vault_withdraw_pending_accounting {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum :=
  withdraw_pending_sum nodup member supply changed frame

/-- The compiled queue update subtracts a partial burn without clearing the remainder. -/
theorem vault_commit_partial_pending {rData : Ptr} {burn : UInt64} {s t : SvmState}
    (valid : SpanValid rData PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (positive : s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (less : burn < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (run : pvCommitExitQueue rData burn s = .ok () t) :
    t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
      s.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn := by
  have notDrained : ¬ burn ≥ s.readU64 (rData + PvRecOff.pendingWithdrawShares) :=
    UInt64.not_le.mpr less
  unfold pvCommitExitQueue at run
  svm_symexec +split run
  all_goals svm_pres_close

/-- A strictly partial queued burn leaves pending shares, rather than clearing them. -/
theorem vault_partial_pending_nonzero {pending burn : Nat} (less : burn < pending) :
    pending - burn ≠ 0 := by
  omega

/-- Every successful queue commit subtracts the burn with natural-number truncation. -/
theorem vault_commit_pending_effect {rData : Ptr} {burn : UInt64} {s t : SvmState}
    (valid : SpanValid rData PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCommitExitQueue rData burn s = .ok () t) :
    MemStackOr s t (inSpan (rData + PvRecOff.pendingWithdrawShares) 40) ∧
      (t.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  unfold pvCommitExitQueue at run
  svm_symexec +split run
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first
    | have stored : t.readU64 (rData + PvRecOff.pendingWithdrawShares) = 0 := by svm_pres_close
      have drained : burn ≥ s.readU64 (rData + PvRecOff.pendingWithdrawShares) := by assumption
      have bound := UInt64.le_iff_toNat_le.mp drained
      rw [stored]
      change 0 = _
      omega
    | have stored : t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
          s.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn := by svm_pres_close
      exact stored ▸ u64_sub_toNat_noWrap
        (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hc_1)))
    | have empty : ¬ s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 := by assumption
      have zero : (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat = 0 := by
        change ¬ (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat > 0 at empty
        omega
      simp only [hpost, zero, Nat.zero_sub]

/-- A partial receipt burn writes the remaining shares and consumes exactly the used request. -/
theorem vault_apply_partial_effect {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (valid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nonzero : remaining ≠ 0)
    (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr receipt + PvRecOff.shares) 64) ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = remaining ∧
      (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  unfold pvApplyWithdrawReceipt at run
  simp only [beq_iff_eq, nonzero, ite_false] at run
  svm_symexec run
  have hLo := hstack.1
  have hHi := hstack.2
  have queue := vault_commit_pending_effect valid (by omega) (by omega) run
  have frame := queue.1
  have before : s₂.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  refine ⟨by svm_frame_close, by svm_pres_close, ?_⟩
  simpa only [before] using queue.2

/-- Full burns clear both ledger words, mark the receipt closed, and refund its lamports. -/
theorem vault_apply_full_effect {receipt owner : AccountView} {burn : UInt64} {s t : SvmState}
    (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (disjoint : spansDisjoint receipt 240 owner 88)
    (run : pvApplyWithdrawReceipt receipt owner 0 burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = 0 ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      t.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
      t.readU64 (owner + ABI.accLamportsOffset) =
        s.readU64 (owner + ABI.accLamportsOffset) + s.readU64 (receipt + ABI.accLamportsOffset) := by
  have data : SpanValid (AccountView.dataPtr receipt) PvRecOff.size :=
    rspan.subspan (off := 88) (subSz := 152) (by decide)
  unfold pvApplyWithdrawReceipt at run
  simp only [beq_self_eq_true, ite_true] at run
  obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
  have zeroFrame := PeelFrameAuto.zeroWords_memStackOr_span (off := 0) (nWords := PvRecOff.size >>> 3)
    data (by decide) zeroRun
  have cleared := (zeroWords_span data (by decide) zeroRun).1
  svm_symexec run
  refine ⟨by svm_frame_close, by svm_pres_close, ?_, ?_, by svm_pres_close, ?_⟩
  · exact (by svm_pres_close : t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) =
      z.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).trans
      (readU64_zero_of_span (off := PvRecOff.shares) data (by decide) cleared)
  · exact (by svm_pres_close : t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      z.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).trans
      (readU64_zero_of_span (off := PvRecOff.pendingWithdrawShares) data (by decide) cleared)
  · have ownBefore : z₁.readU64 (owner + ABI.accLamportsOffset) =
        s.readU64 (owner + ABI.accLamportsOffset) := by svm_pres_close
    have recBefore : z₁.readU64 (receipt + ABI.accLamportsOffset) =
        s.readU64 (receipt + ABI.accLamportsOffset) := by svm_pres_close
    have stored : t.readU64 (owner + ABI.accLamportsOffset) =
        z₁.readU64 (owner + ABI.accLamportsOffset) + z₁.readU64 (receipt + ABI.accLamportsOffset) := by
      svm_pres_close
    rw [stored, ownBefore, recBefore]

/-- Both receipt branches realize the same exact natural-number burn and queue subtraction. -/
theorem vault_receipt_burn_effect {receipt owner : AccountView} {current burn : UInt64}
    {s t : SvmState} (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (disjoint : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (queued : s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) ≤ current)
    (run : pvApplyWithdrawReceipt receipt owner (current - burn) burn s = .ok () t) :
    (t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
      (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
      (current = burn → t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn → t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) =
        s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic)) := by
  have coveredNat := UInt64.le_iff_toNat_le.mp covered
  have difference := u64_sub_toNat_noWrap coveredNat
  have data : SpanValid (AccountView.dataPtr receipt) PvRecOff.size :=
    rspan.subspan (off := 88) (subSz := 152) (by decide)
  by_cases empty : current - burn = 0
  · have equal : current = burn := UInt64.toNat_inj.mp (by
      have zero : (current - burn).toNat = 0 := congrArg UInt64.toNat empty
      rw [difference] at zero
      omega)
    rw [empty] at run
    obtain ⟨_, magic, shares, pending, _, _⟩ := vault_apply_full_effect rspan ospan disjoint run
    have queuedNat := UInt64.le_iff_toNat_le.mp queued
    have equalNat : current.toNat = burn.toNat := congrArg UInt64.toNat equal
    refine ⟨?_, ?_, fun _ => magic, fun ne => False.elim (ne equal)⟩
    · rw [shares, equal]
      simp
    · rw [pending]
      change 0 = _
      omega
  · obtain ⟨_, shares, pending⟩ := vault_apply_partial_effect data room hi empty run
    refine ⟨by rw [shares, difference], pending,
      fun eq => False.elim (empty (by rw [eq, UInt64.sub_self])), fun _ => by svm_pres_close⟩

/-- Successful delayed payout validation covers the entire burn by the pending request. -/
theorem vault_delayed_burn_covered {rData : Ptr} {delay burn live slot payout : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (positive : 0 < delay) (run : pvQueuedPayout rData delay burn live slot s = .ok payout t) :
    burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares) := by
  unfold pvQueuedPayout at run
  rw [ite_eq_left positive] at run
  unfold pvExitCapLimit at run
  svm_symexec run
  all_goals assumption

/-- In delayed mode the aggregate consumes exactly the burn, including a strictly partial request. -/
theorem vault_delayed_pending_delta {total pending burn : Nat}
    (covered : burn ≤ pending) : total - min burn pending = total - burn := by
  rw [Nat.min_eq_left covered]

/-- The fixed account views and checks made before any account mutation. -/
structure WithdrawEntry (input : Ptr) (s : SvmState)
    (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs) (ixMin : UInt64 := 9) where
  count : UInt64
  slice : LeanSVM.ByteSlice
  program : Ptr
  parsed : Input.parseIxOnly input s = .ok (count, a.vault, slice, program) s
  enough : 11 ≤ count ∧ ixMin ≤ slice.len
  cursor0 : AccountView.nextCursor a.vault s = .ok a.receipt s
  cursor1 : AccountView.nextCursor a.receipt s = .ok a.owner s
  cursor2 : AccountView.nextCursor a.owner s = .ok a.destTok s
  cursor3 : AccountView.nextCursor a.destTok s = .ok a.dex s
  cursor4 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  cursor5 : AccountView.nextCursor a.vaultPfl s = .ok a.vaultAuthPda s
  cursor6 : AccountView.nextCursor a.vaultAuthPda s = .ok a.mint s
  cursor7 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  cursor8 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  cursor9 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  markers : ∀ v ∈ [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl,
    a.vaultAuthPda, a.mint, a.dexVault, a.tokProg, a.percProg], s.readU8 v = ABI.nonDupMarker
  vaultWritable : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  receiptWritable : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  ownerWritable : s.readU8 (a.owner + ABI.accIsWritableOffset) ≠ 0
  vaultOwner : accOwner s a.vault = readPubkey s program
  vaultSize : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  vaultMagic : s.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
  receiptOwner : accOwner s a.receipt = readPubkey s program
  receiptSize : s.readU64 (a.receipt + ABI.accDataLenOffset) = PvRecOff.size
  receiptMagic : s.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) = MAGIC_PVREC
  receiptVault : readPubkey s (AccountView.dataPtr a.receipt + PvRecOff.vault) = accKey s a.vault

/-- Successful execution passes the exact account-check prefix and the clock syscall. -/
theorem vault_withdraw_entry {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs)
      (entry : WithdrawEntry input s a) (slot : UInt64) (u : SvmState),
      PercolatorVault.getClockSlot s = .ok slot u ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwNav a entry.count entry.slice slot u = .ok () t := by
  rw [Percolator.Verify.AbstractVaultWithdrawExists.handle_split] at run
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : Percolator.Verify.AbstractVaultWithdrawExists.Accs :=
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n, slice := ix, program := progId, parsed := hparse, enough := hreq,
    cursor0 := hcursor, cursor1 := hcursor_1, cursor2 := hcursor_2, cursor3 := hcursor_3,
    cursor4 := hcursor_4, cursor5 := hcursor_5, cursor6 := hcursor_6, cursor7 := hcursor_7,
    cursor8 := hcursor_8, cursor9 := hcursor_9,
    markers := fun v member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    vaultWritable := by assumption, receiptWritable := by assumption, ownerWritable := by assumption,
    vaultOwner := by assumption, vaultSize := by assumption, vaultMagic := by assumption,
    receiptOwner := by assumption, receiptSize := by assumption, receiptMagic := by assumption,
    receiptVault := by assumption }, slot, u, clock, tail⟩

private theorem withdraw_count_pfl_length_core {data n count : Ptr} {pfl : AccountView} {s t : SvmState}
    (run : pvDepositMktCount data pfl n s = .ok count t) :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  all_goals assumption

/-- Shared queue + fresh NAV + spot alignment decomposition with config and market-count witnesses. -/
theorem withdraw_nav_execution_core
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      MathSpecs.StackStep s v 216 ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.stackSp.toNat ≤ s.stackSp.toNat ∧ 40 ≤ v.stackSp.toNat := by
  have writeLinked (q : SvmState) (p value : UInt64) :
      (q.writeU64 p value).linkedCalleeProgs = q.linkedCalleeProgs := rfl
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwNav
    Percolator.Verify.AbstractVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have navEffect := vault_nav_stack (by
      have := hstack.1
      omega) (by
      have := hstack.2
      omega) navRun
    have navFrame := navEffect.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      have hn1 := u64_sub_toNat_noWrap (a := n) (b := 1) (by
        change 1 ≤ n.toNat
        omega)
      rw [stored]
      apply Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_count_bound _ _ hpvDepositMktCount
      · rw [hn1]
        change n.toNat - 1 ≤ 255
        omega
      · rw [hn1]
        change 10 ≤ n.toNat - 1
        omega
    have spotEffect := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack (by
      have := hstack.1
      have := navEffect.2.1
      omega) (by
      have := hstack.2
      have := navEffect.2.2
      omega) count spotRun
    have loaded : v.readU64 (mCtx + 16) = s₅.readU64 (mCtx + 16) := by svm_pres_close
    have nmBound : (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ 255 := by
      split
      · rw [u64_sub_toNat_noWrap (a := n) (b := 11) enough]
        change n.toNat - 11 ≤ 255
        omega
      · rw [← loaded]
        exact count
    have countFit : 11 + (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ n.toNat := by
      have hn := UInt64.le_iff_toNat_le.mp hreq_3
      simp only [beq_iff_eq] at nmBound ⊢
      rw [u64_add_toNat_noWrap (by
        change 11 + _ < 2 ^ 64
        omega)] at hn
      exact hn
    have prefixStack : MathSpecs.StackStep s v 216 := ⟨by
      have := hstack.1
      have := navEffect.2.1
      omega, by
      have := hstack.2
      have := navEffect.2.2
      omega⟩
    refine ⟨_, _, cap, nav, _, _, v, aligned, by svm_frame_close, ?_, navRun, navEffect.1, prefixStack,
      spotEffect.1, MathSpecs.StackStep.trans (k1 := 216) (k2 := 2080) prefixStack spotEffect.2,
      spotRun, tail, countFit, ?_,
      ⟨s₁, by svm_frame_close, withdraw_count_pfl_length_core hpvDepositMktCount⟩,
      by simp only [hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeU64_cpiHandler],
      by simp only [hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeLinked],
      hstack.2, by
      have := hstack.1
      have := navEffect.2.1
      omega⟩
    · have stored : s₅.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥
            s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then
              s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) := by svm_pres_close
      rw [stored, u64_sub_toNat_noWrap hsub]
      split
      · rename_i ge
        rw [Nat.min_eq_right (UInt64.le_iff_toNat_le.mp ge)]
      · rename_i less
        rw [Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp less)))]
    · intro positive
      first
      | exact ⟨s₁, by svm_frame_close, hcursor⟩
      | have hpos := UInt64.lt_iff_toNat_lt.mp positive
        have nle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
        change 11 ≤ n.toNat at enough
        change n.toNat ≤ 11 at nle
        change 0 < _ at hpos
        omega

/-- The queue aggregate is updated before fresh NAV validation, which has only stack effects. -/
theorem vault_withdraw_nav_execution
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      MathSpecs.StackStep s v 216 ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t := by
  obtain ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    withdraw_nav_execution_core valid enough bound room hi run
  exact ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem ite_unit_tail {β : Type} {c : Prop} [Decidable c] {a : SolanaM Unit}
    {f : SolanaM β} {s t : SvmState} {r : β}
    (h : (if c then (a >>= fun _ => f) else f) s = .ok r t) :
    ∃ u, f u = .ok r t := by
  split at h
  · obtain ⟨_, u, _, tail⟩ := (bind_ok_iff ..).mp h
    exact ⟨u, tail⟩
  · exact ⟨s, h⟩

/-- The withdrawal transfer reaches one checked signed invocation, including trailing markets. -/
theorem vault_withdraw_signed_call {perc : AccountView} {accs vk trail : Ptr}
    {amount count : UInt64} {bump : UInt8} {s t : SvmState}
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, seed, 1⟩ u t := by
  unfold cpiVaultTransfer7 at run
  iterate 8
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 16
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨u, run⟩ := ite_unit_tail (by simpa only [bind_assoc] using run)
  obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
  simp only [show ((1 : UInt8) != 0) = true from rfl, ite_true] at run
  change (do
    let seed ← writePvPdaSeeds (buf + 1136) vk bump
    let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
    SolanaM.require (rc == 0) rc) u = .ok () t at run
  obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨buf, seed, u, signedCall_of_checked tail⟩

/-- A single call is clamped against the unchanged transaction-entry length. -/
theorem withdraw_single_cpi_data_bound {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {proposed : Ptr → UInt8}
    (entry : info.dataLen.toNat = L.origLen i) :
    (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤
      L.capacity i := by
  have fits := L.fits i
  have noWrap : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [entry]
    change L.origLen i + 10240 < 2 ^ 64
    omega
  have sum := u64_add_toNat_noWrap noWrap
  have monotone : info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
    rw [UInt64.le_iff_toNat_le, sum]
    omega
  have bound := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le
    (newLen := memReadU64 proposed (info.infoPtr + 16)) monotone)
  rw [sum, entry] at bound
  exact bound

/-- No callback reallocation premise is needed to protect caller-owned slots in one CPI. -/
theorem withdraw_single_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j ∧ info.dataLen.toNat = L.origLen j)
    (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have external := env.noSelf _ _ _ ok.success
  change readPubkey s (call.inv s).progKeyPtr ≠ progId at external
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds, entry⟩ := binding info member
    have bound (_owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j :=
      withdraw_single_cpi_data_bound entry
    by_cases same : j = i
    · subst j
      obtain ⟨_, regions⟩ := originalSlot_cpi_write_fields binds bound writable
      rcases regions with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · have eq := (memEq32_iff_readPubkey s _ _).mp owned
        rw [binds.2.1, owner] at eq
        exact False.elim (external eq.symm)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl

/-- The successful ledger update keeps the receipt exactly when it retains shares. -/
theorem vault_withdraw_ledger_of_fields {progId vault rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec)
    (covered : burn ≤ vaultSharesOf c rec)
    (live : isLiveVault progId post vault)
    (total : vaultTotalShares post vault = vaultTotalShares c vault - burn)
    (pendingTotal : vaultTotalPendingShares post vault =
      vaultTotalPendingShares c vault - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (cleanShares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf post k = vaultSharesOf c k)
    (cleanPending : ∀ k ∈ keys, k ≠ rec → vaultPendingOf post k = vaultPendingOf c k)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId vault post rec)
    (closed : vaultSharesOf c rec - burn = 0 → ¬ VaultRecBound progId vault post rec) :
    let keys' := if vaultSharesOf c rec - burn = 0 then keys.filter (fun k => k != rec) else keys
    VaultShareLedgerInv progId vault keys' dead post := by
  have member := inv.receipts.complete rec receipt
  have bound : burn ≤ vaultSharesSum c keys :=
    Nat.le_trans covered (le_sumMap_of_mem member)
  have phase : DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares post vault) dead := by
    rw [total]
    exact withdraw_dead_phase inv.phase inv.totalShares_eq bound
  have order : vaultPendingOf post rec ≤ vaultSharesOf post rec := by
    rw [shares, pending]
    exact withdraw_pending_le (inv.pending_le rec member)
  obtain ⟨a, lookup, owner, size, magic⟩ := live
  have owned : (post.acctOrEmpty vault).owner = progId := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
    exact owner
  dsimp only
  split
  · rename_i empty
    have enumeration := inv.receipts.close (closed empty) others
    have zero : vaultSharesOf post rec = 0 := shares.trans empty
    have pendingZero : vaultPendingOf post rec = 0 := Nat.eq_zero_of_le_zero (zero ▸ order)
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_closed_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares zero cleanShares
    · rw [pendingTotal]
      exact withdraw_closed_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq
        pending pendingZero cleanPending
    · intro k hk
      obtain ⟨hk, different⟩ := List.mem_filter.mp hk
      have ne : k ≠ rec := by simpa using different
      rw [cleanShares k hk ne, cleanPending k hk ne]
      exact inv.pending_le k hk
  · rename_i nonempty
    have enumeration : ReceiptEnumeration vaultReceiptLayout progId vault keys post := by
      apply inv.receipts.topup
      intro k
      by_cases same : k = rec
      · subst k
        exact ⟨fun _ => receipt, fun _ => retained nonempty⟩
      · exact others k same
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares cleanShares
    · rw [pendingTotal]
      exact withdraw_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq pending cleanPending
    · intro k hk
      by_cases same : k = rec
      · exact same ▸ order
      · rw [cleanShares k hk same, cleanPending k hk same]
        exact inv.pending_le k hk

/-- Field readback preserves every tracked vault, including a withdrawal from another vault. -/
theorem vault_withdraw_ledger_cases {progId vault target rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (oldSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (postSize : PvOff.size.toNat ≤ (post.acctOrEmpty target).data.size)
    (receipt : VaultRecBound progId target c rec)
    (covered : burn ≤ vaultSharesOf c rec)
    (live : target = vault → isLiveVault progId post target)
    (total : vaultTotalShares post target = vaultTotalShares c target - burn)
    (pendingTotal : vaultTotalPendingShares post target =
      vaultTotalPendingShares c target - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId target post rec)
    (closed : vaultSharesOf c rec - burn = 0 →
      byteArrayReadU32 (post.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead post := by
  have notReceipt {ch : Chain} (sz : PvOff.size.toNat ≤ (ch.acctOrEmpty target).data.size)
      {bound : Pubkey} : ¬ VaultRecBound progId bound ch target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at sz
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) sz
  have recTarget {ch : Chain} (h : VaultRecBound progId target ch rec)
      {bound : Pubkey} (hb : VaultRecBound progId bound ch rec) : bound = target := by
    obtain ⟨a, lookup, _, _, _, binding⟩ := hb
    obtain ⟨b, before, _, _, _, targetBinding⟩ := h
    obtain rfl := Option.some.inj (lookup.symm.trans before)
    exact binding.symm.trans targetBinding
  have postBinding {bound : Pubkey} (boundRec : VaultRecBound progId bound post rec) : bound = target := by
    by_cases empty : vaultSharesOf c rec - burn = 0
    · exact False.elim (vault_closed_not_receipt (closed empty) boundRec)
    · exact recTarget (retained empty) boundRec
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, lookup, owner⟩ := account
    obtain ⟨a', after, _, data⟩ := owned k a notTarget notRec lookup owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup after]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have boundRec := inv.receipts.sound k member
    have notTarget : k ≠ target := fun equal => notReceipt oldSize (equal ▸ boundRec)
    obtain ⟨a, lookup, owner, _⟩ := boundRec
    exact dataSame notTarget notRec ⟨a, lookup, owner⟩
  have cleanShares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultSharesOf post k = vaultSharesOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData member notRec)
  have cleanPending (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultPendingOf post k = vaultPendingOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases equal : k = target
    · exact equal ▸ iff_of_false (notReceipt postSize) (notReceipt oldSize)
    · exact identity k equal notRec
  by_cases tracked : target = vault
  · subst target
    exact ⟨_, vault_withdraw_ledger_of_fields inv receipt covered (live rfl) total pendingTotal
      shares pending receipts cleanShares cleanPending retained (fun e => vault_closed_not_receipt (closed e))⟩
  · have notRec : vault ≠ rec := by
      intro equal
      obtain ⟨a, lookup, _, size, _⟩ := inv.vaultLive
      obtain ⟨b, before, _, recSize, _⟩ := receipt
      obtain rfl := Option.some.inj ((equal ▸ lookup).symm.trans before)
      change a.data.size = 304 at size
      change a.data.size = 152 at recSize
      omega
    obtain ⟨a, lookup, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', after, ownerEq, dataEq⟩ := owned vault a (Ne.symm tracked) notRec lookup owner
    have vaultLive : isLiveVault progId post vault :=
      ⟨a', after, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have vaultData := dataSame (Ne.symm tracked) notRec ⟨a, lookup, owner⟩
    have allReceipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
      by_cases equal : k = rec
      · exact equal ▸ iff_of_false (fun h => tracked (postBinding h).symm)
          (fun h => tracked (recTarget receipt h).symm)
      · exact receipts k equal
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := fun equal =>
      tracked (recTarget receipt (inv.receipts.sound rec (equal ▸ member))).symm
    exact ⟨keys, vault_ledger_of_fields allReceipts vaultLive
      (congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) vaultData)
      (congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) vaultData)
      (fun k member => cleanShares k member (listedNotRec k member))
      (fun k member => cleanPending k member (listedNotRec k member)) inv⟩

/-- Original-slot readback transfers the burn and queue equations through `commitTx`. -/
theorem vault_withdraw_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (pool : TxCommitFrame.SlotReadback b t 0) (rec : TxCommitFrame.SlotReadback b t 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat)
    (recSize : (b.acct 1).data.size = PvRecOff.size.toNat)
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (covered : burn ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat)
    (poolMagic : t.readU32 (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT)
    (total : (t.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn)
    (pendingTotal : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
        min burn (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat)
    (shares : (t.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn)
    (pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - burn)
    (retained : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn ≠ 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey t (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (closed : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn = 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED)
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  have f0 := ConstructiveChainAuto.slotFacts b (by decide : 0 < 11) pool.writable.1
  have f1 := ConstructiveChainAuto.slotFacts b (by decide : 1 < 11) rec.writable.1
  have s0 : (b.acct ⟨0, by decide⟩).data.size = PvOff.size.toNat := poolSize
  have s1 : (b.acct ⟨1, by decide⟩).data.size = PvRecOff.size.toNat := recSize
  have post32 (i : Fin 11) (rb : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU32 (b.dataPtr i.val + off) := by
    rw [rb.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (Nat.le_trans (by omega) rb.span_valid.2),
      UInt64.ofNat_toNat]
  have post64 (i : Fin 11) (rb : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU64 (b.dataPtr i.val + off) := by
    rw [rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (Nat.le_trans (by omega) rb.span_valid.2),
      UInt64.ofNat_toNat]
  have postKey : byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data
      PvRecOff.vault.toNat = readPubkey t (b.dataPtr 1 + PvRecOff.vault) := by
    rw [rec.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (recSize.symm ▸ by decide)
      (Nat.le_trans (by omega) rec.span_valid.2), UInt64.ofNat_toNat]
    rfl
  have oldLookup : c.accts (b.key 1) = some (b.acct 1) :=
    SlotFrameAuto.present_of_data_size_pos (recSize.symm ▸ by decide)
  have oldRec : VaultRecBound progId (b.key 0) c (b.key 1) :=
    ⟨b.acct 1, oldLookup, recOwner, recSize,
      (f1.readU32 PvRecOff.magic (s1.symm ▸ by decide)).symm.trans oldMagic,
      (f1.readPubkey PvRecOff.vault (s1.symm ▸ by decide)).symm.trans oldBinding⟩
  have oldShares := f1.readU64 PvRecOff.shares (s1.symm ▸ by decide)
  have oldPending := f1.readU64 PvRecOff.pendingWithdrawShares (s1.symm ▸ by decide)
  have oldTotal := f0.readU64 PvOff.totalShares (s0.symm ▸ by decide)
  have oldQueue := f0.readU64 PvOff.totalPendingShares (s0.symm ▸ by decide)
  change b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = _ at oldShares
  change b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) = _ at oldPending
  change b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) = _ at oldTotal
  change b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares) = _ at oldQueue
  rw [oldShares] at covered shares retained closed
  rw [oldPending] at pending pendingTotal
  rw [oldTotal] at total
  rw [oldQueue] at pendingTotal
  apply vault_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1) (burn := burn) inv
    (Nat.le_of_eq poolSize.symm) (pool.data_size_eq ▸ poolSize ▸ Nat.le_refl _)
    oldRec covered
  · intro _
    exact ⟨_, pool.lookup, pool.owner_eq.trans poolOwner, pool.data_size_eq.trans poolSize,
      (post32 0 pool PvOff.magic (poolSize.symm ▸ by decide)).trans poolMagic⟩
  · unfold vaultTotalShares
    rw [post64 0 pool PvOff.totalShares (poolSize.symm ▸ by decide)]
    exact total
  · unfold vaultTotalPendingShares vaultPendingOf
    rw [post64 0 pool PvOff.totalPendingShares (poolSize.symm ▸ by decide)]
    exact pendingTotal
  · unfold vaultSharesOf
    rw [post64 1 rec PvRecOff.shares (recSize.symm ▸ by decide)]
    exact shares
  · unfold vaultPendingOf
    rw [post64 1 rec PvRecOff.pendingWithdrawShares (recSize.symm ▸ by decide)]
    exact pending
  · exact identity
  · exact owned
  · intro nonempty
    obtain ⟨magic, binding⟩ := retained nonempty
    exact ⟨_, rec.lookup, rec.owner_eq.trans recOwner, rec.data_size_eq.trans recSize,
      (post32 1 rec PvRecOff.magic (recSize.symm ▸ by decide)).trans magic,
      postKey.trans binding⟩
  · intro empty
    exact (post32 1 rec PvRecOff.magic (recSize.symm ▸ by decide)).trans (closed empty)

/-- Exit-gate validation has no state effects, including when its checked addition succeeds. -/
theorem vault_withdraw_exit_gate_state
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout : UInt64} {s t : SvmState}
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwGate a payout s = .ok () t) : t = s := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwGate pvRequireExitGate at run
  svm_symexec run
  exact hpost

/-- The zero-payout tail performs no CPI and leaves the state unchanged. -/
theorem vault_withdraw_zero_cpi_state
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {mk nm : UInt64} {s t : SvmState}
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a 0 mk nm s = .ok () t) : t = s := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwCpi at run
  simp only [show ¬ (0 : UInt64) > 0 from by decide, ite_false] at run
  exact vault_withdraw_exit_gate_state run

/-- Compiled execution either rolls back or commits the exact successful withdrawal-handler state. -/
theorem vault_compiled_withdraw_cases {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      ∃ t, handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
        executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi =
          commitTx c metas signers t :=
  withdraw_compiled_cases_core bounds nonempty opcode

open Percolator.Verify.TypedShareLedgerVaultTakeover

private theorem bind_det {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s₁ t : SvmState} {r₁ : α} {r₂ : β}
    (hm : m s = .ok r₁ s₁) (h : (m >>= f) s = .ok r₂ t) : f r₁ s₁ = .ok r₂ t := by
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp h
  rw [hm] at h1
  cases h1
  exact h2

private def withdrawBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))

private def withdrawBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0)]

private theorem metas7_bind {β : Type} {f : Unit → SolanaM β} {p : Ptr}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s t : SvmState} {r : β}
    (h : (writeMeta p a0 1 0 >>= fun _ => writeMeta (p + 16) a1 1 0 >>= fun _ =>
      writeMeta (p + 32) a2 0 1 >>= fun _ => writeMeta (p + 48) a3 1 0 >>= fun _ =>
      writeMeta (p + 64) a4 0 0 >>= fun _ => writeMeta (p + 80) a5 1 0 >>= fun _ =>
      writeMeta (p + 96) a6 0 0 >>= f) s = .ok r t) :
    (writeMetasList p [(a0, 1, 0), (a1, 1, 0), (a2, 0, 1), (a3, 1, 0),
      (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)] >>= f) s = .ok r t := by
  simp only [writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at h ⊢
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, hf⟩ := h
  exact ⟨_, _, ⟨(), s1, h1, (), s2, h2, (), s3, h3, (), s4, h4, (), s5, h5, (), s6, h6,
    (), s7, h7, trivial, rfl⟩, hf⟩

private theorem infos7_bind {β : Type} {f : Unit → SolanaM β} {p : Ptr}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s t : SvmState} {r : β}
    (h : (writeAccountInfo p a0 >>= fun _ => writeAccountInfo (p + 56) a1 >>= fun _ =>
      writeAccountInfo (p + 112) a2 >>= fun _ => writeAccountInfo (p + 168) a3 >>= fun _ =>
      writeAccountInfo (p + 224) a4 >>= fun _ => writeAccountInfo (p + 280) a5 >>= fun _ =>
      writeAccountInfo (p + 336) a6 >>= f) s = .ok r t) :
    (writeInfosList p [a0, a1, a2, a3, a4, a5, a6] >>= f) s = .ok r t := by
  simp only [writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at h ⊢
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, hf⟩ := h
  exact ⟨_, _, ⟨(), s1, h1, (), s2, h2, (), s3, h3, (), s4, h4, (), s5, h5, (), s6, h6,
    (), s7, h7, trivial, rfl⟩, hf⟩

private theorem withdraw_transfer7_prefix_cfg
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    ∃ buf s17,
      count.toNat ≤ 8 ∧
      CpiScratchBudget s 1208 buf ∧
      CpiScratchFrame buf s.stackSp s s17 ∧
      CpiStaging.CfgKept s s17 ∧
      MetasReady s17 (buf + 40) (withdrawBaseEntries s accs) ∧
      InfosReady s s17 (buf + 280) (withdrawBaseViews s accs) ∧
      BytesReady s17 (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty) ∧
      (do
        if 0 < count then
          appendTrailReadonlyLoop trail ((buf + 40) + 112) ((buf + 280) + 392) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) s17 = .ok () t := by
  unfold cpiVaultTransfer7 at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true required.1)
  have same : z = s := required.2
  subst z
  iterate 7
    rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  let buf := s.stackSp - 1208
  have h1208 : (1208 : UInt64).toNat = 1208 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h280 : (280 : UInt64).toNat = 280 := rfl
  have h1120 : (1120 : UInt64).toNat = 1120 := rfl
  obtain ⟨hAlloc, bg, sc0⟩ := CpiScratchBudget.alloc_frame (s := s) (reserve := 1208) rfl
    ⟨by omega, hi⟩ (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have run := bind_det hAlloc run
  obtain ⟨s2, hOp, sc2, brIx2, _⟩ := bg.op_u64_seq sc0 1120 IxOp.withdrawCollateral qty (by decide)
  obtain ⟨sM, hM⟩ := writeMetasList_ok (withdrawBaseEntries s accs) (buf + 40) s2
  obtain ⟨sI, hI⟩ := writeInfosList_ok (withdrawBaseViews s accs) (buf + 280) sM
  have run := bind_det hOp (by simpa only [bind_assoc, u64_add_assoc, UInt64.reduceAdd] using run)
  have run := bind_det hM (metas7_bind (by
    simpa only [u64_add_assoc, UInt64.reduceAdd, bind_assoc] using run))
  have run := bind_det hI (infos7_bind (by
    simpa only [u64_add_assoc, UInt64.reduceAdd, bind_assoc] using run))
  have baseWindows : ∀ a ∈ withdrawBaseViews s accs, AccWindow a := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact windows k hk
  have mFit := bg.fit (k := 40) (w := 16 * (withdrawBaseEntries s accs).length) (by
    simp [withdrawBaseEntries])
  have iFit := bg.fit (k := 280) (w := 56 * (withdrawBaseViews s accs).length) (by
    simp [withdrawBaseViews])
  have scM := sc2.step_writeMetasList mFit hM
  have scI := scM.step_writeInfosList iFit hi baseWindows hI
  have mReady := MetasReady.of_write (Nat.le_trans mFit.2 hi) hM
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iFit.2 hi)
    baseWindows (scM.agreeAccMem hi) hI
  have mLen : (withdrawBaseEntries s accs).length = 7 := by simp [withdrawBaseEntries]
  have iLen : (withdrawBaseViews s accs).length = 7 := by simp [withdrawBaseViews]
  have mReadyI := mReady.preserve iSpec.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [bg.off_toNat (k := 40) (by decide), h40, mLen] at hx
    rw [bg.off_toNat (k := 280) (by decide), h280, iLen] at hy
    omega)
  have mOut := (writeMetasList_ok_spec _ _ _ _ (Nat.lt_of_le_of_lt mFit.2 s.stackSp.toNat_lt) hM).2.2.2.2.2.2
  have payloadI := brIx2.preserveSpan2 bg (k2 := 40) (k3 := 280) (w1 := 9) (w2 := 16 * 7)
    (w3 := 56 * 7) (by decide) (by decide) (by decide) (by simp [u64ToLeBytes])
    (Or.inr (by decide)) (Or.inr (by decide)) (mLen ▸ mOut) (iLen ▸ iSpec.2.2.2.2.2.2.2)
  have hOpCfg : CpiStaging.CfgKept s s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    have h1' : CpiStaging.CfgKept { s with stackSp := buf } s1 := by
      cases h1
      exact ⟨rfl, rfl, rfl⟩
    exact (CpiStaging.CfgKept.storeU64 h2).trans (h1'.trans ⟨rfl, rfl, rfl⟩)
  have cfgI := (CpiStaging.CfgKept.writeInfosList _ _ hI).trans
    ((CpiStaging.CfgKept.writeMetasList _ _ hM).trans hOpCfg)
  exact ⟨buf, sI, bound, bg, scI, cfgI, mReadyI, ⟨Nat.le_trans iFit.2 hi, iSpec.2.2.2.2.2.2.1⟩,
    payloadI, by simpa only [u64_add_assoc, UInt64.reduceAdd,
      show ((1 : UInt8) != 0) = true from rfl, ite_true, gt_iff_lt] using run⟩

private theorem withdraw_wire_trail_core
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    let buf := s.stackSp - 1208
    ∃ u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      (count = 0 → CpiStaging.CfgKept s u) ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
  obtain ⟨buf, s17, _, bg, sc22, cfg17, mReady22, iReady, payloadBase, run⟩ :=
    withdraw_transfer7_prefix_cfg room hi windows run
  have lengthE : (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      7 + count.toNat := by
    simp only [List.length_append, List.length_map, withdrawBaseEntries, List.length_cons,
      List.length_nil, trailLength]
  have lengthV : (withdrawBaseViews s accs ++ trails).length = 7 + count.toNat := by
    simp only [List.length_append, withdrawBaseViews, List.length_map, List.length_cons,
      List.length_nil, trailLength]
  have castLength : UInt64.ofNat (7 + count.toNat) = 7 + count :=
    (UInt64.ofNat_add 7 count.toNat).trans (congrArg (7 + ·) (UInt64.ofNat_toNat))
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40)
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 280) (withdrawBaseViews s accs ++ trails))
      (payload : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty))
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
        perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
        CpiScratchFrame buf s.stackSp s u ∧
        CpiStaging.CfgKept v u ∧
        u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
          IxOp.withdrawCollateral := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish (budget := 1208) (infoBase := 280)
      (payOff := 1120) (payLen := 9) (seedOff := 1136) (maxTotal := 15)
      bg scV mf ifinal (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (lengthE ▸ castLength) (lengthV ▸ castLength) hdrRun seeds tail
    have byteV : v.mem (buf + 1120) = IxOp.withdrawCollateral := by
      have h0 := payload.2
      change v.mem (buf + 1120) :: _ = IxOp.withdrawCollateral :: _ at h0
      exact (List.cons.inj h0).1
    have cfg := (CpiStaging.CfgKept.writePdaSigner3 seeds).trans (CpiStaging.CfgKept.writeInstruction hdrRun)
    exact ⟨u, wire, ok, scU, cfg, by rw [wire.dataPtr, payU, byteV]⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, bytesV⟩ := vault_trail_loop (budget := 1208) (infoBase := 280)
      (mOff := 152) (iOff := 672) (payOff := 1120) (nBase := 7) (maxTrail := 8)
      bg sc22 mReady22 iReady (by simp [withdrawBaseEntries]) (by simp [withdrawBaseViews])
      (by decide) trailing (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength)
      rfl rfl (by decide) (by decide) (by decide) trailPath trailRun
    obtain ⟨u, wire, ok, scU, _, opU⟩ := finish scV mf ifinal
      (payloadBase.of_eqOn fun x hx => bytesV x hx.1) run
    rw [bg.bufEq] at wire ok scU opU
    exact ⟨u, wire, ok, scU, fun hc =>
      False.elim ((by decide : ¬ (0 : UInt64) < 0) (hc ▸ positive)), opU⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire, ok, scU, cfgU, opU⟩ := finish sc22
      (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payloadBase run
    rw [bg.bufEq] at wire ok scU opU
    exact ⟨u, wire, ok, scU, fun _ => cfgU.trans cfg17, opU⟩

/-- Decode the PDA-signed seven-account withdrawal transfer and its exact staging frame. -/
theorem withdraw_cpi_decode {s t : SvmState}
    {program dex pfl pda token mint dexVault tokenProgram : AccountView}
    {accs amount vk trail : UInt64} {bump : UInt8}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, pda, token, mint, dexVault, tokenProgram], WireAuto.CpiBufAuto.inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = pda ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.withdrawCollateral amount vk bump 1 trail 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let L := Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout buf dex pfl pda token mint dexVault tokenProgram
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ L.entries L.views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      Percolator.Verify.AbstractVaultWithdrawCpi.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf L
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)) := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact AccWindow.of_inAccMem88 (by simp_all)
  have room1209 : 1209 ≤ s.stackSp.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp nz
    change 1208 < s.stackSp.toNat at this
    omega
  obtain ⟨u, wire, signed, scratch, cfg, op⟩ := withdraw_wire_trail_core room1209 room.2 windows
    (by decide) (by rfl) (TakeoverTrailPath.nil trail) run
  have t0 : s.readU64 accs = dex := by simpa only [u64_add_0] using table.1
  have eEq : withdrawBaseEntries s accs ++ ([] : List AccountView).map (fun a => (a, 0, 0)) =
      L.entries := by
    simp [withdrawBaseEntries, L, Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout,
      Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, t0, table.2.1, table.2.2.1,
      table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2]
  have vEq : withdrawBaseViews s accs ++ [] = L.views := by
    simp [withdrawBaseViews, L, Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout,
      t0, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
      table.2.2.2.2.2.1, table.2.2.2.2.2.2]
  rw [eEq, vEq] at wire
  change SignedCpiCallSpec L.call u t at signed
  change u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral at op
  have h1208 : (1208 : UInt64).toNat = 1208 := rfl
  have hb : buf.toNat = s.stackSp.toNat - 1208 :=
    h1208 ▸ u64_sub_toNat_noWrap (h1208 ▸ room.1)
  have low : buf.toNat ≤ s.stackSp.toNat := by omega
  have spEq : u.stackSp.toNat = buf.toNat := congrArg UInt64.toNat scratch.sp
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (spEq ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (spEq ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg rfl, op, frame⟩

/-- Every successful iteration extends the two arrays inside the 15-account scratch layout. -/
theorem withdraw_trail_loop_wire
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 280) views)
    (ne : entries.length = 7 + i.toNat) (nv : views.length = 7 + i.toNat)
    (countBound : count.toNat ≤ 8) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 152) (buf + 672) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 280) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + 1120).toNat ≤ x.toNat → w.mem x = v.mem x :=
  vault_trail_loop (budget := 1208) (infoBase := 280) (mOff := 152) (iOff := 672)
    (payOff := 1120) (nBase := 7) (maxTrail := 8)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run

/-- Shared prefix of `cpiVaultTransfer7` before the optional trailing-account loop. -/
theorem withdraw_transfer7_prefix
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    ∃ buf s17,
      count.toNat ≤ 8 ∧
      CpiScratchBudget s 1208 buf ∧
      CpiScratchFrame buf s.stackSp s s17 ∧
      MetasReady s17 (buf + 40) (withdrawBaseEntries s accs) ∧
      InfosReady s s17 (buf + 280) (withdrawBaseViews s accs) ∧
      BytesReady s17 (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty) ∧
      (do
        if 0 < count then
          appendTrailReadonlyLoop trail ((buf + 40) + 112) ((buf + 280) + 392) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) s17 = .ok () t := by
  obtain ⟨buf, s17, h1, h2, h3, _, h4, h5, h6, h7⟩ :=
    withdraw_transfer7_prefix_cfg room hi windows run
  exact ⟨buf, s17, h1, h2, h3, h4, h5, h6, h7⟩

/-- Successful withdrawal marshals the seven base accounts and all eight possible trailing accounts. -/
theorem withdraw_cpi_wire_trail
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
  obtain ⟨u, h1, h2, h3, _, h4⟩ :=
    withdraw_wire_trail_core room hi windows trailing trailLength trailPath run
  exact ⟨_, u, h1, h2, h3, h4⟩


private theorem withdraw_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  intro info member
  obtain ⟨a, ha, eqInfo, hPtr⟩ := CpiCommitted.infoMember p views room member
  obtain ⟨i, rfl⟩ := slots a ha
  rw [eqInfo]
  refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · have h16 : (16 : UInt64).toNat = 16 := rfl
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
    have fit16 : info.infoPtr.toNat + 16 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap fit16, h16]
    omega
  · simpa only [expectedCpiInfo, OriginalSlotLayout.lamportsPtr,
      u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using lengths i


/-- Decode every withdrawal info against the immutable serialized transaction layout. -/
theorem withdraw_cpi_decode_trail {ι : Type} {L : OriginalSlotLayout ι}
    {perc trail : AccountView} {accs amount vk nExtra : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : nExtra.toNat ≤ 8) (trailLength : trails.length = nExtra.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail nExtra s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral ∧
      ∀ info ∈ ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).infos,
        ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  have window {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
    obtain ⟨i, rfl⟩ := slot
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch, opcode⟩ := withdraw_cpi_wire_trail room hi
    (fun k hk => window (slots k hk)) trailing trailLength trailPath run
  refine ⟨buf, u, wire, ok, scratch, opcode, ?_⟩
  rw [wire.infos]
  apply withdraw_expected_infos_bind lengths wire.infosEnd
  intro a member
  rcases List.mem_append.mp member with base | extra
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
    exact slots k hk
  · exact trailSlots a extra

/-- The withdrawal opcode cannot be SPL MintTo when the first resolved account is the Core dex. -/
theorem withdraw_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral)
    (dexNot82 : ∀ dex rest, resolveDefaultCpiInfos mem inv = some (dex :: rest) → dex.dataLen ≠ 82) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length]
        cases resolved with
        | nil => rfl
        | cons dex rest =>
          cases rest with
          | nil => rfl
          | cons dst tail =>
            cases tail with
            | nil => rfl
            | cons auth tail => simp -zeta [validMintSize, dexNot82 dex _ hRes]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl

/-- A newly assigned account cannot become a live receipt through the withdrawal callback. -/
theorem withdraw_cpi_assigned_not_receipt {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler) (ok : SignedCpiCallSpec call s t)
    (dexNot82 : ∀ dex rest,
      resolveDefaultCpiInfos s.mem (call.inv s) = some (dex :: rest) → dex.dataLen ≠ 82)
    (length : (call.inv s).dataLen = 9)
    (opcode : s.mem (call.inv s).dataPtr = IxOp.withdrawCollateral)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 ≠ MAGIC_PVREC := by
  have zero := vault_external_cpi_assigned_zero env ok (withdraw_cpi_default_rejects length opcode dexNot82)
    member writable owned ownerFit lengthFit dataFit before after
  rw [zero]
  decide

end Percolator.Verify.TypedShareLedgerVaultWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultWithdraw."
