import Percolator.Verify.AbstractShareLedgerVaultTakeoverE
import Percolator.Verify.AbstractShareLedgerVaultDepositG
/-!
Withdrawal execution stages and exact share-ledger accounting.
Full burns close receipts and remove their keys. Partial burns retain the receipt and consume
only the burned part of its pending request. The ledger update below keeps dead shares fixed
and preserves the exact aggregate pending equation in both cases.
The account-check prefix, early queue aggregate update, stack-only NAV validation, receipt
mutations, checked signed invocation, and single-CPI owner frame are proved separately.
The serialized handler-to-commit composition remains outstanding.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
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
theorem withdraw_compiled_cases_core {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      ∃ t, handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
        executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi =
          commitTx c metas signers t := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact Or.inl (by simp only [executeChainTxnWithCpi, dispatched])
  | ok result state =>
    cases result
    exact Or.inr ⟨state, vault_dispatch_withdraw_run parsed read dispatched,
      by simp only [executeChainTxnWithCpi, dispatched]⟩
/-- Every error path rolls back all account changes, including changes before CPI. -/
theorem vault_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (failed : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  rcases withdraw_compiled_cases_core bounds nonempty opcode with rev | ⟨_, ok, _⟩
  · exact rev
  · cases ok.symm.trans failed
/-- Rollback preserves the same keys, exact dead shares, and exact aggregate pending shares. -/
theorem vault_compiled_withdraw_revert_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3)
    (failed : handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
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
  exact vault_closed_not_receipt closed (after.receipts.sound rec (inv.receipts.complete rec receipt))
/-- The real queue delta also covers partial burns and removal of an empty receipt. -/
theorem vault_withdraw_pending_accounting {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum :=
  withdraw_pending_sum nodup member supply changed frame
/-- Every successful queue commit subtracts the burn with natural-number truncation. -/
theorem vault_commit_pending_effect {rData : Ptr} {burn : UInt64} {s t : SvmState}
    (valid : SpanValid rData PvRecOff.size) (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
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
      exact stored ▸ u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hc_1)))
    | have empty : ¬ s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 := by assumption
      have zero : (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat = 0 := by
        change ¬ (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat > 0 at empty
        omega
      simp only [hpost, zero, Nat.zero_sub]
/-- A partial receipt burn writes the remaining shares and consumes exactly the used request. -/
theorem vault_apply_partial_effect {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (valid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (nonzero : remaining ≠ 0)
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
    (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88) (disjoint : spansDisjoint receipt 240 owner 88)
    (run : pvApplyWithdrawReceipt receipt owner 0 burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = 0 ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      t.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧ t.readU64 (owner + ABI.accLamportsOffset) =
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
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (covered : burn ≤ current)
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
theorem vault_withdraw_entry {input : Ptr} {s t : SvmState} (run : handleWithdrawVault input s = .ok () t) :
    ∃ (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs)
      (entry : WithdrawEntry input s a) (slot : UInt64) (u : SvmState), PercolatorVault.getClockSlot s = .ok slot u ∧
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
theorem withdraw_count_pfl_length_core {data n count : Ptr} {pfl : AccountView} {s t : SvmState}
    (run : pvDepositMktCount data pfl n s = .ok count t) :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  all_goals assumption
end Percolator.Verify.AbstractShareLedgerVaultWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdraw."
