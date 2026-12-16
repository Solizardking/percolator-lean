import Percolator.Verify.AbstractShareLedgerOpsE
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
/-- Op 3 preserves the ledger, removing only a successfully closed zero-share receipt. -/
theorem ins_compiled_close_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', (keys' = keys ∨ ∃ rec, insSharesOf c rec = 0 ∧
      keys' = keys.filter (fun x => x != rec) ∧ (¬ InsRecBound progId pool c rec → keys' = keys)) ∧
      InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim (P := fun c' => ∃ keys',
      (keys' = keys ∨ ∃ rec, insSharesOf c rec = 0 ∧
        keys' = keys.filter (fun x => x != rec) ∧ (¬ InsRecBound progId pool c rec → keys' = keys)) ∧
      InsShareLedgerInv progId pool keys' dead c')
    bounds nonempty opcode (fun p op r => ins_dispatch_close_run p op r)
    ⟨keys, Or.inl rfl, inv⟩ fun _ selected => by
      obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ := ins_close_commit_effect bounds selected
      obtain ⟨ledger, other⟩ := ins_close_ledger old post owner size magic zero closed frame inv
      exact ⟨_, Or.inr ⟨rec, by simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero,
        UInt64.reduceToNat], rfl, fun absent => other (fun b => absent ⟨a, old, owner, size, magic, b⟩)⟩, ledger⟩
/-- Successful dispatch of opcode 5 reaches exactly the cancellation handler. -/
theorem ins_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCancelWithdraw input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run
/-- Op 5 preserves the complete share ledger, with the same keys and exact dead-share slack. -/
theorem ins_compiled_cancel_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_cancel_run p op r) inv
    fun _ selected =>
      let ⟨_, _, _, old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
        sharesEq, pending, frame, _⟩ := ins_cancel_commit_effect bounds selected
      ins_cancel_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending frame inv
/-- Successful dispatch of opcode 4 reaches exactly the request handler. -/
theorem ins_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleRequestWithdraw input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run
private theorem peek_readonly {input : Ptr} {s t : SvmState} {v : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok v t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl
/-- Op 4 preserves every pool ledger with exactly the same keys and dead-share slack. -/
theorem ins_compiled_request_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_request_run p op r) inv
    fun _ selected => by
      obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
      cases peek_readonly peek
      obtain ⟨rec, a, a', old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
        sharesEq, pending, delay, frame, _, _⟩ := ins_request_commit_effect bounds handler
      refine ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending
        (fun bound _ => by
          obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec bound
          cases Option.some.inj (old.symm.trans hb)
          exact Nat.ne_of_gt (binding ▸ delay))
        frame inv
/-- The strict compiled-step relation admits cancellation and invalid instructions,
    and both preserve the ledger with exactly the same keys and dead-share amount. -/
theorem ins_noSelf_cancel_or_invalid_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (tokenDistinct : progId ≠ splTokenProgId)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let c' := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    InsCompiledStepNoSelf progId c c' ∧ InsShareLedgerInv progId pool keys dead c' := by
  refine ⟨.execute c metas signers ix hCpi bounds env tokenDistinct, ?_⟩
  rcases opcode with short | cancel | unsupported
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  · by_cases short : ix.size = 0
    · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
      exact inv
    · exact ins_compiled_cancel_preserves bounds (by omega) cancel inv
  · rw [ins_compiled_invalid_eq bounds (Or.inr unsupported)]
    exact inv
/-- Commit frames give exact aggregate queue accounting, including targets outside the tracked pool. -/
theorem insPendingSum_accountFrame {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {rec : Pubkey} (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec)) :
    insPendingSum c' keys + (if rec ∈ keys then insPendingOf c rec else 0) =
      insPendingSum c keys + (if rec ∈ keys then insPendingOf c' rec else 0) := by
  apply insPendingSum_delta inv.receipts.nodup
  intro k hk different
  obtain ⟨a, old, _⟩ := inv.receipts.sound k hk
  obtain ⟨b, post, _, data, _⟩ := frame.present k a different old
  unfold insPendingOf
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, data]
/-- A queue account frame preserves every other account's interpreted pending word. -/
theorem insPendingOf_accountFrame {c post : Chain} {rec k : Pubkey}
    (frame : AgaveAuto.AccountFrame c post (fun x => x = rec)) (different : k ≠ rec) :
    insPendingOf post k = insPendingOf c k := by
  cases old : c.accts k with
  | some a =>
    obtain ⟨a', lookup, _, data, _⟩ := frame.present k a different old
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup lookup, data]
  | none =>
    cases lookup : post.accts k with
    | none => simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
    | some a =>
      have empty := (frame.absent k different old a lookup).2
      simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
      simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead, empty]
/-- Initialization frames every listed receipt, so the aggregate queue is unchanged. -/
theorem ins_compiled_init_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0) (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys =
      insPendingSum c keys :=
  ins_compiled_op_elim (P := fun c' => insPendingSum c' keys = insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_init_run p op r) rfl
    fun _ selected => by
      obtain ⟨fresh, empty, _, frame⟩ := ins_init_commit_effect (trackedPool := pool) bounds policy selected
      refine sumMap_congr fun k member => insPendingOf_accountFrame frame fun eq => ?_
      obtain ⟨a, old, _, size, _⟩ := inv.receipts.sound k member
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
      contradiction
/-- Close removes a zero-pending receipt and preserves the aggregate on the remaining keys. -/
theorem ins_compiled_close_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys' =
        insPendingSum c keys :=
  ins_compiled_op_elim (P := fun c' =>
      ∃ keys', InsShareLedgerInv progId pool keys' dead c' ∧ insPendingSum c' keys' = insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_close_run p op r)
    ⟨keys, inv, rfl⟩ fun _ selected => by
      obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ := ins_close_commit_effect bounds selected
      refine ⟨keys.filter (fun x => x != rec), (ins_close_ledger old post owner size magic zero closed frame inv).1, ?_⟩
      unfold insPendingSum
      rw [sumMap_congr fun k member => insPendingOf_accountFrame frame (bne_iff_ne.mp (List.mem_filter.mp member).2)]
      by_cases member : rec ∈ keys
      · have shares : insSharesOf c rec = 0 := by
          simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero, UInt64.reduceToNat]
        exact sumMap_filter_zero (Nat.eq_zero_of_le_zero (shares ▸ inv.pending_le rec member))
      · have flt : keys.filter (fun x => x != rec) = keys :=
          List.filter_eq_self.mpr fun k hk => bne_iff_ne.mpr fun eq => member (eq ▸ hk)
        rw [flt]
/-- Successful requests bind the actual receipt and the exact instruction amount, including other pools. -/
theorem ins_compiled_request_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {kind : UInt8} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[1]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
        insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, _, _, frame, target, amount⟩ :=
    ins_request_commit_effect bounds run
  have exactAmount : insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, amount]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, exactAmount, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [exactAmount] using insPendingSum_accountFrame inv frame
/-- Successful cancellation binds metadata slot zero and removes exactly its old pending amount. -/
theorem ins_compiled_cancel_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[0]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = 0 ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys +
        (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) = insPendingSum c keys := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, pending, frame, target⟩ :=
    ins_cancel_commit_effect bounds run
  have zero : insPendingOf (commitTx c metas signers t) receiptKey = 0 := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending, UInt64.reduceToNat]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, zero, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [zero, ite_self, Nat.add_zero] using insPendingSum_accountFrame inv frame
private theorem ins_dispatch_match_elim {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {op : UInt8} {handler : Ptr → SolanaM Unit}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = op)
    (dispatchRun : ∀ {n first slice pid s t},
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, slice, pid) s →
      s.readU8 slice.ptr = op → InsuranceModule.dispatch ACC_MEM_LO s = .ok () t → handler ACC_MEM_LO s = .ok () t)
    {Q : Chain → Prop} (hOk : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      Q (commitTx c metas signers t)) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ => Q post := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact ⟨rfl, rfl⟩
  | ok result t =>
    cases result
    exact hOk t (dispatchRun parsed read run)
/-- Request dispatch either rolls back completely or satisfies exact target and amount accounting. -/
theorem ins_compiled_request_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        insPendingOf post receiptKey = (byteArrayReadU64 ix 1).toNat ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) :=
  ins_dispatch_match_elim
    (Q := fun post =>
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        insPendingOf post receiptKey = (byteArrayReadU64 ix 1).toNat ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0))
    bounds nonempty opcode (fun p op r => ins_dispatch_request_run p op r)
    fun _ selected => by
      obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
      cases peek_readonly peek
      exact ins_compiled_request_pendingSum bounds handler inv
/-- Cancellation dispatch either rolls back or clears the actual target, framing every other word. -/
theorem ins_compiled_cancel_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some receiptKey ∧ insPendingOf post receiptKey = 0 ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) = insPendingSum c keys :=
  ins_dispatch_match_elim
    (Q := fun post =>
      let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some receiptKey ∧ insPendingOf post receiptKey = 0 ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) = insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_cancel_run p op r)
    fun _ selected => ins_compiled_cancel_pendingSum bounds selected inv
/-- Slot ticks and other account frames preserve the complete aggregate queue. -/
theorem ins_frame_pendingSum {c c' : Chain} (accounts : c'.accts = c.accts) (keys : List Pubkey) :
    insPendingSum c' keys = insPendingSum c keys :=
  sumMap_congr fun k _ => by simp only [insPendingOf, Chain.acctOrEmpty, accounts]
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."
