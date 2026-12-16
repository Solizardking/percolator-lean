import Percolator.Verify.AbstractShareLedgerVaultB
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
/-- The serialized cancellation handler commits the same pending subtraction to both accounts. -/
theorem vault_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  obtain ⟨vault, receipt, _, _, pid, parsed, rwritable, vowned, vlen, vmagic,
    rowned, rlen, rmagic, binding, effect⟩ :=
    vault_cancel_effect (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run
  obtain ⟨_, count, hv, hr, _, _, hpid, nd0, nd1, nd2⟩ :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseStrict3_ok parsed
  let b : TxSlotBundle c metas signers ix progId 3 :=
    { hB := bounds, hLen := by simpa only [txAccSpecs_length] using count
      hNonDup := fun i _ => match i with
        | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨_ + 3, h⟩ => absurd h (by omega) }
  rw [show vault = b.slotPtr 0 from hv] at vowned vlen vmagic binding effect
  rw [show receipt = b.slotPtr 1 from hr] at rwritable rowned rlen rmagic binding effect
  rw [show pid = b.progIdPtr from hpid] at vowned rowned
  refine vault_queue_commit_of_bundle b (fun _ => rfl)
    rwritable vowned vlen vmagic rowned rlen rmagic binding fun vs rs dj hd => ?_
  obtain ⟨vw, fr, pend, agg⟩ := effect vs rs dj hd
  refine ⟨vw, fr, ?_, by simpa only [TxSlotBundle.dataPtr, pend, UInt64.toNat_zero, Nat.add_zero] using agg⟩
  change (t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.pendingWithdrawShares)).toNat ≤ _
  rw [pend]
  exact Nat.zero_le _
private theorem vault_dispatch_after_parse {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (run : PercolatorVault.dispatch input s = .ok () t) :
    (let op := s.readU8 ix.ptr
    if op == 0 then handleInitVault input s = .ok () t
    else if op == 1 then handleSetVaultMatcher input s = .ok () t
    else if op == 2 then handleDepositVault input s = .ok () t
    else if op == 3 then handleWithdrawVault input s = .ok () t
    else if op == 4 then handleVaultTakeoverLiquidate input s = .ok () t
    else if op == 5 then handleRequestWithdrawVault input s = .ok () t
    else if op == 6 then handleCancelWithdrawVault input s = .ok () t
    else if op == 7 then handleRequestVaultAmmExit input s = .ok () t
    else if op == 8 then handleCancelVaultAmmExit input s = .ok () t
    else if op == 9 then handleSettleMaturedWithdrawVault input s = .ok () t
    else False) := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  have hfail : (SolanaM.fail PErr.invalidInstruction s = .ok () t) ↔ False := by simp [SolanaM.fail]
  simpa only [u64_add_0, apply_ite (fun m : SolanaM Unit => m s = .ok () t), hfail] using tail
/-- Successful opcode 0 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleInitVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 1 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_set_matcher_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 1) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleSetVaultMatcher input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 4 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_takeover_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleVaultTakeoverLiquidate input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 5 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 6 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 6) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 7 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 7) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestVaultAmmExit input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 9 dispatch reaches exactly the permissionless settle handler (Issue #194). -/
theorem vault_dispatch_settle_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 9) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleSettleMaturedWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
/-- Successful opcode 8 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 8) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelVaultAmmExit input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run
private theorem vault_compiled_dispatch_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {op : UInt8} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op) (inv : VaultShareLedgerInv progId vault keys dead c) (step : ∀ t,
      let s0 := serializeTxWithCpi c metas signers ix progId hCpi
      s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = op →
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t)) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact inv
  | ok result t =>
    cases result
    exact step t read run
theorem vault_compiled_handler_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {op : UInt8} {handler : Ptr → SolanaM Unit}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op) (inv : VaultShareLedgerInv progId vault keys dead c)
    (unfoldOp : ∀ {input : Ptr} {s t : SvmState} {n : UInt64} {first : AccountView}
      {slice : LeanSVM.ByteSlice} {pid : Ptr},
      Input.parseIxOnly input s = .ok (n, first, slice, pid) s → s.readU8 slice.ptr = op →
      PercolatorVault.dispatch input s = .ok () t → handler input s = .ok () t)
    (step : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t)) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_dispatch_preserves bounds nonempty opcode inv fun t read run =>
    let parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    step t (unfoldOp parsed read run)
/-- Opcode 6 preserves all vault ledgers with the same keys and exact dead shares. -/
theorem vault_compiled_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 6) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_cancel_run fun _ run =>
    (Classical.choice (vault_cancel_commit_effect bounds run)).preserves inv
/-- Cancellation and invalid instructions preserve the exact enumeration and dead amount. -/
theorem vault_compiled_cancel_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_cancel_preserves bounds (by omega) cancel inv, Or.inr rfl⟩
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv
/-- Trace composition, with successful serialized execution refinement explicitly outstanding. -/
theorem vault_compiled_trace_preserves_share_ledger_of_execute {progId vault : Pubkey}
    (execute : ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler),
      AgaveTxBounds c metas signers ix → CpiAgaveStrict progId hCpi → progId ≠ splTokenProgId →
      ∀ (keys : List Pubkey) (dead : Nat), VaultShareLedgerInv progId vault keys dead c →
      ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧ (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat} (trace : VaultCompiledTraceNoSelf progId c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | @snoc c1 c2 _ step ih =>
    obtain ⟨ks, d, before, stable⟩ := ih
    obtain ⟨ks', d', after, stable'⟩ : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c2 ∧
        (d = 0 ∨ dead' = d) := by
      cases step with
      | execute metas sg ix hCpi bounds env distinct =>
        exact execute c1 metas sg ix hCpi bounds env distinct ks d before
      | external _ distinct _ _ _ run => exact vault_external_step_preserves_share_ledger distinct run before
      | frame accounts => exact vault_frame_step_preserves_share_ledger accounts before
    exact ⟨ks', d', after, dead_stability_trans stable stable'⟩
theorem vault_cpi_mem_eq_of_safe {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl : UInt64} (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (notSystem : ¬ isSystemProgInv s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    {x : Ptr} (safe : ∀ info ∈ (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info = true →
      ¬ cpiAccountWritableByte s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info x) :
    t.mem x = s.mem x := by
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have external := successful_cpi_not_self env.noSelf run
  have frame := (env.policy.2 s.mem proposed _ notToken notSystem external callback).1
  have eq : proposed x = s.mem x := frame x
    (fun info member writable owned inside => safe info member writable (Or.inr ⟨owned, Or.inl inside⟩))
    (fun info member writable inside => safe info member writable (Or.inl inside))
    (fun info member writable owned =>
      ⟨fun inside => safe info member writable (Or.inr ⟨owned, Or.inr (Or.inl inside)⟩),
       fun inside => safe info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inl inside))⟩)⟩)
    (fun info member writable owned zero inside =>
      safe info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inr ⟨zero, inside⟩))⟩))
  rw [writeback x]
  split
  · exact eq
  · rfl
private theorem bind_stack_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {k : Nat} {s t : SvmState}
    (effect : ∀ {q u}, m s = .ok q u → SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u k)
    (run : (m >>= f) s = .ok r t) :
    ∃ q u, m s = .ok q u ∧ SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u k ∧
      f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h := effect head
  exact ⟨q, u, head, h.1, h.2, tail⟩
/-- Fresh NAV validation changes only stack memory, using at most 24 bytes per portfolio leg. -/
theorem vault_nav_stack {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64} (room : 192 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 :=
  Percolator.Verify.AbstractExactVaultSpecFrame.nav_frame room run
theorem vault_nav_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (loadFreshPvNav data pfl perc ctx slot mode >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot mode s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧ f q u = .ok r t :=
  bind_stack_step (vault_nav_stack room hi) run
theorem vault_cursor_choice {β : Type} {f : Ptr → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {cursor : AccountView} {s t : SvmState}
    (run : (if cond then AccountView.nextCursor cursor >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ p, f p s = .ok r t := by
  split at run
  · obtain ⟨p, u, head, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨p, SvmPeel.PureOp.pureM s p u head ▸ tail⟩
  · exact ⟨0, run⟩
theorem vault_cap_choice {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {a b d : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (run : (if cond then pure 0 >>= f else Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f q u = .ok r t := by
  split at run
  · exact ⟨0, s, SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _, run⟩
  · obtain ⟨q, u, _, _, _, frame, step, tail⟩ := SymExec.step_mulDiv64 room run
    exact ⟨q, u, frame, step, tail⟩
theorem mem3 {α : Type} (P : α → Prop) {a b c : α} (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x :=
  List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, List.forall_mem_singleton.mpr hc⟩⟩
theorem mem5 {α : Type} (P : α → Prop) {a b c d e : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) : ∀ x ∈ [a, b, c, d, e], P x :=
  List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, mem3 P hc hd he⟩⟩
theorem mem6 {α : Type} (P : α → Prop) {a b c d e f : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f) : ∀ x ∈ [a, b, c, d, e, f], P x :=
  List.forall_mem_cons.mpr ⟨ha, mem5 P hb hc hd he hf⟩
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
