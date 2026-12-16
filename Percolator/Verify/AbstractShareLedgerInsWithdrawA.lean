import Percolator.Verify.AbstractShareLedgerInsDepositE
/-! Withdrawal queue accounting and the compiled insurance share ledger.
Before bootstrap dead = 0. The successful first deposit sets dead = nav + DEAD_INS_SHARES,
exactly 1000 at zero NAV. DeadPhase is only an admissibility condition. The transition
proofs fix that exact bootstrap contribution and keep it immutable on every later operation,
including withdrawals, queue operations, administrative operations, rollback and external steps.
-/
namespace Percolator.Verify.AbstractShareLedgerInsWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit Percolator.Verify.TypedModuleMathAndIns
private theorem pending_sum_zero {c : Chain} {keys : List Pubkey}
    (zero : ∀ k ∈ keys, insPendingOf c k = 0) : insPendingSum c keys = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
  exact zero k hk
/-- Exact queue accounting for the authenticated withdrawal target and decoded burn. -/
structure InsWithdrawPending (c post : Chain) (keys : List Pubkey) (pool target rec : Pubkey)
    (burn : Nat) : Prop where
  pending : insPendingOf post rec = if insDelayOf c target = 0 then insPendingOf c rec else insPendingOf c rec - burn
  others : ∀ k ∈ keys, k ≠ rec → insPendingOf post k = insPendingOf c k
  delayed : target = pool → 0 < insDelayOf c pool → insPendingSum post keys + burn = insPendingSum c keys
  instant : target = pool → insDelayOf c pool = 0 → insPendingSum post keys = 0 ∧ insPendingSum c keys = 0
  otherPool : target ≠ pool → insPendingSum post keys = insPendingSum c keys
theorem pending_toNat_sub {delay pending burn : UInt64} (covered : delay ≠ 0 → burn.toNat ≤ pending.toNat) :
    (if delay > 0 then pending - burn else pending).toNat =
      if delay.toNat = 0 then pending.toNat else pending.toNat - burn.toNat := by
  by_cases zero : delay.toNat = 0
  · have eq : delay = 0 := UInt64.toNat_inj.mp zero
    rw [eq]
    rfl
  · have pos : delay > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero zero)
    rw [ite_eq_left pos, ite_eq_right zero]
    exact u64_sub_toNat_noWrap (covered (fun eq => zero (eq ▸ rfl)))
/-- Queue consumption changes only its four queue fields and preserves the exact pending subtraction. -/
theorem ins_commitExitQueue_effect {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size) (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    MemStackOr s t (inSpan (receipt + InsRecOff.pendingWithdrawShares) 40) ∧
      t.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
        (if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_left hc]
    svm_pres_close
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_left hc]
    svm_pres_close
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_right hc]
    svm_pres_close
theorem commitExitQueue_step {β : Type} {receipt : Ptr} {delay burn cap : UInt64}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState} (run : (commitExitQueue receipt delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      MathSpecs.StackStep s u 0 ∧ u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (SpanValid receipt InsRecOff.size → u.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
          if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, queue, tail⟩ := (bind_ok_iff ..).mp run
  have core : SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs := by
    unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
  exact ⟨u, core.1, ⟨core.2.1 ▸ Nat.sub_le _ _, core.2.1 ▸ Nat.le_refl _⟩, core.2.2.1, core.2.2.2,
    fun valid => (ins_commitExitQueue_effect valid queue).2.1, tail⟩
/-- Burns covered by a live receipt leave the reserved dead shares completely untouched. -/
theorem ins_withdraw_exact_dead {progId pool rec : Pubkey} {c : Chain} {keys : List Pubkey}
    {dead burn : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (receipt : InsRecBound progId pool c rec) (covered : burn ≤ insSharesOf c rec) :
    insTotalShares c pool - burn = (insSharesSum c keys - burn) + dead ∧ dead ≤ insTotalShares c pool - burn := by
  have member := inv.receipts.complete rec receipt
  have receiptBound : insSharesOf c rec ≤ insSharesSum c keys := le_sumMap_of_mem member
  have equation := inv.totalShares_eq
  omega
private theorem not_rec_of_pool_size {progId bound : Pubkey} {c : Chain} {target : Pubkey}
    (sz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size) :
    ¬ InsRecBound progId bound c target := by
  rintro ⟨a, lk, _, hsz, _, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lk, hsz] at sz
  exact (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size) sz
private theorem rec_bound_target_eq {progId b1 b2 : Pubkey} {c : Chain} {rec : Pubkey}
    (h1 : InsRecBound progId b1 c rec) (h2 : InsRecBound progId b2 c rec) : b1 = b2 := by
  obtain ⟨a, l1, _, _, _, k1⟩ := h1
  obtain ⟨b, l2, _, _, _, k2⟩ := h2
  cases Option.some.inj (l1.symm.trans l2)
  exact k1.symm.trans k2
/-- Withdrawal readbacks preserve any tracked pool, including a pool other than the withdrawal target. -/
theorem ins_withdraw_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead burn : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (oldPoolSize : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : InsPoolOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveInsPool progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = InsRecOff.size.toNat) (oldReceipt : InsRecBound progId target c rec)
    (created : InsRecBound progId target c' rec) (identity : ∀ k, k ≠ target → k ≠ rec →
      (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) (covered : burn ≤ insSharesOf c rec)
    (total : insTotalShares c' target = insTotalShares c target - burn)
    (changed : insSharesOf c' rec = insSharesOf c rec - burn)
    (pending : insPendingOf c' rec = if insDelayOf c target = 0 then insPendingOf c rec else insPendingOf c rec - burn)
    (queueCovered : insDelayOf c target ≠ 0 → burn ≤ insPendingOf c rec)
    (delay : insDelayOf c' target = insDelayOf c target) :
    InsShareLedgerInv progId pool keys dead c' ∧ InsWithdrawPending c c' keys pool target rec burn := by
  have oldNotRec {b : Pubkey} := not_rec_of_pool_size (progId := progId) (bound := b) oldPoolSize
  have dataSame {k : Pubkey} (nt : k ≠ target) (nr : k ≠ rec) (a : ChainAcct)
      (old : c.accts k = some a) (owner : a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a', post, _, data⟩ := owned k a nt nr old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact data
  have receiptData {k : Pubkey} (mem : k ∈ keys) (nr : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner, _⟩ := inv.receipts.sound k mem
    exact dataSame (fun eq => oldNotRec (eq ▸ inv.receipts.sound k mem)) nr a old owner
  have shares k (mem : k ∈ keys) (nr : k ≠ rec) : insSharesOf c' k = insSharesOf c k :=
    congrArg (fun d => (byteArrayReadU64 d InsRecOff.shares.toNat).toNat) (receiptData mem nr)
  have queues k (mem : k ∈ keys) (nr : k ≠ rec) : insPendingOf c' k = insPendingOf c k :=
    congrArg (fun d => (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData mem nr)
  have receipts k (nr : k ≠ rec) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = target
    · exact eq ▸ iff_of_false (not_rec_of_pool_size poolSize) oldNotRec
    · exact identity k eq nr
  refine ⟨?_, pending, queues, ?_, ?_, ?_⟩
  · by_cases tracked : target = pool
    · subst target
      exact ins_withdraw_ledger inv (live rfl) oldReceipt
        (fun k => if eq : k = rec then eq ▸ iff_of_true created oldReceipt else receipts k eq)
        covered total changed shares pending queues delay
    · have notRec : pool ≠ rec := by
        intro eq
        obtain ⟨a, old, _, size, _⟩ := inv.poolLive
        rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
        change a.data.size = 168 at size
        change a.data.size = 136 at receiptSize
        omega
      obtain ⟨a, old, owner, size, magic⟩ := inv.poolLive
      obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
      have poolData := dataSame (Ne.symm tracked) notRec a old owner
      have listedNotRec k (mem : k ∈ keys) : k ≠ rec := fun eq =>
        tracked (rec_bound_target_eq oldReceipt (inv.receipts.sound rec (eq ▸ mem)))
      exact ins_other_pool_ledger inv ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
        (fun k => if eq : k = rec then eq ▸ iff_of_false
            (fun (r : InsRecBound progId pool c' rec) => tracked (rec_bound_target_eq created r))
            (fun (r : InsRecBound progId pool c rec) => tracked (rec_bound_target_eq oldReceipt r))
          else receipts k eq)
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) poolData)
        (fun k m => shares k m (listedNotRec k m))
        (fun k m => queues k m (listedNotRec k m))
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData)
  · intro tracked positive
    have mem := inv.receipts.complete rec (tracked ▸ oldReceipt)
    have delta := insPendingSum_delta inv.receipts.nodup queues
    have nz : insDelayOf c target ≠ 0 := by
      rw [tracked]
      omega
    have bound := queueCovered nz
    simp only [ite_eq_left mem, ite_eq_right nz] at delta pending
    omega
  · intro tracked disabled
    have oldZero k (mem : k ∈ keys) : insPendingOf c k = 0 :=
      Classical.byContradiction fun nz => inv.pending_delay k mem nz disabled
    have newZero k (mem : k ∈ keys) : insPendingOf c' k = 0 :=
      if eq : k = rec then by rw [eq, pending, tracked, ite_eq_left disabled, oldZero rec (eq ▸ mem)]
      else (queues k mem eq).trans (oldZero k mem)
    exact ⟨pending_sum_zero newZero, pending_sum_zero oldZero⟩
  · intro diff
    exact sumMap_congr fun k m => queues k m fun eq =>
      diff (rec_bound_target_eq oldReceipt (eq ▸ inv.receipts.sound k m))
theorem withdraw_dispatch_step {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {r : Unit} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2) (dispatched : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok r post) : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases r
  exact ins_dispatch_withdraw_run parsed read dispatched
/-- A failed withdrawal handler rolls the complete compiled transaction back. -/
theorem ins_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2) (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok _ _ =>
    have selected := withdraw_dispatch_step bounds nonempty opcode run
    rw [failed] at selected
    contradiction
/-- Rollback preserves receipt enumeration, exact supply slack, and every pending-share bound. -/
theorem ins_compiled_withdraw_revert_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  rw [ins_compiled_withdraw_revert bounds nonempty opcode failed]
  exact inv
open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
theorem withdraw_cpi_external {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation}
    (env : CpiAgaveStrict progId h) (run : h mem call = (0, proposed))
    (length : call.dataLen = 9) (opcode : mem call.dataPtr = 9 ∨ mem call.dataPtr = 25) :
    ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call := by
  constructor
  · intro ⟨w0, w1, w2, w3⟩
    have rejects : defaultCpiHandler mem call = (1, mem) := by
      cases hRes : resolveDefaultCpiInfos mem call with
      | none => simp [defaultCpiHandler, hRes]
      | some resolved =>
        rcases opcode with opcode | opcode
        all_goals simp [defaultCpiHandler, hRes, w0, w1, w2, w3, length, opcode,
          CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
    rw [env.policy.1 mem call (Or.inl ⟨w0, w1, w2, w3⟩), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  · intro system
    have rejects := ins_liquidity_system_rejects system length
      (opcode.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))
    rw [env.policy.1 mem call (Or.inr system), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
theorem peel_unit {β : Type} {a : SolanaM Unit} {f : Unit → SolanaM β}
    {s u t : SvmState} {r : β} (ha : a s = .ok () u) (h : (a >>= f) s = .ok r t) :
    f () u = .ok r t := by
  obtain ⟨⟨⟩, v, hv, hf⟩ := (bind_ok_iff ..).mp h
  rw [ha] at hv
  cases hv
  exact hf
end Percolator.Verify.AbstractShareLedgerInsWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsWithdraw."
