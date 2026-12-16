import Percolator.Verify.AbstractShareLedgerOpsH
import LeanSVM.Verify.TxForward
/-!
Insurance share-ledger algebra for deposit and withdrawal readbacks.
These lemmas retain all zero-share receipts in a virgin ledger. The receipt enumeration
is extended only when the deposited receipt is absent. Handler-to-chain refinements
must supply the readback and receipt-identity facts explicitly.
-/
namespace Percolator.Verify.AbstractShareLedgerIns
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
private theorem mk_ins_inv {progId pool : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c) (live : isLiveInsPool progId c pool)
    (total : insTotalShares c pool = insSharesSum c keys + dead)
    (phase : DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c pool) dead)
    (pending_le : ∀ k ∈ keys, insPendingOf c k ≤ insSharesOf c k)
    (pending_delay : ∀ k ∈ keys, insPendingOf c k ≠ 0 → insDelayOf c pool ≠ 0) :
    InsShareLedgerInv progId pool keys dead c := by
  have ⟨a, post, owner, _⟩ := live
  exact ⟨receipts, ⟨a, post⟩, AgaveAuto.acctOrEmpty_eq_of_lookup post ▸ owner,
    live, total, phase, pending_le, pending_delay⟩
/-- Insert a deposited receipt once, retaining every previously enumerated receipt. -/
def depositKeys (rec : Pubkey) (keys : List Pubkey) : List Pubkey :=
  if rec ∈ keys then keys else rec :: keys
private theorem mem_depositKeys {k rec : Pubkey} {keys : List Pubkey}
    (member : k ∈ depositKeys rec keys) (ne : k ≠ rec) : k ∈ keys := by
  unfold depositKeys at member
  split at member
  · exact member
  · exact (List.mem_cons.mp member).resolve_left ne
/-- Creating or topping up one receipt has the same enumeration update. -/
theorem deposit_receipts {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c) (created : InsRecBound progId pool c' rec)
    (others : ∀ k, k ≠ rec → (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k)) :
    ReceiptEnumeration insReceiptLayout progId pool (depositKeys rec keys) c' := by
  by_cases h : rec ∈ keys
  · simpa [depositKeys, h] using receipts.topup fun k =>
      if eq : k = rec then eq ▸ iff_of_true created (receipts.sound rec h) else others k eq
  · simpa [depositKeys, h] using receipts.fresh h created others
/-- A virgin supply forces the complete sum, and hence every listed receipt share, to zero. -/
theorem virgin_receipt_zero {progId pool : Pubkey} {c : Chain} {keys : List Pubkey}
    (inv : InsShareLedgerInv progId pool keys 0 c) {rec : Pubkey} (member : rec ∈ keys) :
    insSharesOf c rec = 0 := by
  have totalZero : insTotalShares c pool = 0 := inv.phase.elim (·.2) fun h => absurd h (by decide)
  have bound := le_sumMap_of_mem (f := insSharesOf c) member
  have sum := inv.totalShares_eq
  dsimp only [insSharesSum] at sum
  omega
/-- The sum update uses one key list for fresh receipts, top-ups, and virgin deposits. -/
theorem deposit_share_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} {minted : Nat} (nodup : keys.Nodup)
    (changed : insSharesOf c' rec = (if rec ∈ keys then insSharesOf c rec else 0) + minted)
    (others : ∀ k ∈ keys, k ≠ rec → insSharesOf c' k = insSharesOf c k) :
    insSharesSum c' (depositKeys rec keys) = insSharesSum c keys + minted := by
  by_cases h : rec ∈ keys
  · have := sumMap_replace nodup h others
    simp only [depositKeys, h, ite_true, insSharesSum] at changed ⊢
    omega
  · have := sumMap_congr fun k m => others k m fun eq => h (eq ▸ m)
    simp only [depositKeys, h, ite_false, insSharesSum, List.map_cons, List.sum_cons] at changed ⊢
    omega
/-- Deposit readbacks preserve the ledger, including pre-existing zero-share receipts at zero supply. -/
theorem ins_deposit_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead minted nav amount : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c) (live : isLiveInsPool progId c' pool)
    (created : InsRecBound progId pool c' rec)
    (identity : ∀ k, k ≠ rec → (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (changed : insSharesOf c' rec = (if rec ∈ keys then insSharesOf c rec else 0) + minted)
    (shares : ∀ k ∈ keys, k ≠ rec → insSharesOf c' k = insSharesOf c k)
    (pending : insPendingOf c' rec = if rec ∈ keys then insPendingOf c rec else 0)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k)
    (delay : insDelayOf c' pool = insDelayOf c pool)
    (pricing : (insTotalShares c pool = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧
        minted = amount - DEAD_INS_SHARES.toNat ∧ insTotalShares c' pool = nav + amount) ∨
      (0 < insTotalShares c pool ∧ insTotalShares c' pool = insTotalShares c pool + minted)) :
    ∃ dead', InsShareLedgerInv progId pool (depositKeys rec keys) dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead := by
  have oldSum := inv.totalShares_eq
  have sum := deposit_share_sum inv.receipts.nodup changed shares
  have ⟨dead', total, phase, fixed, exactDead⟩ : ∃ dead',
      insTotalShares c' pool = insSharesSum c' (depositKeys rec keys) + dead' ∧
      DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c' pool) dead' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead := by
    rcases pricing with ⟨z, hlt, hm, htot⟩ | ⟨hpos, htot⟩
    · exact ⟨nav + DEAD_INS_SHARES.toNat, by omega, Or.inr (by omega), Or.inl (by omega),
        by simp only [deadAfterDeposit, z, ite_true]⟩
    · have := deadPhase_supply_positive inv.phase hpos
      exact ⟨dead, by omega, Or.inr this, Or.inr rfl, (deadAfterDeposit_later (by omega)).symm⟩
  refine ⟨dead', mk_ins_inv (deposit_receipts inv.receipts created identity) live total phase ?_ ?_, fixed, exactDead⟩
  · intro k hk
    by_cases eq : k = rec
    · subst k
      rw [changed, pending]
      by_cases old : rec ∈ keys
      · simpa only [ite_eq_left old] using Nat.le_trans (inv.pending_le rec old) (Nat.le_add_right _ _)
      · simp only [ite_eq_right old, Nat.zero_le]
    · have old := mem_depositKeys hk eq
      rw [shares k old eq, pendingOthers k old eq]
      exact inv.pending_le k old
  · intro k hk nz
    rw [delay]
    by_cases eq : k = rec
    · subst k
      by_cases old : rec ∈ keys
      · exact inv.pending_delay rec old (by simpa only [pending, ite_eq_left old] using nz)
      · exact absurd (by simpa only [pending, ite_eq_right old] using nz) (by simp)
    · have old := mem_depositKeys hk eq
      exact inv.pending_delay k old (pendingOthers k old eq ▸ nz)
/-- A withdrawal covered by the receipt burns exactly the same amount from the complete sum. -/
theorem ins_withdraw_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead burn : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c) (live : isLiveInsPool progId c' pool)
    (oldReceipt : InsRecBound progId pool c rec)
    (identity : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k) (covered : burn ≤ insSharesOf c rec)
    (total : insTotalShares c' pool = insTotalShares c pool - burn)
    (changed : insSharesOf c' rec = insSharesOf c rec - burn)
    (shares : ∀ k ∈ keys, k ≠ rec → insSharesOf c' k = insSharesOf c k)
    (pending : insPendingOf c' rec = if insDelayOf c pool = 0 then insPendingOf c rec else insPendingOf c rec - burn)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k)
    (delay : insDelayOf c' pool = insDelayOf c pool) :
    InsShareLedgerInv progId pool keys dead c' := by
  have member := inv.receipts.complete rec oldReceipt
  have sum := withdraw_share_sum inv.receipts.nodup member inv.totalShares_eq covered changed shares
  refine mk_ins_inv (inv.receipts.topup identity) live (total.trans sum)
    (inv.phase.elim (fun v => Or.inl ⟨v.1, by omega⟩) Or.inr) ?_ ?_
  · intro k hk
    by_cases eq : k = rec
    · subst k
      rw [pending, changed]
      by_cases dis : insDelayOf c pool = 0
      · simp only [ite_eq_left dis]
        by_cases z : insPendingOf c rec = 0
        · simp [z]
        · exact absurd dis (inv.pending_delay rec member z)
      · simpa only [ite_eq_right dis] using Nat.sub_le_sub_right (inv.pending_le rec member) burn
    · rw [shares k hk eq, pendingOthers k hk eq]
      exact inv.pending_le k hk
  · intro k hk nz
    rw [delay]
    by_cases eq : k = rec
    · subst k
      refine inv.pending_delay rec member fun z => ?_
      rw [pending, z] at nz
      split at nz
      · exact nz rfl
      · exact nz (Nat.zero_sub burn)
    · exact inv.pending_delay k hk (pendingOthers k hk eq ▸ nz)
/-- Framing the tracked pool and its receipt fields preserves both the keys and exact dead shares. -/
theorem ins_other_pool_ledger {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c) (live : isLiveInsPool progId c' pool)
    (identity : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k)
    (total : insTotalShares c' pool = insTotalShares c pool) (shares : ∀ k ∈ keys, insSharesOf c' k = insSharesOf c k)
    (pending : ∀ k ∈ keys, insPendingOf c' k = insPendingOf c k) (delay : insDelayOf c' pool = insDelayOf c pool) :
    InsShareLedgerInv progId pool keys dead c' :=
  mk_ins_inv (inv.receipts.topup identity) live
    (by rw [total, show insSharesSum c' keys = insSharesSum c keys from sumMap_congr shares]
        exact inv.totalShares_eq)
    (total ▸ inv.phase)
    (fun k m => by rw [shares k m, pending k m]
                   exact inv.pending_le k m)
    (fun k m nz => delay ▸ inv.pending_delay k m (pending k m ▸ nz))
theorem opt_loadU64_ok {β : Type} {cond : Prop} [Decidable cond] {p : Ptr} {off : UInt64}
    {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, v = (if cond then s.readU64 (p + off) else 0) ∧ f v s = .ok r t := by
  by_cases hc : cond
  · exact ⟨s.readU64 (p + off), by simp [hc], SvmPeel.bind_loadU64_ok (by simpa [hc] using h)⟩
  · exact ⟨0, by simp [hc], by simpa [hc, pure_bind] using h⟩
theorem bind_if_ok {α β : Type} {cond : Prop} [Decidable cond] {x y : SolanaM α}
    {f : α → SolanaM β} {r : β} {v w : SvmState}
    (h : (if cond then x >>= f else y >>= f) v = .ok r w) :
    ∃ z u, (if cond then x else y) v = .ok z u ∧ f z u = .ok r w := by
  by_cases hc : cond
  all_goals simp only [hc, ite_true, ite_false] at h ⊢
  all_goals exact (bind_ok_iff ..).mp h
theorem mk_split4 {β δ : Type} {P1 P2 P3 P4 P5 P6 P7 P8 : Prop}
    {m1 : SolanaM Unit} {m2 : SolanaM β} {m3 : β → SolanaM Unit} {m4 : SolanaM δ} {r : δ} {s t : SvmState}
    (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) (h5 : P5) (h6 : P6) (h7 : P7) (h8 : P8)
    (h : (m1 >>= fun _ => m2 >>= fun b => m3 b >>= fun _ => m4) s = .ok r t) :
    ∃ s1 b s2 s3, P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧
      m1 s = .ok () s1 ∧ m2 s1 = .ok b s2 ∧ m3 b s2 = .ok () s3 ∧ m4 s3 = .ok r t := by
  obtain ⟨⟨⟩, s1, hm1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨b, s2, hm2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s3, hm3, hm4⟩ := (bind_ok_iff ..).mp h
  exact ⟨s1, b, s2, s3, h1, h2, h3, h4, h5, h6, h7, h8, hm1, hm2, hm3, hm4⟩
theorem mk_canonical10 {s : SvmState} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : AccountView}
    (h0 : AccountView.requireNonDup v0 PErr.aliasedAccounts s = .ok () s)
    (h1 : AccountView.requireNonDup v1 PErr.aliasedAccounts s = .ok () s)
    (h2 : AccountView.requireNonDup v2 PErr.aliasedAccounts s = .ok () s)
    (h3 : AccountView.requireNonDup v3 PErr.aliasedAccounts s = .ok () s)
    (h4 : AccountView.requireNonDup v4 PErr.aliasedAccounts s = .ok () s)
    (h5 : AccountView.requireNonDup v5 PErr.aliasedAccounts s = .ok () s)
    (h6 : AccountView.requireNonDup v6 PErr.aliasedAccounts s = .ok () s)
    (h7 : AccountView.requireNonDup v7 PErr.aliasedAccounts s = .ok () s)
    (h8 : AccountView.requireNonDup v8 PErr.aliasedAccounts s = .ok () s)
    (h9 : AccountView.requireNonDup v9 PErr.aliasedAccounts s = .ok () s) :
    ∀ v ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], AccountView.requireNonDup v PErr.aliasedAccounts s = .ok () s := by
  simp only [List.forall_mem_cons]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun _ m => False.elim (List.not_mem_nil m)⟩
/-- Successful dispatch of opcode 1 reaches the deposit handler. -/
theorem ins_dispatch_deposit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 1) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleDeposit input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail
/-- A failed deposit handler rolls the compiled transaction back to the original chain. -/
theorem ins_compiled_deposit_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 1) (failed : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok r _ =>
    cases r
    exact absurd ((ins_dispatch_deposit_run parsed read run).symm.trans failed) (by simp)
/-- Successful dispatch of opcode 2 reaches the withdrawal handler. -/
theorem ins_dispatch_withdraw_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 2) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleWithdraw input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail
theorem ins_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok kind t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl
open Percolator.Verify.TypedModuleMathAndIns in
/-- The common ten-account admission checks executed by both liquidity handlers. -/
structure InsLiquidityAdmission (a : InsLiquidityAccounts) (input : Ptr) (s : SvmState) : Prop where
  parsed : a.Parsed input s
  canonical : ∀ v ∈ [a.pool, a.receipt, a.owner, a.dex, a.market, a.token, a.mint, a.vault, a.tokenProgram, a.core],
    AccountView.requireNonDup v PErr.aliasedAccounts s = .ok () s
  poolWritable : s.readU8 (a.pool + ABI.accIsWritableOffset) ≠ 0
  receiptWritable : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  ownerSigner : s.readU8 (a.owner + ABI.accIsSignerOffset) ≠ 0
  poolOwner : accOwner s a.pool = readPubkey s a.program
  poolSize : InsPoolOff.size ≤ s.readU64 (a.pool + ABI.accDataLenOffset)
  poolMagic : s.readU32 (a.pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL
end Percolator.Verify.AbstractShareLedgerIns
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerIns."
