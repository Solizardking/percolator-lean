import Percolator.Verify.AbstractShareLedgerOpsH
import Percolator.Verify.AbstractExactVaultSpecFrame
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.CpiCommitAuto
/-!
Accounting lemmas for the vault share ledger.
Opcodes 0, 1 and 5 through 8 have end-to-end serialized dispatch preservation with the same
receipt keys and exact dead shares, including withdrawal requests with trailing market accounts.
The AMM-exit handlers share a one-byte external-CPI commit bridge with zero magic on
new owner assignments. Fresh NAV validation also has a local stack-frame proof.
Deposit, withdraw and takeover handler ledger refinements remain outstanding.
Trace composition therefore still has an explicit execution premise.
The strict CPI environment is inhabited by the canonical runtime callback and by
the external identity callback with self invocation rejected.
The current dispatch uses opcodes 7 and 8 for requesting and cancelling an AMM
exit. Receipt closure is part of opcode 3, rather than a separate opcode 7.
-/
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
/-- Exact dead-share stability composes across the virgin-to-funded transition. -/
theorem dead_stability_trans {a b c : Nat}
    (first : a = 0 ∨ b = a) (second : b = 0 ∨ c = b) : a = 0 ∨ c = a := by
  rcases first with zero | fixed
  · exact Or.inl zero
  · rcases second with zero | fixed'
    · exact Or.inl (fixed.symm.trans zero)
    · exact Or.inr (fixed'.trans fixed)
/-- A virgin ledger may contain live receipts with zero balances. -/
theorem virgin_receipts_zero {progId vault : Pubkey} {keys : List Pubkey} {c : Chain}
    (inv : VaultShareLedgerInv progId vault keys 0 c) (virgin : vaultTotalShares c vault = 0) :
    ∀ k ∈ keys, vaultSharesOf c k = 0 ∧ vaultPendingOf c k = 0 := fun k member => by
  have total := inv.totalShares_eq
  have bound := le_sumMap_of_mem (f := vaultSharesOf c) member
  have pending := inv.pending_le k member
  change vaultTotalShares c vault = (keys.map (vaultSharesOf c)).sum + 0 at total
  omega
/-- Both instant and delayed withdrawals consume the minimum of burn and pending. -/
theorem withdraw_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  have bound := le_sumMap_of_mem (f := f) member
  omega
/-- Subtracting a burn from both receipt words preserves their ordering. -/
theorem withdraw_pending_le {pending shares burn : Nat} (bound : pending ≤ shares) :
    pending - burn ≤ shares - burn := by omega
/-- Removing a zero-balance receipt does not change an accounting sum. -/
theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey} (zero : f k = 0) :
    ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    by_cases equal : x = k
    · subst x
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, zero, Nat.zero_add, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr equal, ite_true, List.map_cons, List.sum_cons, ih]
/-- Auto-close retains exact dead shares after first proving the covered burn equation. -/
theorem withdraw_closed_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead) (covered : burn ≤ f k) (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - burn = ((keys.filter (fun x => x != k)).map g).sum + dead :=
  (sumMap_filter_zero closed).symm ▸ withdraw_share_sum nodup member supply covered changed frame
/-- Auto-close also removes the zero pending contribution from the complete enumeration. -/
theorem withdraw_closed_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = ((keys.filter (fun x => x != k)).map g).sum :=
  (sumMap_filter_zero closed).symm ▸ withdraw_pending_sum nodup member supply changed frame
/-- Positive dead shares remain in the fixed phase after a covered burn. -/
theorem withdraw_dead_phase {total live dead burn : Nat} (phase : DeadPhase DEAD_PV_SHARES.toNat total dead)
    (supply : total = live + dead) (covered : burn ≤ live) : DeadPhase DEAD_PV_SHARES.toNat (total - burn) dead :=
  phase.elim (fun v => Or.inl ⟨v.1, by omega⟩) Or.inr
/-- An external instruction preserves the exact existing enumeration and dead amount. -/
theorem vault_external_step_preserves_share_ledger
    {progId vault ext : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop} (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_external_preserves different run inv, Or.inr rfl⟩
/-- A frame step preserves the exact existing enumeration and dead amount. -/
theorem vault_frame_step_preserves_share_ledger {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_frame_preserves accounts inv, Or.inr rfl⟩
/-- A reverted dispatch preserves the original ledger, including exact dead shares. -/
theorem vault_reverted_step_preserves_share_ledger {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧ (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_compiled_revert_preserves run inv, Or.inr rfl⟩
/-- Unsupported vault opcodes revert before executing a handler. -/
theorem vault_dispatch_unsupported {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (unsupported : 10 ≤ (s.readU8 ix.ptr).toNat) :
    ∃ error, PercolatorVault.dispatch input s = .err error s := by
  unfold PercolatorVault.dispatch
  by_cases enough : ix.len ≥ 1
  · have neOp (v : UInt8) (hv : v.toNat < 10) : (s.readU8 ix.ptr == v) = false :=
      beq_eq_false_iff_ne.mpr fun eq => by
        rw [eq] at unsupported
        omega
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0,
        neOp 0 (by decide), neOp 1 (by decide), neOp 2 (by decide), neOp 3 (by decide),
        neOp 4 (by decide), neOp 5 (by decide), neOp 6 (by decide), neOp 7 (by decide),
        neOp 8 (by decide), neOp 9 (by decide), Bool.false_eq_true, ite_false, SolanaM.fail]⟩
  · exact ⟨Err.invalidInstructionData, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_false,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩
/-- Empty instruction data fails before reading an opcode or touching account memory. -/
theorem vault_dispatch_short {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (short : ix.len = 0) :
    PercolatorVault.dispatch input s = .err Err.invalidInstructionData s := by
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, short, UInt64.le_iff_toNat_le]
  rfl
/-- Short instructions and unsupported opcodes preserve the whole chain by atomic rollback. -/
theorem vault_compiled_invalid_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (invalid : ix.size = 0 ∨ 10 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have revertZero (h : ix.size = 0) :
      executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c :=
    compiled_revert (vault_dispatch_short parsed (by change UInt64.ofNat ix.size = 0
                                                     rw [h]
                                                     rfl))
  rcases invalid with short | unsupported
  · exact revertZero short
  · by_cases short : ix.size = 0
    · exact revertZero short
    · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      have op : 10 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
        change 10 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
        rw [read]
        exact unsupported
      obtain ⟨_, run⟩ := vault_dispatch_unsupported parsed op
      exact compiled_revert run
/-- Empty instructions and unknown opcodes preserve the exact enumeration and dead amount. -/
theorem vault_compiled_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (invalid : ix.size = 0 ∨ 10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rw [vault_compiled_invalid_eq bounds invalid]
  exact ⟨keys, dead, inv, Or.inr rfl⟩
theorem clean_vault_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k :=
  receipt_bound_frame (layout := vaultReceiptLayout) (by decide)
    (fun a old =>
      have ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      ⟨b, hb, ho, hd⟩)
    (fun old b hb => (frame.absent k clean old b hb).2)
private theorem vault_ledger_core {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault) (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (pendingSum : vaultTotalPendingShares c' vault = vaultPendingSum c' keys)
    (pendingLe : ∀ k ∈ keys, vaultPendingOf c' k ≤ vaultSharesOf c' k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  obtain ⟨a, post, owner, size, magic⟩ := live
  refine ⟨⟨inv.receipts.nodup, fun k hk => (receipts k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((receipts k).mp hk)⟩, ⟨a, post⟩,
    (AgaveAuto.acctOrEmpty_eq_of_lookup post).symm ▸ owner, ⟨a, post, owner, size, magic⟩,
    total.symm ▸ (show vaultSharesSum c' keys = vaultSharesSum c keys from sumMap_congr shares).symm ▸
      inv.totalShares_eq, total ▸ inv.phase, pendingSum, pendingLe⟩
/-- Preserving the ledger's observable fields preserves its exact enumeration and dead shares. -/
theorem vault_ledger_of_fields {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault) (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (pendingTotal : vaultTotalPendingShares c' vault = vaultTotalPendingShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (pending : ∀ k ∈ keys, vaultPendingOf c' k = vaultPendingOf c k)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead c' :=
  vault_ledger_core receipts live total shares
    (pendingTotal.symm ▸ (show vaultPendingSum c' keys = vaultPendingSum c keys from sumMap_congr pending).symm ▸
      inv.totalPendingShares_eq)
    (fun k hk => shares k hk ▸ pending k hk ▸ inv.pending_le k hk) inv
theorem vault_ledger_of_data_eq {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault) (vaultData : (c'.acctOrEmpty vault).data = (c.acctOrEmpty vault).data)
    (recData : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead c' :=
  vault_ledger_of_fields receipts live
    (congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) vaultData)
    (congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) vaultData)
    (fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (recData k hk))
    (fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (recData k hk))
    inv
theorem vault_dataEq {c post : Chain} {k : Pubkey} {x y : ChainAcct}
    (hx : c.accts k = some x) (hy : post.accts k = some y) (hd : y.data = x.data) :
    (post.acctOrEmpty k).data = (c.acctOrEmpty k).data :=
  (AgaveAuto.acctOrEmpty_eq_of_lookup hy).symm ▸ (AgaveAuto.acctOrEmpty_eq_of_lookup hx).symm ▸ hd
theorem vault_excluded_ledger {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat} {D : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c post D) (cleanVault : ¬ D vault)
    (oldNone : ∀ k, D k → ¬ VaultRecBound progId vault c k) (newNone : ∀ k, D k → ¬ VaultRecBound progId vault post k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases dirty : D k
    · exact iff_of_false (newNone k dirty) (oldNone k dirty)
    · exact clean_vault_receipt_iff frame dirty
  obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
  obtain ⟨b, lookup, bo, bd, _⟩ := frame.present vault a cleanVault old
  refine vault_ledger_of_data_eq receipts ⟨b, lookup, bo.trans owner, bd ▸ size, bd ▸ magic⟩
    (vault_dataEq old lookup bd) (fun k hk => ?_) inv
  obtain ⟨r, hr, _, _, _, _⟩ := inv.receipts.sound k hk
  obtain ⟨r', hr', _, same, _⟩ := frame.present k r (fun hit => oldNone k hit (inv.receipts.sound k hk)) hr
  exact vault_dataEq hr hr' same
/-- Initializing a zero-magic vault frames every existing live vault ledger. -/
theorem vault_init_ledger {progId vault fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a : ChainAcct} (old : c.accts fresh = some a) (zero : byteArrayReadU32 a.data 0 = 0)
    (noReceipt : ¬ VaultRecBound progId vault c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have notMagic {m : UInt32} (hm : (0 : UInt32) ≠ m) {b : ChainAcct}
      (hb : c.accts fresh = some b) (hz : byteArrayReadU32 b.data 0 = m) : False := by
    cases Option.some.inj (old.symm.trans hb)
    exact hm (zero.symm.trans hz)
  exact vault_excluded_ledger frame
    (fun eq => inv.vaultLive.elim fun _ h => notMagic (by decide) (eq ▸ h.1) h.2.2.2)
    (fun _ eq ⟨_, hb, _, _, magic, _⟩ => notMagic (by decide) (eq ▸ hb) magic)
    (fun _ eq => eq ▸ noReceipt) inv
/-- A single pending update preserves the ledger when its aggregate changes by the same amount. -/
theorem vault_queue_ledger {progId vault rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault) (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k) (member : rec ∈ keys)
    (pending : vaultPendingOf c' rec ≤ vaultSharesOf c rec)
    (clean : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (aggregate : vaultTotalPendingShares c' vault + vaultPendingOf c rec =
      vaultTotalPendingShares c vault + vaultPendingOf c' rec) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have sums := sumMap_replace inv.receipts.nodup member clean
  have before := inv.totalPendingShares_eq
  change vaultTotalPendingShares c vault = (keys.map (vaultPendingOf c)).sum at before
  refine vault_ledger_core receipts live total shares (by
    change vaultTotalPendingShares c' vault = (keys.map (vaultPendingOf c')).sum
    omega) (fun k hk => ?_) inv
  rw [shares k hk]
  by_cases equal : k = rec
  · exact equal ▸ pending
  · rw [clean k hk equal]
    exact inv.pending_le k hk
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
