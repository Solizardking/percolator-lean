import Percolator.Verify.AbstractShareLedgerVaultDepositF
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
private theorem deposit_ledger_commit {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {keys : List Pubkey} {dead : Nat}
    {a : DepositAccounts} {b : TxSlotBundle c metas signers ix progId 10} (bundle : DepositBundleFacts b a)
    {initial initialized staged t : SvmState} {minted total nav amount : UInt64} (initialMem : initial.mem = b.sPre.mem)
    (poolFits : PvOff.size.toNat ≤ (b.acct 0).data.size) (recFits : PvRecOff.size.toNat ≤ (b.acct 1).data.size)
    (admission : DepositAdmission a ACC_MEM_LO initial)
    (init : depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized)
    (fields : DepositFields a initial staged minted total)
    (equation : (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨ 0 < (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat)
    (keyPool : accKey initial a.vault = b.key 0) (poolRead : TxCommitFrame.SlotReadback b t 0)
    (poolBytes : AccMemUnchanged staged t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size))
    (recRead : TxCommitFrame.SlotReadback b t 1)
    (recBytes : AccMemUnchanged staged t (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size))
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧ vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      dead' = if b.key 0 = vault then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c vault) nav.toNat dead else dead := by
  have sl := bundle.slots
  have epoolData : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr sl.pool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr sl.receipt
  have prePool := deposit_pre_data_eq b 0 (sl.nd 0) initialMem
  have preRec := deposit_pre_data_eq b 1 (sl.nd 1) initialMem
  have poolData := deposit_post_data_eq b 0 (sl.nd 0) poolRead poolBytes
  have recData := deposit_post_data_eq b 1 (sl.nd 1) recRead recBytes
  have poolFit := poolRead.span_valid.2
  have recFit := recRead.span_valid.2
  simp only [Fin.val_zero] at prePool poolData poolFit
  simp only [Fin.val_one] at preRec recData recFit
  have rd64 {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 8 ≤ sz) :
      byteArrayReadU64 d off.toNat = s.readU64 (p + off) := by
    rw [deq, byteArrayReadU64_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have rd32 {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 4 ≤ sz) :
      byteArrayReadU32 d off.toNat = s.readU32 (p + off) := by
    rw [deq, byteArrayReadU32_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have rdPk {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 32 ≤ sz) :
      byteArrayReadPubkey d off.toNat = readPubkey s (p + off) := by
    rw [deq, byteArrayReadPubkey_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have magicRead := (rd32 preRec (by omega) PvRecOff.magic (Nat.le_trans (by decide) recFits)).symm
  have magicReadZero : initial.readU32 (b.dataPtr 1 + 0) = byteArrayReadU32 (b.acct 1).data 0 := magicRead
  have sharesRead := (rd64 preRec (by omega) PvRecOff.shares (Nat.le_trans (by decide) recFits)).symm
  have pendingRead := (rd64 preRec (by omega) PvRecOff.pendingWithdrawShares
    (Nat.le_trans (by decide) recFits)).symm
  have bindingRead := (rdPk preRec (by omega) PvRecOff.vault (Nat.le_trans (by decide) recFits)).symm
  have totalRead := (rd64 prePool (by omega) PvOff.totalShares (Nat.le_trans (by decide) poolFits)).symm
  have queueRead := (rd64 prePool (by omega) PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)).symm
  have oldReceipt := deposit_init_old init
  rw [erecData, keyPool, magicRead, bindingRead] at oldReceipt
  apply vault_deposit_ledger_cases (target := b.key 0) (rec := b.key 1) (minted := minted.toNat)
    (nav := nav.toNat) (amount := amount.toNat) inv poolFits (poolRead.data_size_eq ▸ poolFits)
  · intro _
    refine ⟨_, poolRead.lookup, poolRead.owner_eq.trans bundle.poolOwner,
      poolRead.data_size_eq.trans bundle.poolSize, ?_⟩
    change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 0)).data PvOff.magic.toNat = MAGIC_PVAULT
    rw [rd32 poolData (by omega) PvOff.magic (Nat.le_trans (by decide) poolFits)]
    simpa only [epoolData, Fin.val_zero] using fields.vaultMagic.trans admission.poolMagic
  · exact bundle.recSize
  · rcases oldReceipt with zero | valid
    · exact Or.inl zero
    · cases lookup : c.accts (b.key 1) with
      | none =>
        have zero : (b.acct 1).data.size = 0 := by
          change (c.acctOrEmpty (b.key 1)).data.size = 0
          simp [Chain.acctOrEmpty, lookup]
        have hne : (b.acct 1).data.size ≠ 0 := by
          rw [bundle.recSize]
          decide
        exact (hne zero).elim
      | some old =>
        have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
        exact Or.inr ⟨old, lookup, oldAccount ▸ bundle.recOwner, oldAccount ▸ bundle.recSize,
          oldAccount ▸ valid.1, oldAccount ▸ valid.2⟩
  · refine ⟨_, recRead.lookup, recRead.owner_eq.trans bundle.recOwner,
      recRead.data_size_eq.trans bundle.recSize, ?_, ?_⟩
    · change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data PvRecOff.magic.toNat =
        MAGIC_PVREC
      rw [rd32 recData (by omega) PvRecOff.magic (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, Fin.val_one] using fields.magic
    · change byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data PvRecOff.vault.toNat =
        b.key 0
      rw [rdPk recData (by omega) PvRecOff.vault (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, Fin.val_one] using fields.binding.trans keyPool
  · exact identity
  · exact owned
  · unfold vaultSharesOf
    rw [rd64 recData (by omega) PvRecOff.shares (Nat.le_trans (by decide) recFits)]
    simpa only [erecData, magicReadZero, Fin.val_one, sharesRead, beq_iff_eq,
      TxSlotBundle.acct, PvRecOff.magic, UInt64.reduceToNat] using fields.shares
  · unfold vaultPendingOf
    rw [rd64 recData (by omega) PvRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)]
    simpa only [erecData, magicReadZero, Fin.val_one, pendingRead, beq_iff_eq,
      apply_ite, UInt64.toNat_zero, TxSlotBundle.acct, PvRecOff.magic, UInt64.reduceToNat]
      using congrArg UInt64.toNat fields.pending
  · unfold vaultTotalPendingShares
    rw [rd64 poolData (by omega) PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)]
    simpa only [epoolData, queueRead, Fin.val_zero, TxSlotBundle.acct] using congrArg UInt64.toNat fields.pendingTotal
  · unfold vaultTotalShares
    rw [rd64 poolData (by omega) PvOff.totalShares (Nat.le_trans (by decide) poolFits)]
    have totalWritten : staged.readU64 (b.dataPtr 0 + PvOff.totalShares) = total := by
      simpa only [epoolData, Fin.val_zero] using fields.totalRead
    rw [totalWritten]
    simpa only [epoolData, totalRead, Fin.val_zero, TxSlotBundle.acct] using equation
theorem deposit_success_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧ vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix progId).mem := initialEq ▸ rfl
  have room : MathSpecs.StackRoom initial 4000 :=
    ⟨initialEq ▸ (by decide : 4000 ≤ STACK_MEM_HI.toNat), initialEq ▸ Nat.le_refl _⟩
  obtain ⟨a, admission, body⟩ := deposit_handler_split run
  obtain ⟨b, bundle⟩ := deposit_serial_bundle bounds initialEq admission
  have sl := bundle.slots
  have poolFits := Nat.le_of_eq bundle.poolSize.symm
  have recFits := Nat.le_of_eq bundle.recSize.symm
  obtain ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, tableRun, cpi⟩ := deposit_body_split body
  have layout := deposit_bundle_layout b sl.nd sl.pool sl.receipt sl.owner poolFits recFits
  obtain ⟨fields, step, cfg, tableRoom, equation⟩ := deposit_pre_fields layout room bundle.countBound
    admission.count init pre price write tableRun
  obtain ⟨⟨poolRead, poolBytes⟩, ⟨recRead, recBytes⟩, identity, owned⟩ :=
    deposit_cpi_bridge (pool := vault) bundle bounds env initialMem (initialEq ▸ env) (initialEq ▸ rfl)
      room fields step cfg tableRoom tableRun cpi
  have keyPool : accKey initial a.vault = b.key 0 := sl.pool ▸ (deposit_serial_header b 0 (sl.nd 0) initialMem).1
  obtain ⟨ks, d, ledger, fixed, queue, exactDead⟩ :=
    deposit_ledger_commit bundle initialMem poolFits recFits admission init fields equation
      keyPool poolRead poolBytes recRead recBytes identity owned inv
  refine ⟨ks, d, ledger, fixed, queue, ?_⟩
  by_cases tracked : b.key 0 = vault
  · by_cases first : vaultTotalShares c vault = 0
    · refine Or.inr ⟨a, initialized, preState, minOut, slot, nav, ?_⟩
      dsimp only
      rw [initialEq]
      exact ⟨admission, init, pre, keyPool.trans tracked, first,
        by simpa only [tracked, ite_true, deadAfterDeposit, first] using exactDead⟩
    · exact Or.inl (by simpa only [tracked, ite_true, deadAfterDeposit, first, ite_false] using exactDead)
  · exact Or.inl (by simpa only [tracked, ite_false] using exactDead)
/-- Compiled opcode 2 preserves the vault ledger, the pending sum, and the exact bootstrap reserve. -/
theorem vault_compiled_deposit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧ (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) keys' =
        vaultPendingSum c keys ∧ VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  cases handler : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post =>
    rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
    exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
  | ok result post =>
    cases result
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases dispatched : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error state => exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
    | ok result state =>
      cases result
      have selected := vault_dispatch_deposit_run parsed read dispatched
      rw [handler] at selected
      cases selected
      exact deposit_success_preserves bounds env handler inv
/-- Successful bootstrap reserves its actual pre-deposit NAV plus DEAD_PV_SHARES. -/
theorem vault_compiled_deposit_bootstrap_exact {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' (nav.toNat + DEAD_PV_SHARES.toNat)
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, d, ledger, _, _, history⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  have zero : dead = 0 := by
    have total := inv.totalShares_eq
    omega
  rcases history with equal | bootstrap
  · have phase := ledger.phase
    rw [equal, zero] at phase
    rcases phase with virgin | reserved
    · exact False.elim (bootstrapped virgin.2)
    · have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
      omega
  · obtain ⟨a, initialized, preState, minOut, slot, nav, admission, init, pre, tracked, _, exactDead⟩ := bootstrap
    rw [exactDead] at ledger
    exact ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩
/-- The compiled bootstrap witness gives the exact reserve, and exactly 1000 at zero NAV. -/
theorem vault_compiled_deposit_bootstrap_dead_shares {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (dead' : Nat) (a : DepositAccounts) (initialized preState : SvmState)
        (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      dead' = nav.toNat + DEAD_PV_SHARES.toNat ∧ (nav = 0 → dead' = 1000) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩ :=
    vault_compiled_deposit_bootstrap_exact bounds env nonempty opcode inv first bootstrapped
  refine ⟨ks, nav.toNat + DEAD_PV_SHARES.toNat, a, initialized, preState, minOut, slot, nav,
    ledger, rfl, ?_, admission, init, pre, tracked⟩
  intro zero
  rw [zero]
  decide
/-- The aggregate pending-share word is unchanged by every compiled deposit, including rollback. -/
theorem vault_compiled_deposit_pending_unchanged {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2) (inv : VaultShareLedgerInv progId vault keys dead c) :
    vaultTotalPendingShares (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  obtain ⟨_, _, after, _, pending, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  exact deposit_total_pending_exact inv after pending
/-- Once bootstrapped, compiled deposits preserve the exact dead-share amount. -/
theorem vault_compiled_deposit_dead_immutable {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (bootstrapped : dead ≠ 0) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  obtain ⟨ks, d, ledger, fixed, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  rcases fixed with zero | equal
  · exact False.elim (bootstrapped zero)
  · exact ⟨ks, equal ▸ ledger⟩
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
