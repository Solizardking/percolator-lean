import Percolator.Verify.AbstractShareLedgerVaultTraceE
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
/-- **Op 9 ledger refinement (Issue #198)**: a successful serialized `SettleMaturedWithdrawVault` preserves
    the receipt ledger and the exact dead shares. The burn is the whole queued request of the receipt, booked
    on `totalShares`, `totalPendingShares` and the receipt, followed by Op 3's receipt update and payment. -/
theorem settle_handler_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleSettleMaturedWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  obtain ⟨a, entry, slot, clocked, _, _, clockRun, navRun⟩ :=
    Percolator.Verify.AbstractVaultSettleStage.settle_entry run
  have entryTx := entry
  rw [← initialEq] at entryTx
  obtain ⟨b, nd, bindings⟩ := withdraw_bundle bounds entryTx
  obtain ⟨count, poolOwner, recOwner, poolSize, recSize, wp, wr, vspan, rspan, recFull, ownSpan,
    dataDisj, recOwnDisj, vaultRecGeom, vaultOwnGeom, initialFrame, oldMagic, oldBinding, _, _⟩ :=
    withdraw_context b nd initialEq entry bindings
  have room0 : 10000 ≤ initial.stackSp.toNat := by
    rw [← initialEq]
    change 10000 ≤ STACK_MEM_HI.toNat
    decide
  have hi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [← initialEq]
    exact Nat.le_refl _
  obtain ⟨clockFrame, clockStack, clockCfg⟩ := withdraw_clock_execution (by omega) hi0 clockRun
  change MemStackOr initial clocked (fun _ => False) at clockFrame
  have clockLow := clockStack.1
  have clockHi := clockStack.2
  obtain ⟨mk, ctx, cap, nav, nm, queuedState, valued, aligned, navPre, queueFrame, queueTotal, _, _, queueHi, _,
    freshFrame, _, valuedHi, _, alignFrame, alignStack, b1Run, fitCount, cursor, pflLength, alignCfg⟩ :=
    Percolator.Verify.AbstractVaultSettleNav.settle_nav_extra vspan
      (by
        rw [count]
        exact b.hLen) (by
        rw [count]
        exact bounds.1) (by omega) (by omega) navRun
  have alignLo := alignStack.1
  have alignHi := alignStack.2
  have freshFrame' := freshFrame.to_memStackOr (by omega)
  have alignFrame' := alignFrame.to_memStackOr (by omega)
  have pendAligned := settle_receipt_word vspan rspan dataDisj queueFrame freshFrame' alignFrame'
    (off := PvRecOff.pendingWithdrawShares) (by decide)
  obtain ⟨payout, booked, b1Frame, b1Stack, covered, sharesLe, _, totalWritten, _, b2Run, b1Plain⟩ :=
    Percolator.Verify.AbstractVaultSettleBurn.settle_b1_extra vspan rspan (by omega) (by omega) pendAligned b1Run
  have b1Lo := b1Stack.1
  have b1Hi := b1Stack.2
  have b1Cfg : DepositCfg aligned booked := by
    obtain ⟨mem, stackPtr, rfl⟩ := b1Plain
    exact ⟨rfl, rfl⟩
  exact withdraw_tail_preserves bounds env inv b nd bindings poolOwner recOwner poolSize recSize wp wr vspan rspan
    recFull ownSpan dataDisj recOwnDisj vaultRecGeom vaultOwnGeom initialEq initialFrame oldMagic oldBinding
    entry.vaultMagic clockFrame clockCfg queueFrame freshFrame' alignFrame' alignCfg b1Frame b1Cfg (by omega)
    (by omega) (by
      rw [Nat.min_self]
      exact queueTotal) covered (UInt64.le_trans covered sharesLe) totalWritten (by
      rw [count] at fitCount
      exact fitCount) cursor pflLength b2Run
/-- Rollback and successful commit of Op 9 both preserve the exact dead-share contribution. -/
theorem vault_compiled_settle_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 9) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact ⟨keys, by simpa only [executeChainTxnWithCpi, dispatched] using inv⟩
  | ok result state =>
    cases result
    obtain ⟨ks, ledger⟩ := settle_handler_preserves bounds env (vault_dispatch_settle_run parsed read dispatched) inv
    exact ⟨ks, by simpa only [executeChainTxnWithCpi, dispatched] using ledger⟩
/-- A changed dead contribution is possible only at zero supply, and reserves at least 1000 shares. -/
def VaultDeadEvolution (vault : Pubkey) (c : Chain) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ (vaultTotalShares c vault = 0 ∧ dead = 0 ∧ 1000 ≤ dead')
private theorem dead_evolution_of_stable {progId vault : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat} (before : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' c')
    (stable : dead = 0 ∨ dead' = dead) : VaultDeadEvolution vault c dead dead' := by
  rcases stable with zero | fixed
  · by_cases same : dead' = dead
    · exact Or.inl same
    · have supply : vaultTotalShares c vault = 0 := by
        rcases before.phase with virgin | funded
        · exact virgin.2
        · change 1000 ≤ dead at funded
          omega
      have reserve : 1000 ≤ dead' := by
        rcases after.phase with virgin | funded
        · exact False.elim (same (virgin.1.trans zero.symm))
        · exact funded
      exact Or.inr ⟨supply, zero, reserve⟩
  · exact Or.inl fixed
private theorem dead_evolution_trans {progId vault : Pubkey} {c0 c1 c2 : Chain}
    {keys0 keys2 : List Pubkey} {dead0 dead1 dead2 : Nat} (before : VaultShareLedgerInv progId vault keys0 dead0 c0)
    (after : VaultShareLedgerInv progId vault keys2 dead2 c2)
    (first : VaultDeadEvolution vault c0 dead0 dead1)
    (second : VaultDeadEvolution vault c1 dead1 dead2) : VaultDeadEvolution vault c0 dead0 dead2 := by
  apply dead_evolution_of_stable before after
  have f : dead0 = 0 ∨ dead1 = dead0 := first.elim Or.inr (fun h => Or.inl h.2.1)
  have s : dead1 = 0 ∨ dead2 = dead1 := second.elim Or.inr (fun h => Or.inl h.2.1)
  exact dead_stability_trans f s
private theorem liquidity_ix_nonempty {ix : ByteArray} {op : UInt8}
    (positive : op ≠ 0) (opcode : byteArrayRead ix 0 = op) : 0 < ix.size := by
  by_cases nonempty : 0 < ix.size
  · exact nonempty
  · have size : ix.size = 0 := by omega
    have bytes := ByteArray.size_eq_zero_iff.mp size
    rw [bytes] at opcode
    exact False.elim (positive opcode.symm)
/-- Every step of the relation (opcodes 0 to 9, external instruction, account frame) preserves the exact
    ledger equations. Op 9 (`SettleMaturedWithdrawVault`) is a share-burning step like Op 3 and keeps the
    dead shares fixed (Issue #198). -/
theorem vault_compiled_step_preserves {progId vault : Pubkey} {c0 c1 : Chain} {keys : List Pubkey} {dead : Nat}
    (step : AbstractShareLedgerVaultWithdrawFinal.VaultCompiledStepNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c1 ∧
      vaultPendingSum c1 keys' = vaultTotalPendingShares c1 vault ∧
      VaultDeadEvolution vault c0 dead dead' := by
  cases step with
  | execute metas signers ix hCpi bounds env =>
    by_cases deposit : byteArrayRead ix 0 = 2
    · obtain ⟨ks, d, ledger, stable, _, _⟩ := vault_compiled_deposit_preserves bounds env.1
        (liquidity_ix_nonempty (by decide) deposit) deposit inv
      exact ⟨ks, d, ledger, ledger.totalPendingShares_eq.symm, dead_evolution_of_stable inv ledger stable⟩
    · by_cases withdraw : byteArrayRead ix 0 = 3
      · obtain ⟨ks, ledger⟩ := vault_compiled_withdraw_preserves bounds env
          (liquidity_ix_nonempty (by decide) withdraw) withdraw inv
        exact ⟨ks, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
      · by_cases settle : byteArrayRead ix 0 = 9
        · obtain ⟨ks, ledger⟩ := vault_compiled_settle_preserves bounds env
            (liquidity_ix_nonempty (by decide) settle) settle inv
          exact ⟨ks, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
        · have ledger := vault_compiled_nonliquidity_preserves bounds env ⟨deposit, withdraw, settle⟩ inv
          exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
  | external ext different isOffCurve isProgPda allowedSigners run =>
    have ledger := vault_external_preserves different run inv
    exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
  | frame accounts =>
    have ledger := vault_frame_preserves accounts inv
    exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
/-- Arbitrary compiled traces preserve the ledger, pending equation and post-bootstrap dead shares. -/
theorem vault_compiled_trace_preserves_ledger {progId vault : Pubkey} {c0 c1 : Chain} {keys : List Pubkey} {dead : Nat}
    (trace : AbstractShareLedgerVaultWithdrawFinal.VaultCompiledTraceNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c1 ∧
      vaultPendingSum c1 keys' = vaultTotalPendingShares c1 vault ∧
      VaultDeadEvolution vault c0 dead dead' := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, inv.totalPendingShares_eq.symm, Or.inl rfl⟩
  | snoc path step ih =>
    obtain ⟨ks, d, before, _, first⟩ := ih
    obtain ⟨ks', d', after, pending, second⟩ := vault_compiled_step_preserves step before
    exact ⟨ks', d', after, pending, dead_evolution_trans inv after first second⟩
/-- Positive initial supply fixes the exact same dead contribution at every reachable chain. -/
theorem vault_compiled_trace_bootstrapped_dead_immutable {progId vault : Pubkey} {c0 c1 : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : AbstractShareLedgerVaultWithdrawFinal.VaultCompiledTraceNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0) (bootstrapped : 0 < vaultTotalShares c0 vault) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead c1 := by
  obtain ⟨ks, d, ledger, _, evolution⟩ := vault_compiled_trace_preserves_ledger trace inv
  rcases evolution with fixed | virgin
  · exact ⟨ks, fixed ▸ ledger⟩
  · exact False.elim (by omega)
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."
