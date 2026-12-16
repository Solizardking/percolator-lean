import Percolator.Verify.AbstractShareLedgerVaultWithdrawFinalB
namespace Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open LeanSVM.Verify.TxCommitFrame
/-- A positive payout preserves the ledger written before its single checked invocation. -/
theorem withdraw_pos_payout_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead burn : Nat} {u t : SvmState}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat) (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i) (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (inv : VaultShareLedgerInv progId vault keys dead c) (fields : WithdrawLedgerFields b burn u)
    (frame : MemStackOr b.sPre u (withdrawFootprint b)) (positive : payout > 0)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain ⟨keys', ledger⟩ := withdraw_bookkeeping_preserves b nd inv fields frame
  exact withdraw_payment_preserves_shared b nd bindings handler unlinked room hi trailing
    trailLength trailPath trailSlots entryLengths pflSize env ledger frame positive run
/-- Compiled vault steps carry the immutable transaction layout used by every accepted CPI. Every vault
    opcode is admitted, including the permissionless Op 9 (`SettleMaturedWithdrawVault`, Issues #194 and #198). -/
inductive VaultCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi) :
      VaultCompiledStepNoSelf progId c (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (different : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStepNoSelf progId c c'
/-- Arbitrarily many compiled vault transactions, external transactions and slot ticks. -/
inductive VaultCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTraceNoSelf progId c0 c1 →
      VaultCompiledStepNoSelf progId c1 c2 → VaultCompiledTraceNoSelf progId c0 c2
private def witnessWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3, u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]
private def witnessZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def witnessKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def witnessPubkey (k : Pubkey) : ByteArray :=
  witnessWord k.w0 ++ witnessWord k.w1 ++ witnessWord k.w2 ++ witnessWord k.w3
private def witnessVaultData : ByteArray :=
  witnessWord MAGIC_PVAULT.toUInt64 ++ witnessZeros 144 ++ witnessWord 1001 ++ witnessZeros 136 ++ witnessWord 1
private def witnessReceiptData : ByteArray :=
  witnessWord MAGIC_PVREC.toUInt64 ++ witnessPubkey (witnessKey 401) ++
    witnessPubkey (witnessKey 403) ++ witnessWord 1 ++ witnessWord 0 ++ witnessWord 1 ++
    witnessZeros 56
private def witnessAccount (key : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, witnessKey 404, 10000000, data, false⟩
private def witnessAccounts : List ChainAcct :=
  [witnessAccount (witnessKey 401) witnessVaultData, witnessAccount (witnessKey 402) witnessReceiptData,
    witnessAccount (witnessKey 403) .empty]
private def witnessBefore : Chain where
  accts := fun k => witnessAccounts.find? (fun a => a.key == k)
  slot := 1
  keysConsistent := by
    intro k a found
    simpa only [beq_iff_eq] using List.find?_some found
private def witnessMetas : List TxAccMeta :=
  [⟨witnessKey 401, true⟩, ⟨witnessKey 402, true⟩, ⟨witnessKey 403, false⟩]
private def witnessIx : ByteArray := ByteArray.mk #[6]
private theorem witnessBounds : AgaveTxBounds witnessBefore witnessMetas [witnessKey 403] witnessIx := by
  unfold AgaveTxBounds
  decide +kernel
private theorem witnessEnvironment : CpiAgaveTxStrict (witnessKey 404)
      (txSlotLayout witnessBefore witnessMetas [witnessKey 403] witnessIx
        (witnessKey 404) defaultCpiHandler witnessBounds) defaultCpiHandler :=
  ⟨defaultCpiHandler_cpiAgaveStrict (by decide +kernel) (by decide +kernel), defaultCpiHandler_txReallocBounded _⟩
private theorem witnessPoolLookup : witnessBefore.accts (witnessKey 401) =
    some (witnessAccount (witnessKey 401) witnessVaultData) := by
  change witnessAccounts.find? (fun a => a.key == witnessKey 401) = _
  unfold witnessAccounts
  apply List.find?_cons_of_pos
  decide +kernel
private theorem witnessReceiptLookup : witnessBefore.accts (witnessKey 402) =
    some (witnessAccount (witnessKey 402) witnessReceiptData) := by
  change witnessAccounts.find? (fun a => a.key == witnessKey 402) = _
  unfold witnessAccounts
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel
private theorem witnessInitialLedger :
    VaultShareLedgerInv (witnessKey 404) (witnessKey 401) [witnessKey 402] 1000 witnessBefore := by
  have live : VaultRecBound (witnessKey 404) (witnessKey 401) witnessBefore (witnessKey 402) := by
    refine ⟨witnessAccount (witnessKey 402) witnessReceiptData, ?_, ?_, ?_, ?_, ?_⟩
    · exact witnessReceiptLookup
    all_goals decide +kernel
  refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k member
    obtain rfl := List.mem_singleton.mp member
    exact live
  · intro k receipt
    obtain ⟨a, lookup, owner, size, magic, binding⟩ := receipt
    have member := List.mem_of_find?_eq_some lookup
    simp only [witnessAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with pool | rec | payer
    · subst a
      have wrong : (witnessAccount (witnessKey 401) witnessVaultData).data.size ≠
          vaultReceiptLayout.size := by decide +kernel
      exact False.elim (wrong size)
    · subst a
      have key := witnessBefore.keysConsistent k _ lookup
      exact List.mem_singleton.mpr key.symm
    · subst a
      have wrong : (witnessAccount (witnessKey 403) .empty).data.size ≠ vaultReceiptLayout.size := by decide +kernel
      exact False.elim (wrong size)
  · exact ⟨witnessAccount (witnessKey 401) witnessVaultData, witnessPoolLookup⟩
  · decide +kernel
  · refine ⟨witnessAccount (witnessKey 401) witnessVaultData, ?_, ?_, ?_, ?_⟩
    · exact witnessPoolLookup
    all_goals decide +kernel
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · decide +kernel
  · intro k member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel
private def witnessAfter : Chain :=
  executeChainTxnWithCpi witnessBefore (witnessKey 404) PercolatorVault.dispatch witnessMetas
    [witnessKey 403] witnessIx defaultCpiHandler
private theorem witnessChanged : witnessBefore ≠ witnessAfter := by
  have before : vaultTotalPendingShares witnessBefore (witnessKey 401) = 1 := by decide +kernel
  have after : vaultTotalPendingShares witnessAfter (witnessKey 401) = 0 := by decide +kernel
  intro equal
  rw [equal, after] at before
  contradiction
/-- One successful compiled cancellation changes the chain and preserves exactly 1000 dead shares. -/
theorem vault_compiled_trace_witness : ∃ (progId vault : Pubkey) (c0 c1 : Chain) (keys : List Pubkey),
      VaultCompiledTraceNoSelf progId c0 c1 ∧ c1 ≠ c0 ∧ VaultShareLedgerInv progId vault keys 1000 c0 ∧
      VaultShareLedgerInv progId vault keys 1000 c1 ∧
      vaultPendingSum c0 keys = 1 ∧ vaultPendingSum c1 keys = 0 := by
  have ledger := vault_compiled_cancel_preserves (hCpi := defaultCpiHandler) witnessBounds (by decide +kernel)
    (by decide +kernel) witnessInitialLedger
  have trace : VaultCompiledTraceNoSelf (witnessKey 404) witnessBefore witnessAfter :=
    .snoc (.refl _) (.execute _ witnessMetas [witnessKey 403] witnessIx defaultCpiHandler
      witnessBounds witnessEnvironment)
  refine ⟨witnessKey 404, witnessKey 401, witnessBefore, witnessAfter, [witnessKey 402],
    trace, Ne.symm witnessChanged, witnessInitialLedger, ledger, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
end Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal."
