import Percolator.Verify.AbstractRewardAccountDb

/-!
Transaction-local readback, writable commit transport, and compiled-to-persistent `RewardDbInv`
lifting across fresh transaction serializations.
-/
namespace Percolator.Verify.AbstractRewardAccountReadback

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardAccountDb

/-- Views are chosen afresh for one serialization. They are not retained by the database layout. -/
def _root_.Percolator.Verify.AbstractRewardAccountDb.RewardDbLayout.atViews
    (L : RewardDbLayout) (view : Pubkey → AccountView) : Layout :=
  { cfg := view L.cfgKey
    quoteVault := view L.quoteVaultKey
    targetEscrow := view L.targetEscrowKey
    activeEpoch := L.activeEpoch?.map view
    activeReceipts := L.activeReceipts.map view
    settledEpochs := L.settledEpochs.map (fun p => (view p.1, p.2.map view)) }

/-- Input read linkage for the finite accounting observations of a transaction. -/
structure RewardDbReadback (L : RewardDbLayout) (c : AccountDb)
    (view : Pubkey → AccountView) (s : SvmState) : Prop where
  activeQuote : s.readU64 ((view L.cfgKey).dataPtr + RewOff.activeQuote) =
    dbWord c L.cfgKey RewOff.activeQuote
  rollover : s.readU64 ((view L.cfgKey).dataPtr + RewOff.rolloverQuote) =
    dbWord c L.cfgKey RewOff.rolloverQuote
  pending : s.readU64 ((view L.cfgKey).dataPtr + RewOff.pendingClaims) =
    dbWord c L.cfgKey RewOff.pendingClaims
  quote : splBalance s (view L.quoteVaultKey) = dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF
  target : splBalance s (view L.targetEscrowKey) = dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF
  activeData : ∀ key, L.activeEpoch? = some key →
    readEpoch s (view key) (L.activeReceipts.map view) = dbEpoch c key L.activeReceipts
  activeFlag : ∀ key, L.activeEpoch? = some key →
    s.readU8 ((view key).dataPtr + EpochOff.settled) = dbByte c key EpochOff.settled
  settledData : ∀ p ∈ L.settledEpochs,
    readEpoch s (view p.1) (p.2.map view) = dbEpoch c p.1 p.2
  settledFlag : ∀ p ∈ L.settledEpochs,
    s.readU8 ((view p.1).dataPtr + EpochOff.settled) = dbByte c p.1 EpochOff.settled

private theorem atViews_liability {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState} (reads : RewardDbReadback L c view s) :
    (L.atViews view).liability s = L.liability c := by
  unfold Layout.liability Layout.epochs RewardDbLayout.liability RewardDbLayout.epochs
  simp only [RewardDbLayout.atViews, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p hp => congrArg Epoch.remaining (reads.settledData p hp))

/-- Persistent solvency supplies the compiled accounting invariant at the new serialization. -/
theorem _root_.Percolator.Verify.AbstractRewardAccountDb.RewardDbInv.atViews
    {L : RewardDbLayout} {c : AccountDb} {view : Pubkey → AccountView} {s : SvmState}
    (inv : RewardDbInv L c) (reads : RewardDbReadback L c view s) :
    RewardTraceInv (L.atViews view) s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [RewardDbLayout.atViews, reads.activeQuote, reads.rollover, reads.pending, reads.quote]
      using inv.quoteBacking
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
    have total := congrArg Epoch.totalBids (reads.activeData key hk)
    change (readEpoch s (view key) (L.activeReceipts.map view)).totalBids ≤ _
    rw [total, show (L.atViews view).targetEscrow = view L.targetEscrowKey from rfl, reads.target]
    exact inv.targetBacking key hk
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact (reads.activeFlag key hk).trans (inv.activeOpen key hk)
  · intro ep hp
    obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
    simpa only [RewardDbLayout.atViews, reads.activeData key hk, reads.activeQuote]
      using inv.activeAccounting key hk
  · intro hp
    simpa only [RewardDbLayout.atViews, reads.activeQuote] using inv.inactive (Option.map_eq_none_iff.mp hp)
  · intro p hp
    obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp hp
    simpa only [reads.settledData orig mem, reads.settledFlag orig mem] using inv.epochs orig mem
  · rw [atViews_liability reads]
    simpa only [RewardDbLayout.atViews, reads.pending] using inv.pendingBacking

/-- Persistent identity conditions, independent of account bytes and transaction cursors. -/
structure RewardDbShape (L : RewardDbLayout) : Prop where
  epochDistinct : (L.activeEpoch?.toList ++ L.settledEpochs.map Prod.fst).Nodup
  receiptDistinct : L.receipts.Nodup
  inactiveReceipts : L.activeEpoch? = none → L.activeReceipts = []

/-- A database invariant includes the identity conditions required after committing an opcode. -/
theorem _root_.Percolator.Verify.AbstractRewardAccountDb.RewardDbInv.shape
    {L : RewardDbLayout} {c : AccountDb} (inv : RewardDbInv L c) : RewardDbShape L :=
  ⟨inv.epochDistinct, inv.receiptDistinct, inv.inactiveReceipts⟩

/-- Read linkage transports the compiled accounting result back to persistent pubkey observations. -/
theorem _root_.Percolator.Verify.AbstractRewardAccountDb.RewardDbInv.of_atViews
    {L : RewardDbLayout} {c : AccountDb} {view : Pubkey → AccountView} {s : SvmState}
    (inv : RewardTraceInv (L.atViews view) s) (reads : RewardDbReadback L c view s)
    (shape : RewardDbShape L) (binding : RewardDbBinding L c) : RewardDbInv L c := by
  have ha {key : Pubkey} (hk : L.activeEpoch? = some key) :
      (L.atViews view).activeEpoch = some (view key) := by
    simp only [RewardDbLayout.atViews, hk, Option.map_some]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, shape.epochDistinct, shape.receiptDistinct,
    shape.inactiveReceipts, binding⟩
  · simpa only [RewardDbLayout.atViews, reads.activeQuote, reads.rollover, reads.pending, reads.quote]
      using inv.quoteBacking
  · intro key hk
    have total := congrArg Epoch.totalBids (reads.activeData key hk)
    have backing := inv.targetBacking (view key) (ha hk)
    change (readEpoch s (view key) (L.activeReceipts.map view)).totalBids ≤
      (splBalance s (view L.targetEscrowKey)).toNat at backing
    rw [total, reads.target] at backing
    exact backing
  · intro key hk
    exact (reads.activeFlag key hk).symm.trans (inv.activeOpen (view key) (ha hk))
  · intro key hk
    simpa only [RewardDbLayout.atViews, reads.activeData key hk, reads.activeQuote]
      using inv.activeAccounting (view key) (ha hk)
  · intro idle
    have hNone : (L.atViews view).activeEpoch = none := by
      simp only [RewardDbLayout.atViews, idle, Option.map_none]
    simpa only [RewardDbLayout.atViews, reads.activeQuote] using inv.inactive hNone
  · intro p hp
    simpa only [reads.settledData p hp, reads.settledFlag p hp]
      using inv.epochs (view p.1, p.2.map view) (List.mem_map_of_mem hp)
  · simpa only [← atViews_liability reads, RewardDbLayout.atViews, reads.pending] using inv.pendingBacking

/-- Every invocation carries a new account list, signer list and instruction buffer. -/
structure RewardDbTxn where
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray

def RewardDbTxn.serialize (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : SvmState :=
  serializeTxWithCpi c tx.metas tx.signers tx.ix L.progId defaultCpiHandler

/-- A slot's identity comes from this transaction's metas and this transaction's database. -/
theorem RewardDbTxn.serialized_key (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false) :
    accKey (tx.serialize L c) (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) =
      (tx.metas[j]'hj).key := by
  unfold RewardDbTxn.serialize
  rw [serializeTxWithCpi_default]
  exact ChainLiveness.serializeTx_slot_accKey (c := c) (metas := tx.metas) (signers := tx.signers)
    (ix := tx.ix) (progId := L.progId) bounds hj nondup

/-- Distinct keys can occupy transaction-local slots in consecutive serializations. -/
theorem RewardDbTxn.reserializes_distinct_keys (tx₁ tx₂ : RewardDbTxn) (L : RewardDbLayout)
    (c d : AccountDb) (bounds₁ : AgaveTxBounds c tx₁.metas tx₁.signers tx₁.ix)
    (bounds₂ : AgaveTxBounds d tx₂.metas tx₂.signers tx₂.ix)
    {i j : Nat} (hi : i < tx₁.metas.length) (hj : j < tx₂.metas.length)
    (nd₁ : ((txAccSpecs c tx₁.metas tx₁.signers)[i]'(txAccSpecs_length c tx₁.metas tx₁.signers ▸ hi)).isDup = false)
    (nd₂ : ((txAccSpecs d tx₂.metas tx₂.signers)[j]'(txAccSpecs_length d tx₂.metas tx₂.signers ▸ hj)).isDup = false)
    (different : (tx₁.metas[i]'hi).key ≠ (tx₂.metas[j]'hj).key) :
    accKey (tx₁.serialize L c) (accPtr ACC_MEM_LO (txAccSpecs c tx₁.metas tx₁.signers) i) ≠
      accKey (tx₂.serialize L d) (accPtr ACC_MEM_LO (txAccSpecs d tx₂.metas tx₂.signers) j) := by
  rw [tx₁.serialized_key L c bounds₁ hi nd₁, tx₂.serialized_key L d bounds₂ hj nd₂]
  exact different

def RewardDbTxn.execute (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : AccountDb :=
  executeChainTxnWithCpi c L.progId RewardModule.dispatch tx.metas tx.signers tx.ix defaultCpiHandler

/-- Read a persistent word through this transaction's freshly serialized non-duplicate slot. -/
theorem RewardDbTxn.serialized_word (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {acct : ChainAcct} (existsAcct : c.accts (tx.metas[j]'hj).key = some acct)
    (off : UInt64) (fits : off.toNat + 8 ≤ acct.data.size) :
    (tx.serialize L c).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) =
      dbWord c (tx.metas[j]'hj).key off := by
  unfold RewardDbTxn.serialize dbWord dbData Chain.acctOrEmpty
  rw [serializeTxWithCpi_default, existsAcct]
  exact ChainLiveness.serializeTx_slot_readU64_at c tx.metas tx.signers tx.ix L.progId
    bounds hj nondup existsAcct off fits

/-- Settled flags and account tags have the same transaction-local readback as accounting words. -/
theorem RewardDbTxn.serialized_byte (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix) {j : Nat} (hj : j < tx.metas.length)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    {acct : ChainAcct} (existsAcct : c.accts (tx.metas[j]'hj).key = some acct)
    (off : UInt64) (fits : off.toNat < acct.data.size) :
    (tx.serialize L c).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) =
      dbByte c (tx.metas[j]'hj).key off := by
  unfold RewardDbTxn.serialize dbByte dbData Chain.acctOrEmpty
  rw [serializeTxWithCpi_default, existsAcct]
  exact ChainLiveness.serializeTx_slot_readU8_at c tx.metas tx.signers tx.ix L.progId
    bounds hj nondup existsAcct off fits

/-- A compiled post-state word survives writable commit when the slot owner and length are framed. -/
theorem RewardDbTxn.committed_word (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (post : SvmState) (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {key : Pubkey} {acct : ChainAcct} (existsAcct : c.accts key = some acct)
    {j : Nat} (hj : j < tx.metas.length) (keyEq : (tx.metas[j]'hj).key = key)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (writable : (tx.metas[j]'hj).isWritable = true)
    (metadata : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x → post.mem x = (tx.serialize L c).mem x)
    (off : UInt64) (fits : off.toNat + 8 ≤ acct.data.size) :
    dbWord (commitTx c tx.metas tx.signers post) key off =
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) := by
  have meta' : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (serializeTx c tx.metas tx.signers tx.ix L.progId).mem x := by
    simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using metadata
  obtain ⟨nextAcct, present, _, _, readback⟩ :=
    ChainLiveness.commitTx_writable_slot_u64 c tx.metas tx.signers tx.ix L.progId post
      bounds existsAcct hj keyEq nondup writable meta' off fits rfl
  unfold dbWord dbData Chain.acctOrEmpty
  rw [present]
  exact readback

/-- Writable commit also preserves byte observations, including the settled flag. -/
theorem RewardDbTxn.committed_byte (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb)
    (post : SvmState) (bounds : AgaveTxBounds c tx.metas tx.signers tx.ix)
    {key : Pubkey} {acct : ChainAcct} (existsAcct : c.accts key = some acct)
    {j : Nat} (hj : j < tx.metas.length) (keyEq : (tx.metas[j]'hj).key = key)
    (nondup : ((txAccSpecs c tx.metas tx.signers)[j]'(txAccSpecs_length c tx.metas tx.signers ▸ hj)).isDup = false)
    (writable : (tx.metas[j]'hj).isWritable = true)
    (metadata : ∀ x, inSlotOwnerDataLen
      (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x → post.mem x = (tx.serialize L c).mem x)
    (off : UInt64) (fits : off.toNat < acct.data.size) :
    dbByte (commitTx c tx.metas tx.signers post) key off =
      post.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) + off) := by
  have meta' : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c tx.metas tx.signers) j) x →
      post.mem x = (serializeTx c tx.metas tx.signers tx.ix L.progId).mem x := by
    simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using metadata
  have writableKey : metaIsWritable tx.metas key = true :=
    keyEq ▸ ChainLiveness.metaIsWritable_of_getElem tx.metas hj writable
  obtain ⟨_, present, _, _, _, bytes, _, _, _, _⟩ :=
    commitTx_writable_slot_read c tx.metas tx.signers tx.ix L.progId post key acct bounds
      existsAcct j hj keyEq nondup writableKey (fun x hx => meta' x (Or.inl hx)) (fun x hx => meta' x (Or.inr hx))
  unfold dbByte dbData Chain.acctOrEmpty
  rw [present]
  have readback := bytes off.toNat fits
  rw [UInt64.ofNat_toNat] at readback
  exact readback

/-- Read-only and omitted pubkeys retain all persistent bytes after writable commit. -/
theorem RewardDbTxn.committed_readonly (tx : RewardDbTxn) (c : AccountDb) (post : SvmState)
    {key : Pubkey} (readonly : metaIsWritable tx.metas key = false) :
    dbData (commitTx c tx.metas tx.signers post) key = dbData c key := by
  unfold dbData Chain.acctOrEmpty
  rw [commitTx_readOnly_eq c tx.metas tx.signers post readonly]

/-- A successful real dispatch followed by writable-account commit. No post-invariant is assumed. -/
def RewardDbTxn.Succeeds (tx : RewardDbTxn) (L : RewardDbLayout) (c d : AccountDb) : Prop :=
  (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey ∧
  ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
    d = commitTx c tx.metas tx.signers post

theorem RewardDbTxn.Succeeds.execute {tx : RewardDbTxn} {L : RewardDbLayout} {c d : AccountDb}
    (run : tx.Succeeds L c d) : tx.execute L c = d := by
  obtain ⟨_, post, run, rfl⟩ := run
  unfold RewardDbTxn.execute executeChainTxnWithCpi
  change (match RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
    | .ok () s => commitTx c tx.metas tx.signers s | .err _ _ => c) = _
  rw [run]

/-- Failed dispatches roll back the persistent database, including every account's lamports. -/
theorem RewardDbTxn.revert {tx : RewardDbTxn} {L : RewardDbLayout} {c : AccountDb}
    {code : UInt64} {failed : SvmState}
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
    tx.execute L c = c := by
  unfold RewardDbTxn.execute executeChainTxnWithCpi
  change (match RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
    | .ok () s => commitTx c tx.metas tx.signers s | .err _ _ => c) = _
  rw [run]

/-- Compiled accounting discharges cross a writable commit given readback, shape, and binding. -/
theorem RewardDbTxn.compiled_preserves_inv {tx : RewardDbTxn} {L L' : RewardDbLayout} {c : AccountDb}
    {view nextView : Pubkey → AccountView} {post : SvmState}
    (inv : RewardDbInv L c) (before : RewardDbReadback L c view (tx.serialize L c))
    (compiled : Percolator.Verify.AbstractRewardFullTrace.FullCompiledRewardStep
      (L.atViews view) (tx.serialize L c) (L'.atViews nextView) post)
    (after : RewardDbReadback L' (commitTx c tx.metas tx.signers post) nextView post)
    (shape : RewardDbShape L') (binding : RewardDbBinding L' (commitTx c tx.metas tx.signers post)) :
    RewardDbInv L' (commitTx c tx.metas tx.signers post) := by
  have trace := (Percolator.Verify.AbstractRewardFullTrace.FullCompiledRewardTrace.refl _ _).step compiled
  exact RewardDbInv.of_atViews
    (Percolator.Verify.AbstractRewardFullTrace.fullCompiledRewardTrace_preserves_inv (inv.atViews before) trace)
    after shape binding

end Percolator.Verify.AbstractRewardAccountReadback

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountReadback."
