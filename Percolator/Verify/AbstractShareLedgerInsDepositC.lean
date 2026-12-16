import Percolator.Verify.AbstractShareLedgerInsDepositB
namespace Percolator.Verify.AbstractShareLedgerInsDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)
theorem bundle_readU64 {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 8 ≤ (b.acct ⟨i, hi⟩).data.size) :
    initial.readU64 (b.dataPtr i + off) = byteArrayReadU64 (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readU64 (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readU64 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit
theorem bundle_readPubkey {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 32 ≤ (b.acct ⟨i, hi⟩).data.size) :
    readPubkey initial (b.dataPtr i + off) = byteArrayReadPubkey (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readPubkey (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readPubkey c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit
/-- Ledger conclusion of a successful insurance deposit, from the execution facts of the handler run. -/
theorem deposit_ledger_finish {progId pool : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {keys : List Pubkey} {dead : Nat} {a : InsLiquidityAccounts} {call : CpiCallArgs}
    {initial navState priced initialized written u final : SvmState} {nav minted newTotal : UInt64}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (initialMem : initial.mem = (serializeTx c metas signers ix progId).mem)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial)
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    (epool : a.pool = b.slotPtr 0) (erec : a.receipt = b.slotPtr 1)
    (navMem : MemStackOr initial navState fun _ => False)
    (clean : ∀ {p n : Ptr}, SpanValid p n → AccMemUnchanged initial priced p n)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recSize : (b.acct 1).data.size = InsRecOff.size.toNat)
    (fields : DepositFields a initial written minted newTotal)
    (equation : DepositPriceEquation (initial.readU64 (a.ix.ptr + 1))
      (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)) nav minted newTotal) (layout : DepositLayout a)
    (initFrame : MemStackOr priced initialized (inSpan a.receipt.dataPtr InsRecOff.size))
    (oldFields : priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 ∨
      (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey priced (a.receipt.dataPtr + InsRecOff.pool) = accKey priced a.pool))
    (poolMagic : written.readU32 (a.pool.dataPtr + InsPoolOff.magic) =
      initialized.readU32 (a.pool.dataPtr + InsPoolOff.magic))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (readback : DepositReadback b written final) (facts : DepositCpiFrame b pool call written u final)
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound progId pool (commitTx c metas signers final) k ↔ InsRecBound progId pool c k))
    (owned : ∀ (k : Pubkey) (acct : ChainAcct), k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some acct →
      acct.owner = progId → ∃ a', (commitTx c metas signers final).accts k = some a' ∧
        a'.owner = acct.owner ∧ a'.data = acct.data) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' (commitTx c metas signers final) ∧
      (dead = 0 ∨ dead' = dead) ∧ insPendingSum (commitTx c metas signers final) keys' = insPendingSum c keys ∧
      dead' = if b.key 0 = pool then
        deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav.toNat dead else dead := by
  have sizeNat (i : Fin 10) := bundle_acct_size_toNat b (nd i)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have read32 (i : Fin 10) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      initial.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat :=
    bundle_readU32 b initialMem i.val i.isLt (nd i) off fit
  have read64 (i : Fin 10) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      initial.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat :=
    bundle_readU64 b initialMem i.val i.isLt (nd i) off fit
  have readKey (i : Fin 10) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
      readPubkey initial (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat :=
    bundle_readPubkey b initialMem i.val i.isLt (nd i) off fit
  have oldMagic := (clean layout.receiptSpan).readU32 (off := InsRecOff.magic) layout.receiptSpan (by decide)
  have oldBinding := (clean layout.receiptSpan).readPubkey (off := InsRecOff.pool) layout.receiptSpan (by decide)
  have oldPoolKey := (clean layout.poolKey).readPubkey (off := 0) layout.poolKey (by decide)
  simp only [u64_add_0] at oldPoolKey
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).1
  have magicRead := read32 1 InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have sharesRead := read64 1 InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have pendingRead := read64 1 InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  change initial.readU64 (b.dataPtr 1 + InsRecOff.shares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat at sharesRead
  change initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.pendingWithdrawShares.toNat at pendingRead
  have bindingRead := readKey 1 InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have totalRead := read64 0 InsPoolOff.totalShares (Nat.le_trans (by decide) poolSize)
  have delayRead := read64 0 InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) poolSize)
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.totalShares.toNat at totalRead
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat at delayRead
  have oldReceipt := oldFields
  simp only [accKey] at oldReceipt keyPool
  rw [← oldMagic, ← oldBinding, ← oldPoolKey, keyPool, erec] at oldReceipt
  change initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = 0 ∨
    (initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0) at oldReceipt
  have magicRead' : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (b.acct 1).data InsRecOff.magic.toNat := magicRead
  have bindingRead' : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) =
      byteArrayReadPubkey (b.acct 1).data InsRecOff.pool.toNat := bindingRead
  rw [magicRead', bindingRead'] at oldReceipt
  have magicReadZero : initial.readU32 (b.dataPtr 1 + 0) = byteArrayReadU32 (b.acct 1).data 0 := magicRead'
  have receiptPresent : ∃ old, c.accts (b.key 1) = some old := by
    cases lookup : c.accts (b.key 1) with
    | some old => exact ⟨old, rfl⟩
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      have positive : InsRecOff.size.toNat = 136 := rfl
      omega
  obtain ⟨poolRead, poolFrame⟩ := facts.1 0 wp poolOwner
  obtain ⟨recRead, _⟩ := facts.1 1 wr recOwner
  have poolUnchanged := initFrame.accMemUnchanged layout.poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm layout.separate) hit)
  have poolMagicBefore := (clean layout.poolSpan).readU32 (off := InsPoolOff.magic) layout.poolSpan (by decide)
  have initializedMagic := poolUnchanged.readU32 (off := InsPoolOff.magic) layout.poolSpan (by decide)
  have writtenMagic : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL := by
    rw [← epoolData]
    exact poolMagic.trans (initializedMagic.symm.trans (poolMagicBefore.symm.trans admission.poolMagic))
  have poolPostMagic : byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_INS_POOL := by
    rw [poolRead.data_eq]
    rw [byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) poolSize) (by
      have := poolRead.span_valid.2
      omega)]
    have unchanged := poolFrame.readU32 (b.slot_spanValid (nd 0)).1 (off := InsPoolOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) poolSize)
    exact unchanged.symm.trans writtenMagic
  obtain ⟨totalPost, sharesPost, pendingPost, magicPost, bindingPost, delayPost⟩ := readback
  have totalNav : navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) =
      initial.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) := by
    exact ((navMem.accMemUnchanged layout.poolSpan (fun _ _ hit => hit)).readU64
      layout.poolSpan (off := InsPoolOff.totalShares) (by decide)).symm
  apply ins_deposit_ledger_cases (target := b.key 0) (rec := b.key 1) (minted := minted.toNat)
    (nav := nav.toNat) (amount := (initial.readU64 (a.ix.ptr + 1)).toNat) inv
  · exact poolSize
  · rw [poolRead.data_size_eq]
    exact poolSize
  · intro tracked
    obtain ⟨old, oldLookup, _, oldSize, _⟩ := inv.poolLive
    have oldAccount : b.acct 0 = old := by
      change c.acctOrEmpty (b.key 0) = old
      rw [tracked, AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup]
    exact ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
      poolRead.data_size_eq.trans (congrArg (fun a => a.data.size) oldAccount |>.trans oldSize), poolPostMagic⟩
  · exact recSize
  · rcases oldReceipt with zero | valid
    · exact Or.inl zero
    · obtain ⟨old, oldLookup⟩ := receiptPresent
      have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup
      exact Or.inr ⟨old, oldLookup, oldAccount ▸ recOwner, oldAccount ▸ recSize,
        oldAccount ▸ valid.1, oldAccount ▸ valid.2⟩
  · exact ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize,
      magicPost.trans (by simpa only [erecData, insReceiptLayout] using fields.magic),
      bindingPost.trans (by simpa only [erecData] using fields.binding.trans keyPool)⟩
  · exact identity
  · exact owned
  · rw [sharesPost]
    have changed := fields.shares
    simpa only [erecData, magicReadZero, sharesRead, beq_iff_eq, insSharesOf, TxSlotBundle.acct,
      InsRecOff.magic, UInt64.reduceToNat] using changed
  · rw [pendingPost]
    have pending := congrArg UInt64.toNat fields.pending
    simpa only [erecData, magicReadZero, pendingRead, beq_iff_eq, apply_ite,
      UInt64.reduceToNat, insPendingOf, TxSlotBundle.acct, InsRecOff.magic] using pending
  · rw [delayPost]
    have delay := congrArg UInt64.toNat fields.delay
    simpa only [epoolData, delayRead, insDelayOf, TxSlotBundle.acct] using delay
  · have totalWritten : written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) = newTotal := by
      simpa only [epoolData] using fields.total
    rw [totalPost, totalWritten]
    unfold DepositPriceEquation at equation
    rw [totalNav, epoolData, totalRead] at equation
    simpa only [insTotalShares, TxSlotBundle.acct] using equation
end Percolator.Verify.AbstractShareLedgerInsDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsDeposit."
