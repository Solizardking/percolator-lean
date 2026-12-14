import Percolator.Verify.TypedShareLedgerOps

/-!
Insurance share-ledger algebra for deposit and withdrawal readbacks.

These lemmas retain all zero-share receipts in a virgin ledger. The receipt enumeration
is extended only when the deposited receipt is absent. Handler-to-chain refinements
must supply the readback and receipt-identity facts explicitly.
-/

namespace Percolator.Verify.TypedShareLedgerIns

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps

private theorem mk_ins_inv {progId pool : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c)
    (live : isLiveInsPool progId c pool)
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
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c)
    (created : InsRecBound progId pool c' rec)
    (others : ∀ k, k ≠ rec → (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k)) :
    ReceiptEnumeration insReceiptLayout progId pool (depositKeys rec keys) c' := by
  unfold depositKeys
  split
  · rename_i member
    refine receipts.topup fun k => ?_
    by_cases eq : k = rec
    · exact eq ▸ iff_of_true created (receipts.sound rec member)
    · exact others k eq
  · rename_i fresh
    exact receipts.fresh fresh created others

/-- A virgin supply forces the complete sum, and hence every listed receipt share, to zero. -/
theorem virgin_receipt_zero {progId pool : Pubkey} {c : Chain} {keys : List Pubkey}
    (inv : InsShareLedgerInv progId pool keys 0 c) {rec : Pubkey} (member : rec ∈ keys) :
    insSharesOf c rec = 0 := by
  have totalZero : insTotalShares c pool = 0 := by
    rcases inv.phase with virgin | fixed
    · exact virgin.2
    · have positive : 0 < DEAD_INS_SHARES.toNat := by decide
      omega
  have bound := le_sumMap_of_mem (f := insSharesOf c) member
  have sum := inv.totalShares_eq
  change insTotalShares c pool = (keys.map (insSharesOf c)).sum + 0 at sum
  omega

/-- The sum update uses one key list for fresh receipts, top-ups, and virgin deposits. -/
theorem deposit_share_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} {minted : Nat}
    (nodup : keys.Nodup)
    (changed : insSharesOf c' rec = (if rec ∈ keys then insSharesOf c rec else 0) + minted)
    (others : ∀ k ∈ keys, k ≠ rec → insSharesOf c' k = insSharesOf c k) :
    insSharesSum c' (depositKeys rec keys) = insSharesSum c keys + minted := by
  unfold depositKeys
  split
  · rename_i member
    have replace := sumMap_replace nodup member others
    rw [ite_eq_left member] at changed
    change (keys.map (insSharesOf c')).sum = (keys.map (insSharesOf c)).sum + minted
    omega
  · rename_i fresh
    rw [ite_eq_right fresh, Nat.zero_add] at changed
    have same := sumMap_congr (fun k member => others k member (fun eq => fresh (eq ▸ member)))
    change insSharesOf c' rec + (keys.map (insSharesOf c')).sum =
      (keys.map (insSharesOf c)).sum + minted
    omega

/-- Deposit readbacks preserve the ledger, including pre-existing zero-share receipts at zero supply. -/
theorem ins_deposit_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead minted nav amount : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (live : isLiveInsPool progId c' pool)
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
    ∃ dead', InsShareLedgerInv progId pool (depositKeys rec keys) dead' c' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead := by
  have oldSum := inv.totalShares_eq
  have sum := deposit_share_sum inv.receipts.nodup changed shares
  have arith : ∃ dead', insTotalShares c' pool =
      insSharesSum c' (depositKeys rec keys) + dead' ∧
      DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c' pool) dead' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead := by
    rcases pricing with first | later
    · have initialZero : insSharesSum c keys = 0 := by omega
      have postSum : insSharesSum c' (depositKeys rec keys) = minted := by omega
      refine ⟨nav + DEAD_INS_SHARES.toNat, by omega, Or.inr (by omega), Or.inl (by omega), ?_⟩
      simp only [deadAfterDeposit, first.1, ite_true]
    · have minimum := deadPhase_supply_positive inv.phase later.1
      have positive : DEAD_INS_SHARES.toNat = 1000 := by decide
      exact ⟨dead, by omega, Or.inr minimum, Or.inr rfl, (deadAfterDeposit_later (by omega)).symm⟩
  obtain ⟨dead', total, phase, fixed, exactDead⟩ := arith
  refine ⟨dead', mk_ins_inv (deposit_receipts inv.receipts created identity) live total phase ?_ ?_,
    fixed, exactDead⟩
  · intro k member
    by_cases eq : k = rec
    · subst k
      rw [changed, pending]
      by_cases old : rec ∈ keys
      · simp only [ite_eq_left old]
        exact Nat.le_trans (inv.pending_le rec old) (Nat.le_add_right _ _)
      · simp only [ite_eq_right old, Nat.zero_le]
    · have old := mem_depositKeys member eq
      rw [shares k old eq, pendingOthers k old eq]
      exact inv.pending_le k old
  · intro k member nonzero
    rw [delay]
    by_cases eq : k = rec
    · subst k
      by_cases old : rec ∈ keys
      · exact inv.pending_delay rec old (by simpa only [pending, ite_eq_left old] using nonzero)
      · simp only [pending, ite_eq_right old] at nonzero
        exact False.elim (nonzero rfl)
    · have old := mem_depositKeys member eq
      exact inv.pending_delay k old ((pendingOthers k old eq) ▸ nonzero)

/-- A withdrawal covered by the receipt burns exactly the same amount from the complete sum. -/
theorem ins_withdraw_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead burn : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (live : isLiveInsPool progId c' pool)
    (oldReceipt : InsRecBound progId pool c rec)
    (identity : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k)
    (covered : burn ≤ insSharesOf c rec)
    (total : insTotalShares c' pool = insTotalShares c pool - burn)
    (changed : insSharesOf c' rec = insSharesOf c rec - burn)
    (shares : ∀ k ∈ keys, k ≠ rec → insSharesOf c' k = insSharesOf c k)
    (pending : insPendingOf c' rec = if insDelayOf c pool = 0 then insPendingOf c rec
      else insPendingOf c rec - burn)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k)
    (delay : insDelayOf c' pool = insDelayOf c pool) :
    InsShareLedgerInv progId pool keys dead c' := by
  have member := inv.receipts.complete rec oldReceipt
  have sum := withdraw_share_sum inv.receipts.nodup member inv.totalShares_eq covered changed shares
  have phase : DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c' pool) dead :=
    inv.phase.elim (fun v => Or.inl ⟨v.1, by omega⟩) Or.inr
  refine mk_ins_inv (inv.receipts.topup identity) live (total.trans sum) phase ?_ ?_
  · intro k hk
    by_cases eq : k = rec
    · subst k
      rw [pending, changed]
      by_cases disabled : insDelayOf c pool = 0
      · rw [ite_eq_left disabled]
        by_cases zero : insPendingOf c rec = 0
        · simp [zero]
        · exact False.elim (inv.pending_delay rec member zero disabled)
      · rw [ite_eq_right disabled]
        exact Nat.sub_le_sub_right (inv.pending_le rec member) burn
    · rw [shares k hk eq, pendingOthers k hk eq]
      exact inv.pending_le k hk
  · intro k hk nonzero
    rw [delay]
    by_cases eq : k = rec
    · subst k
      refine inv.pending_delay rec member fun zero => ?_
      rw [pending, zero] at nonzero
      split at nonzero
      · exact nonzero rfl
      · exact nonzero (Nat.zero_sub burn)
    · exact inv.pending_delay k hk ((pendingOthers k hk eq) ▸ nonzero)

/-- Framing the tracked pool and its receipt fields preserves both the keys and exact dead shares. -/
theorem ins_other_pool_ledger {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (live : isLiveInsPool progId c' pool)
    (identity : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k)
    (total : insTotalShares c' pool = insTotalShares c pool)
    (shares : ∀ k ∈ keys, insSharesOf c' k = insSharesOf c k)
    (pending : ∀ k ∈ keys, insPendingOf c' k = insPendingOf c k)
    (delay : insDelayOf c' pool = insDelayOf c pool) :
    InsShareLedgerInv progId pool keys dead c' := by
  refine mk_ins_inv (inv.receipts.topup identity) live ?_ (total ▸ inv.phase) ?_ ?_
  · rw [total, show insSharesSum c' keys = insSharesSum c keys from sumMap_congr shares]
    exact inv.totalShares_eq
  · intro k member
    rw [shares k member, pending k member]
    exact inv.pending_le k member
  · intro k member nonzero
    rw [delay]
    exact inv.pending_delay k member ((pending k member) ▸ nonzero)

private theorem opt_loadU64_ok {β : Type} {cond : Prop} [Decidable cond] {p : Ptr} {off : UInt64}
    {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, v = (if cond then s.readU64 (p + off) else 0) ∧ f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at h
    exact ⟨_, by simp only [hc, ite_true], SvmPeel.bind_loadU64_ok h⟩
  · exact ⟨0, by simp only [hc, ite_false], by simpa only [hc, ite_false, pure_bind] using h⟩

private theorem bind_if_ok {α β : Type} {cond : Prop} [Decidable cond] {x y : SolanaM α}
    {f : α → SolanaM β} {r : β} {v w : SvmState}
    (h : (if cond then x >>= f else y >>= f) v = .ok r w) :
    ∃ z u, (if cond then x else y) v = .ok z u ∧ f z u = .ok r w := by
  by_cases hc : cond
  · simp only [hc, ite_true] at h ⊢
    exact (bind_ok_iff ..).mp h
  · simp only [hc, ite_false] at h ⊢
    exact (bind_ok_iff ..).mp h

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
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 1)
    (failed : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error state => rfl
  | ok result state =>
    cases result
    have selected := ins_dispatch_deposit_run parsed read run
    rw [failed] at selected
    contradiction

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

private theorem ins_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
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
  canonical : ∀ v ∈ [a.pool, a.receipt, a.owner, a.dex, a.market, a.token,
      a.mint, a.vault, a.tokenProgram, a.core],
    AccountView.requireNonDup v PErr.aliasedAccounts s = .ok () s
  poolWritable : s.readU8 (a.pool + ABI.accIsWritableOffset) ≠ 0
  receiptWritable : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  ownerSigner : s.readU8 (a.owner + ABI.accIsSignerOffset) ≠ 0
  poolOwner : accOwner s a.pool = readPubkey s a.program
  poolSize : InsPoolOff.size ≤ s.readU64 (a.pool + ABI.accDataLenOffset)
  poolMagic : s.readU32 (a.pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL

open Percolator.Verify.TypedModuleMathAndIns in
/-- Deposit exposes parsing, pricing, optional zero-magic initialization, writes, and the Core CPI.
The handler uses cursor parsing and an already allocated receipt, with no System creation calls. -/
theorem ins_deposit_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleDeposit input s = .ok () t) :
    ∃ a : InsLiquidityAccounts, InsLiquidityAdmission a input s ∧
      ∃ (kind : UInt8) (minShares nav : UInt64) (navState : SvmState)
        (minted newTotal : UInt64) (priced initialized : SvmState) (accs : Ptr) (cpiStart cpiEnd : SvmState),
        peekPoolKind input s = .ok kind s ∧
        minShares = (if a.ix.len ≥ 17 then s.readU64 (a.ix.ptr + 9) else 0) ∧
        s.readU64 (a.ix.ptr + 1) > 0 ∧
        depositNav kind a.market.dataPtr s = .ok nav navState ∧
        accOwner navState a.receipt = readPubkey navState a.program ∧
        navState.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
        (if navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) == 0 then do
          SolanaM.require (decide (s.readU64 (a.ix.ptr + 1) > DEAD_INS_SHARES)) PErr.invalidParams
          let total ← checkedAdd64 nav (s.readU64 (a.ix.ptr + 1))
          pure (s.readU64 (a.ix.ptr + 1) - DEAD_INS_SHARES, total)
        else do
          SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
          let minted ← Math.mulDiv64 (s.readU64 (a.ix.ptr + 1))
            (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)) nav
          SolanaM.require (decide (minted > 0)) PErr.invalidParams
          let total ← checkedAdd64 (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)) minted
          pure (minted, total)) navState = .ok (minted, newTotal) priced ∧
        minted ≥ minShares ∧
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized ∧
        (do
          let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
          let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
          let newShares ← checkedAdd64 oldShares minted
          let slot ← InsuranceModule.getClockSlot
          storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
          storeU64 a.receipt.dataPtr InsRecOff.shares newShares
          storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
          storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.minShares
            (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
          let accs ← stackAlloc 56
          storeU64 accs 0 a.dex
          storeU64 accs 8 a.market
          storeU64 accs 16 a.owner
          storeU64 accs 24 a.token
          storeU64 accs 32 a.mint
          storeU64 accs 40 a.vault
          storeU64 accs 48 a.tokenProgram
          pure accs) initialized = .ok accs cpiStart ∧
        cpiDepositInsurance a.core accs (s.readU64 (a.ix.ptr + 1)) (poolDepositOp kind)
          cpiStart = .ok () cpiEnd ∧
        log64 EVT_INS_DEPOSIT (s.readU64 (a.ix.ptr + 1)) minted newTotal nav cpiEnd = .ok () t := by
  unfold InsuranceModule.handleDeposit at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := ins_peek_readonly peek
  subst u
  unfold InsuranceModule.handleDepositK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨minShares, minEq, run⟩ := opt_loadU64_ok run
  svm_symexec run using [requireMarketId]
  obtain ⟨nav, navState, navRun, run⟩ := (bind_ok_iff ..).mp run
  svm_symexec run
  simp only [← bind_assoc] at run
  obtain ⟨⟨minted, newTotal⟩, priced, priceRun, run⟩ := bind_if_ok run
  svm_symexec run
  let writes : SolanaM Ptr := do
    let oldShares ← loadU64 (AccountView.dataPtr receipt) InsRecOff.shares
    let oldMin ← loadU64 (AccountView.dataPtr receipt) InsRecOff.minShares
    let newShares ← checkedAdd64 oldShares minted
    let slot ← InsuranceModule.getClockSlot
    storeU64 pool.dataPtr InsPoolOff.totalShares newTotal
    storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newShares
    storeU32 (AccountView.dataPtr receipt) InsRecOff.lastDepositBucket
      ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
    storeU64 (AccountView.dataPtr receipt) InsRecOff.lastDepositSlot slot
    storeU64 (AccountView.dataPtr receipt) InsRecOff.startSlot slot
    storeU64 (AccountView.dataPtr receipt) InsRecOff.minShares
      (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
    let accs ← stackAlloc 56
    storeU64 accs 0 dex
    storeU64 accs 8 mkt
    storeU64 accs 16 owner
    storeU64 accs 24 srcTok
    storeU64 accs 32 mint
    storeU64 accs 40 vaultPda
    storeU64 accs 48 tokProg
    pure accs
  let tail : Unit → SolanaM Unit := fun _ => writes >>= fun accs => do
    cpiDepositInsurance percProg accs (s.readU64 (ix.ptr + 1)) (poolDepositOp kind)
    log64 EVT_INS_DEPOSIT (s.readU64 (ix.ptr + 1)) minted newTotal nav
  have joined : (if priced.readU32 ((AccountView.dataPtr receipt) + InsRecOff.magic) == 0 then
      (do
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr receipt) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy ((AccountView.dataPtr receipt) + InsRecOff.pool) pool.keyPtr
        pubkeyCopy ((AccountView.dataPtr receipt) + InsRecOff.owner) (AccountView.keyPtr owner)) >>= tail
    else
      (do
        SolanaM.require (priced.readU32 ((AccountView.dataPtr receipt) + InsRecOff.magic) ==
          MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq ((AccountView.dataPtr receipt) + InsRecOff.pool) pool.keyPtr)
          IErr.poolMismatch
        SolanaM.require (← pubkeyEq ((AccountView.dataPtr receipt) + InsRecOff.owner)
          (AccountView.keyPtr owner)) PErr.ownerMismatch) >>= tail) priced = .ok () t := by
    simpa only [tail, writes, bind_assoc, pure_bind] using run
  obtain ⟨⟨⟩, initialized, initRun, run⟩ := bind_if_ok joined
  obtain ⟨accs, cpiStart, writesRun, run⟩ := (bind_ok_iff ..).mp run
  dsimp only [writes] at writesRun
  obtain ⟨⟨⟩, cpiEnd, cpiRun, logRun⟩ := (bind_ok_iff ..).mp run
  have length : 9 ≤ ix.len.toNat := hreq.2.elim (fun eq => eq ▸ by decide) fun large =>
    Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp large)
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, length, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      by simp only [List.forall_mem_cons]
         exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
           hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
           hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩,
      hreq_1, hreq_2, hreq_3, hreq_8, hreq_9, hreq_10⟩,
    kind, minShares, nav, navState, minted, newTotal, priced, initialized, accs, cpiStart, cpiEnd,
    peek, minEq, hreq_11, navRun, hreq_21, hreq_22, by simpa only [bind_assoc] using priceRun,
    hreq_23, initRun, writesRun, cpiRun, logRun⟩

open Percolator.Verify.TypedModuleMathAndIns in
/-- Successful deposit execution supplies its actual parsed accounts and admission checks. -/
theorem ins_deposit_admission {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleDeposit input s = .ok () t) :
    ∃ a : InsLiquidityAccounts, InsLiquidityAdmission a input s :=
  let ⟨a, adm, _⟩ := ins_deposit_split run
  ⟨a, adm⟩

open Percolator.Verify.TypedModuleMathAndIns in
/-- Optional receipt initialization retains the pool and initializes the receipt ledger fields. -/
theorem ins_deposit_initialize_frame {a : InsLiquidityAccounts} {priced initialized : SvmState}
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (poolKey : SpanValid a.pool.keyPtr 32)
    (_ownerKey : SpanValid a.owner.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (run : (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized) :
    MemStackOr priced initialized (inSpan a.receipt.dataPtr InsRecOff.size) ∧
      initialized.stackSp = priced.stackSp ∧
      initialized.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + InsRecOff.shares)) ∧
      initialized.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)) ∧
      initialized.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey initialized (a.receipt.dataPtr + InsRecOff.pool) = accKey priced a.pool ∧
      initialized.cpiHandler = priced.cpiHandler := by
  split at run
  · rename_i fresh
    svm_symexec run
    have zero := zeroWords_span receiptSpan (by decide) (by assumption)
    have zeroHandler := zeroWords_cpiPres a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
      priced () _ (by assumption)
    have sharesZero := readU64_zero_of_span receiptSpan (off := InsRecOff.shares) (by decide) zero.1
    have pendingZero := readU64_zero_of_span receiptSpan
      (off := InsRecOff.pendingWithdrawShares) (by decide) zero.1
    refine ⟨by svm_pres_close, by svm_pres_close, ?_, ?_, by svm_pres_close, by svm_pres_close,
      Eq.trans (by svm_pres_close) zeroHandler⟩
    · simp only [fresh, ite_true]
      rw [← sharesZero]
      svm_pres_close
    · simp only [fresh, ite_true]
      rw [← pendingZero]
      svm_pres_close
  · rename_i old
    svm_symexec run
    subst initialized
    exact ⟨MemStackOr.refl _ _, rfl, by simp [old], by simp [old], hreq, hreq_1, rfl⟩

private theorem ins_deposit_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold InsuranceModule.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

open Percolator.Verify.TypedModuleMathAndIns in
/-- The deposit stores change only pool supply and receipt data, plus the descending stack. -/
theorem ins_deposit_writes_frame {a : InsLiquidityAccounts} {initialized written : SvmState}
    {minted newTotal : UInt64} {accs : Ptr}
    (room : 97 ≤ initialized.stackSp.toNat)
    (stackHi : initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (run : (do
          let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
          let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
          let newShares ← checkedAdd64 oldShares minted
          let slot ← InsuranceModule.getClockSlot
          storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
          storeU64 a.receipt.dataPtr InsRecOff.shares newShares
          storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
          storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.minShares
            (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
          let accs ← stackAlloc 56
          storeU64 accs 0 a.dex
          storeU64 accs 8 a.market
          storeU64 accs 16 a.owner
          storeU64 accs 24 a.token
          storeU64 accs 32 a.mint
          storeU64 accs 40 a.vault
          storeU64 accs 48 a.tokenProgram
          pure accs) initialized = .ok accs written) :
    MemStackOr initialized written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) ∧
      MathSpecs.StackStep initialized written 96 ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = newTotal ∧
      (written.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat =
        (initialized.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat + minted.toNat ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        initialized.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) ∧
      written.readU32 (a.receipt.dataPtr + InsRecOff.magic) =
        initialized.readU32 (a.receipt.dataPtr + InsRecOff.magic) ∧
      readPubkey written (a.receipt.dataPtr + InsRecOff.pool) =
        readPubkey initialized (a.receipt.dataPtr + InsRecOff.pool) ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
        initialized.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
      written.cpiHandler = initialized.cpiHandler := by
  svm_symexec run using [ins_deposit_clock]
  have clockHandler := SvmCpiPres.getClockSlot initialized initialized.slot _ (by assumption)
  have read : written.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
      initialized.readU64 (a.receipt.dataPtr + InsRecOff.shares) + minted := by svm_pres_close
  refine ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close,
    read ▸ u64_add_toNat_noWrap hadd, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by svm_pres_close, Eq.trans (by svm_pres_close) clockHandler⟩

open Percolator.Verify.TypedModuleMathAndIns in
/-- Initialization and stores establish the exact ledger readbacks before the Core CPI. -/
theorem ins_deposit_init_writes_frame {a : InsLiquidityAccounts}
    {priced initialized written : SvmState} {minted newTotal : UInt64} {accs : Ptr}
    (room : 97 ≤ priced.stackSp.toNat)
    (stackHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (poolKey : SpanValid a.pool.keyPtr 32)
    (ownerKey : SpanValid a.owner.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (init : (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized)
    (writes : (do
          let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
          let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
          let newShares ← checkedAdd64 oldShares minted
          let slot ← InsuranceModule.getClockSlot
          storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
          storeU64 a.receipt.dataPtr InsRecOff.shares newShares
          storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
          storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
          storeU64 a.receipt.dataPtr InsRecOff.minShares
            (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
          let accs ← stackAlloc 56
          storeU64 accs 0 a.dex
          storeU64 accs 8 a.market
          storeU64 accs 16 a.owner
          storeU64 accs 24 a.token
          storeU64 accs 32 a.mint
          storeU64 accs 40 a.vault
          storeU64 accs 48 a.tokenProgram
          pure accs) initialized = .ok accs written) :
    let W := fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x
    MemStackOr priced written W ∧ MathSpecs.StackStep priced written 96 ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = newTotal ∧
      (written.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else (priced.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat) + minted.toNat ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)) ∧
      written.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey written (a.receipt.dataPtr + InsRecOff.pool) = accKey priced a.pool ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
        priced.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
      (∀ base size, SpanValid base size →
        spansDisjoint a.pool.dataPtr InsPoolOff.size base size →
        spansDisjoint a.receipt.dataPtr InsRecOff.size base size →
        AccMemUnchanged priced written base size) ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + InsRecOff.shares)) + minted ∧
      written.cpiHandler = priced.cpiHandler := by
  obtain ⟨initFrame, stackEq, shares, pending, magic, binding, initHandler⟩ :=
    ins_deposit_initialize_frame poolSpan receiptSpan separate poolKey ownerKey
      poolKeySeparate ownerKeySeparate init
  obtain ⟨writeFrame, step, total, changed, queue, stamp, bound, delay, writeHandler⟩ :=
    ins_deposit_writes_frame (stackEq ▸ room) (stackEq ▸ stackHi) poolSpan receiptSpan separate writes
  have frame : MemStackOr priced written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (initFrame.weaken (fun _ hit => Or.inr hit)).trans_same writeFrame
  have poolFrame : AccMemUnchanged priced initialized a.pool.dataPtr InsPoolOff.size :=
    initFrame.accMemUnchanged poolSpan
      (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm separate) hit)
  have raw := congrArg UInt64.ofNat changed
  simp only [UInt64.ofNat_toNat, UInt64.ofNat_add] at raw
  refine ⟨frame, (MathSpecs.StackStep.of_sp_eq 0 stackEq).trans step, total, ?_, queue.trans pending,
    stamp.trans magic, bound.trans binding, delay.trans (poolFrame.readU64 poolSpan (by decide)).symm,
    fun base size valid poolDisjoint receiptDisjoint => frame.accMemUnchanged valid fun _ hit dirty =>
      dirty.elim (not_inSpan_of_spansDisjoint poolDisjoint hit)
        (not_inSpan_of_spansDisjoint receiptDisjoint hit),
    raw.trans (shares ▸ rfl), writeHandler.trans initHandler⟩
  · rw [changed, shares]
    split
    all_goals rfl

private theorem deposit_slots_avoid_of {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (dirty : Pubkey → Prop) (h0 : dirty (b.key 0)) (h1 : dirty (b.key 1)) :
    AgaveAuto.SlotsAvoid c metas signers dirty
      (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) := by
  have avoid : AgaveAuto.SlotsAvoid c metas signers dirty (b.inDirtyDataSlots [0, 1]) := by
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i member
    have cases : i = 0 ∨ i = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun eq => Or.inl (Fin.ext eq)) (fun eq => Or.inr (Fin.ext eq))
    rcases cases with rfl | rfl
    · exact h0
    · exact h1
  refine avoid.mono fun x hit => hit.elim ?_ ?_
  · exact fun pool => ⟨0, by simp, poolCanonical, pool.1, Nat.lt_of_lt_of_le pool.2
      (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
  · exact fun receipt => ⟨1, by simp, receiptCanonical, receipt.1, Nat.lt_of_lt_of_le receipt.2
      (Nat.add_le_add_left (Nat.le_trans receiptSize (Nat.le_add_right _ _)) _)⟩

/-- The two pre-CPI data regions avoid every other transaction account, including suffix slots. -/
theorem ins_deposit_slots_avoid {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    AgaveAuto.SlotsAvoid c metas signers
      (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 3 ∨ k = b.key 4 ∨ k = b.key 5 ∨ k = b.key 7)
      (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) :=
  deposit_slots_avoid_of b poolCanonical receiptCanonical poolSize receiptSize _
    (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- NAV computation may spill a quotient to the stack but leaves account bytes and the callback intact. -/
theorem ins_deposit_nav_frame {kind : UInt8} {base : Ptr} {s t : SvmState} {nav : UInt64}
    (room : LeanSVM.Verify.MathSpecs.StackRoom s 8)
    (run : depositNav kind base s = .ok nav t) :
    LeanSVM.Verify.MathSpecs.StackStep s t 8 ∧
      SymExec.SymFrame (fun _ => False) s t ∧ t.cpiHandler = s.cpiHandler := by
  unfold depositNav at run
  svm_symexec +split run
  · have spec := LeanSVM.Verify.MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (LeanSVM.Verify.MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2⟩
  · subst t
    exact ⟨.refl _ _, .refl _ _, rfl⟩

/-- Successful share pricing supplies the natural-number equations used by the ledger algebra. -/
theorem ins_deposit_pricing {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : LeanSVM.Verify.MathSpecs.StackRoom s 8)
    (run : (if total == 0 then do
        SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
        let next ← checkedAdd64 nav amount
        pure (amount - DEAD_INS_SHARES, next)
      else do
        SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
        let minted ← Math.mulDiv64 amount total nav
        SolanaM.require (decide (minted > 0)) PErr.invalidParams
        let next ← checkedAdd64 total minted
        pure (minted, next)) s = .ok (minted, newTotal) t) :
    LeanSVM.Verify.MathSpecs.StackStep s t 8 ∧
      SymExec.SymFrame (fun _ => False) s t ∧
      t.cpiHandler = s.cpiHandler ∧
      ((total.toNat = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧
          minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
          newTotal.toNat = nav.toNat + amount.toNat) ∨
        (0 < total.toNat ∧ newTotal.toNat = total.toNat + minted.toNat)) := by
  svm_symexec +split run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    subst t
    have positive := UInt64.lt_iff_toNat_lt.mp hreq
    exact ⟨.refl _ _, .refl _ _, rfl, Or.inl ⟨congrArg UInt64.toNat hc, positive,
      u64_sub_toNat_noWrap (Nat.le_of_lt positive), u64_add_toNat_noWrap hadd⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    have spec := LeanSVM.Verify.MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (LeanSVM.Verify.MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
      Or.inr ⟨Nat.pos_of_ne_zero (fun zero => hc (UInt64.toNat_inj.mp zero)),
        u64_add_toNat_noWrap hadd⟩⟩

private theorem cursor_step {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix progId n) {i : Nat} (hi : i < n)
    {p q : AccountView} (hp : p = b.slotPtr i)
    (step : AccountView.nextCursor p (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok q (serializeTxWithCpi c metas signers ix progId hCpi)) :
    q = b.slotPtr (i + 1) := by
  subst p
  exact (SvmStep.ok.inj ((b.nextCursor_at_cpi hCpi (Nat.lt_of_lt_of_le hi b.hLen)).symm.trans
    step)).1.symm

open Percolator.Verify.TypedModuleMathAndIns in
/-- The admitted ten-account cursor prefix determines a bundle, even with an unparsed suffix. -/
theorem deposit_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : InsLiquidityAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (admission : InsLiquidityAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, (∀ i, b.nonDup i = true) ∧
      a.pool = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧
      a.owner = b.slotPtr 2 ∧
      a.dex = b.slotPtr 3 ∧
      a.market = b.slotPtr 4 ∧
      a.token = b.slotPtr 5 ∧
      a.mint = b.slotPtr 6 ∧
      a.vault = b.slotPtr 7 ∧
      a.tokenProgram = b.slotPtr 8 ∧
      a.core = b.slotPtr 9 ∧
      a.program = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed.1)).1
  have countEq := congrArg Prod.fst parsedEq
  dsimp only at countEq
  have count : 10 ≤ metas.length := by
    have lower := admission.parsed.2.1
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at lower
    simpa only [txAccSpecs_length] using lower
  let b : TxSlotBundle c metas signers ix progId 10 := mkCanonBundle bounds count
  have e0 : a.pool = b.slotPtr 0 := (congrArg (fun r => r.2.1) parsedEq).symm
  have ep : a.program = b.progIdPtr := (congrArg (fun r => r.2.2.2) parsedEq).symm
  obtain ⟨_, _, _, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := admission.parsed
  have e1 := cursor_step b (by omega) e0 c0
  have e2 := cursor_step b (by omega) e1 c1
  have e3 := cursor_step b (by omega) e2 c2
  have e4 := cursor_step b (by omega) e3 c3
  have e5 := cursor_step b (by omega) e4 c4
  have e6 := cursor_step b (by omega) e5 c5
  have e7 := cursor_step b (by omega) e6 c6
  have e8 := cursor_step b (by omega) e7 c7
  have e9 := cursor_step b (by omega) e8 c8
  refine ⟨b, ?_, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩
  intro i
  have member : b.slotPtr i.val ∈ [a.pool, a.receipt, a.owner, a.dex, a.market,
      a.token, a.mint, a.vault, a.tokenProgram, a.core] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp
  have marker := ((AccountView.requireNonDup_ok_iff ..).mp (admission.canonical _ member)).1
  have nd := nonDup_of_marker_on_validInput valid
    (txAccSpecs_length (c := c) (metas := metas) (signers := signers) ▸
      Nat.lt_of_lt_of_le i.isLt count) marker
  simpa only [b, mkCanonBundle, Bool.not_eq_true'] using nd

open Percolator.Verify.TypedModuleMathAndIns in
/-- Withdrawal authenticates the receipt and checks that the burn is covered before writing. -/
theorem ins_withdraw_admission {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleWithdraw input s = .ok () t) :
    ∃ a : InsLiquidityAccounts, InsLiquidityAdmission a input s ∧
      accOwner s a.receipt = readPubkey s a.program ∧
      s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool ∧
      s.readU64 (a.ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + InsRecOff.shares) ∧
      s.readU64 (a.receipt.dataPtr + InsRecOff.shares) ≤ s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) := by
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := ins_peek_readonly peek
  subst u
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := TypedInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      by simp only [List.forall_mem_cons]
         exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
           hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
           hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩,
      hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩,
    hreq_11, hreq_12, hreq_13, hreq_14, hreq_18, hreq_17⟩

/-- An external assignment to the caller cannot stamp the insurance receipt magic. -/
theorem strict_external_assignment_not_receipt {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId h)
    (notSystem : ¬ isSystemProgInv mem call) (notToken : ¬ isSplTokenV1Inv mem call)
    (run : h mem call = (0, proposed)) (member : info ∈ call.infos)
    (oldOwner : readPubkey { mem := mem } info.ownerPtr ≠ progId)
    (newOwner : readPubkey { mem := proposed } info.ownerPtr = progId)
    (size : 4 ≤ (memReadU64 proposed (info.lamportsPtr + 8)).toNat) :
    memReadU32 proposed info.dataPtr ≠ MAGIC_INS_RECPT := by
  have zero := env.assignZero mem call proposed notSystem notToken run
    (env.noSelf mem call proposed run) info member oldOwner newOwner
  have b0 := zero 0 (by omega)
  simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
  have magic : memReadU32 proposed info.dataPtr = 0 := by
    unfold memReadU32
    rw [b0, show proposed (info.dataPtr + 1) = 0 from zero 1 (by omega),
      show proposed (info.dataPtr + 2) = 0 from zero 2 (by omega),
      show proposed (info.dataPtr + 3) = 0 from zero 3 (by omega)]
    decide
  rw [magic]
  decide

/-- The successful syscall inherits the external callback's caller-owned byte frame. -/
theorem strict_external_cpi_owned_byte {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl x : UInt64} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem
      (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (notSystem : ¬ isSystemProgInv s.mem
      (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (member : info ∈ (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos)
    (owned : memReadU64 s.mem info.ownerPtr = progId.w0 ∧
      memReadU64 s.mem (info.ownerPtr + 8) = progId.w1 ∧
      memReadU64 s.mem (info.ownerPtr + 16) = progId.w2 ∧
      memReadU64 s.mem (info.ownerPtr + 24) = progId.w3)
    (lamports : ∀ w ∈ (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) w = true →
      ¬ inSpan w.lamportsPtr 8 x)
    (others : ∀ w ∈ (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) w = true →
      memEq32 s.mem w.ownerPtr (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).progKeyPtr = true →
      ¬ cpiAccountWritableByte s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) w x) :
    t.mem x = s.mem x := by
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have same := cpiPolicyAgave_no_reentrancy_progOwned env.policy notToken notSystem
    (successful_cpi_not_self env.noSelf run) callback member owned lamports others
  rw [writeback x]
  split
  · exact same
  · rfl

/-- Ranges outside writable lamports and callee-owned regions survive an external syscall. -/
theorem strict_external_cpi_span {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl base size : UInt64} {call : CpiInvocation}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (decoded : call = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem call) (notSystem : ¬ isSystemProgInv s.mem call)
    (lamports : ∀ x, inSpan base size x → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → ¬ inSpan w.lamportsPtr 8 x)
    (others : ∀ x, inSpan base size x → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → memEq32 s.mem w.ownerPtr call.progKeyPtr = true →
      ¬ cpiAccountWritableByte s.mem call w x) : AccMemUnchanged s t base size := by
  subst call
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  obtain ⟨frame, _, _⟩ := env.policy.2 s.mem proposed _ notToken notSystem
    (successful_cpi_not_self env.noSelf run) callback
  intro x inside
  have same : proposed x = s.mem x := frame x
    (fun w hm hw ho hd => others x inside w hm hw ho (Or.inr ⟨ho, Or.inl hd⟩))
    (lamports x inside)
    (fun w hm hw ho => ⟨fun hi => others x inside w hm hw ho (Or.inr ⟨ho, Or.inr (Or.inl hi)⟩),
      fun hl => others x inside w hm hw ho (Or.inr ⟨ho, Or.inr (Or.inr (Or.inl hl))⟩)⟩)
    (fun w hm hw ho hz hi => others x inside w hm hw ho
      (Or.inr ⟨ho, Or.inr (Or.inr (Or.inr ⟨hz, hi⟩))⟩))
  rw [writeback x]
  split
  · exact same.symm
  · rfl

/-- Whole-account frames retain the ledger fields, including receipt authentication and the queue. -/
theorem ins_liquidity_field_frame {s t : SvmState} {p r : Ptr}
    (poolSpan : SpanValid p InsPoolOff.size) (receiptSpan : SpanValid r InsRecOff.size)
    (poolFrame : AccMemUnchanged s t p InsPoolOff.size)
    (receiptFrame : AccMemUnchanged s t r InsRecOff.size) :
    t.readU64 (p + InsPoolOff.totalShares) = s.readU64 (p + InsPoolOff.totalShares) ∧
      t.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) ∧
      t.readU64 (r + InsRecOff.pendingWithdrawShares) = s.readU64 (r + InsRecOff.pendingWithdrawShares) ∧
      t.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey t (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      t.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by
  exact ⟨(poolFrame.readU64 poolSpan (by decide)).symm,
    (receiptFrame.readU64 receiptSpan (by decide)).symm,
    (receiptFrame.readU64 receiptSpan (by decide)).symm,
    (receiptFrame.readU32 receiptSpan (by decide)).symm,
    (receiptFrame.readPubkey receiptSpan (by decide)).symm,
    (poolFrame.readU64 poolSpan (by decide)).symm⟩

/-- Commit readback retains all five liquidity fields and the withdrawal delay after a framed suffix. -/
theorem ins_liquidity_commit_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas signers ix progId n} {pi ri : Fin n} {s t : SvmState}
    (poolRead : TxCommitFrame.SlotReadback b t pi) (receiptRead : TxCommitFrame.SlotReadback b t ri)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct pi).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct ri).data.size)
    (poolFrame : AccMemUnchanged s t (b.dataPtr pi.val) InsPoolOff.size)
    (receiptFrame : AccMemUnchanged s t (b.dataPtr ri.val) InsRecOff.size) :
    let post := commitTx c metas signers t
    insTotalShares post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.totalShares)).toNat ∧
      insSharesOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.shares)).toNat ∧
      insPendingOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.pendingWithdrawShares)).toNat ∧
      byteArrayReadU32 (post.acctOrEmpty (b.key ri)).data InsRecOff.magic.toNat =
        s.readU32 (b.dataPtr ri.val + InsRecOff.magic) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key ri)).data InsRecOff.pool.toNat =
        readPubkey s (b.dataPtr ri.val + InsRecOff.pool) ∧
      insDelayOf post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.withdrawDelaySlots)).toNat := by
  have mkSpan {i : Fin n} {sz : UInt64} (rd : TxCommitFrame.SlotReadback b t i)
      (fit : sz.toNat ≤ (b.acct i).data.size) : SpanValid (b.dataPtr i.val) sz :=
    ⟨rd.span_valid.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left fit _) rd.span_valid.2⟩
  obtain ⟨total, shares, pending, magic, binding, delay⟩ :=
    ins_liquidity_field_frame (mkSpan poolRead poolSize) (mkSpan receiptRead receiptSize)
      poolFrame receiptFrame
  have rd64 {i : Fin n} (rd : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU64 (b.dataPtr i.val + off) := by
    rw [rd.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit
      (by have := rd.span_valid.2
          omega), UInt64.ofNat_toNat]
  dsimp only
  refine ⟨congrArg UInt64.toNat ((rd64 poolRead _ (Nat.le_trans (by decide) poolSize)).trans total),
    congrArg UInt64.toNat ((rd64 receiptRead _ (Nat.le_trans (by decide) receiptSize)).trans shares),
    congrArg UInt64.toNat ((rd64 receiptRead _ (Nat.le_trans (by decide) receiptSize)).trans pending),
    ?_, ?_,
    congrArg UInt64.toNat ((rd64 poolRead _ (Nat.le_trans (by decide) poolSize)).trans delay)⟩
  · rw [receiptRead.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (by change 0 + 4 ≤ _
          have : 136 ≤ (b.acct ri).data.size := receiptSize
          omega)
      (by have := receiptRead.span_valid.2
          omega), UInt64.ofNat_toNat]
    exact magic
  · rw [receiptRead.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (by change 16 + 32 ≤ _
          have : 136 ≤ (b.acct ri).data.size := receiptSize
          omega)
      (by have := receiptRead.span_valid.2
          omega), UInt64.ofNat_toNat]
    exact binding

/-- A successful external CPI followed by commit retains the caller's written ledger fields. -/
theorem ins_liquidity_cpi_commit_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas signers ix progId n} {pi ri : Fin n} {s t : SvmState}
    {ip ap al seedPtr sl : UInt64} {call : CpiInvocation}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (decoded : call = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem call) (notSystem : ¬ isSystemProgInv s.mem call)
    (lamports : ∀ x, (inSpan (b.dataPtr pi.val) InsPoolOff.size x ∨
        inSpan (b.dataPtr ri.val) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → ¬ inSpan w.lamportsPtr 8 x)
    (others : ∀ x, (inSpan (b.dataPtr pi.val) InsPoolOff.size x ∨
        inSpan (b.dataPtr ri.val) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → memEq32 s.mem w.ownerPtr call.progKeyPtr = true →
      ¬ cpiAccountWritableByte s.mem call w x)
    (poolRead : TxCommitFrame.SlotReadback b t pi) (receiptRead : TxCommitFrame.SlotReadback b t ri)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct pi).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct ri).data.size) :
    let post := commitTx c metas signers t
    insTotalShares post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.totalShares)).toNat ∧
      insSharesOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.shares)).toNat ∧
      insPendingOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.pendingWithdrawShares)).toNat ∧
      byteArrayReadU32 (post.acctOrEmpty (b.key ri)).data InsRecOff.magic.toNat =
        s.readU32 (b.dataPtr ri.val + InsRecOff.magic) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key ri)).data InsRecOff.pool.toNat =
        readPubkey s (b.dataPtr ri.val + InsRecOff.pool) ∧
      insDelayOf post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.withdrawDelaySlots)).toNat := by
  have poolFrame : AccMemUnchanged s t (b.dataPtr pi.val) InsPoolOff.size :=
    strict_external_cpi_span env decoded run notToken notSystem (fun x hx => lamports x (Or.inl hx))
      (fun x hx => others x (Or.inl hx))
  have receiptFrame : AccMemUnchanged s t (b.dataPtr ri.val) InsRecOff.size :=
    strict_external_cpi_span env decoded run notToken notSystem (fun x hx => lamports x (Or.inr hx))
      (fun x hx => others x (Or.inr hx))
  exact ins_liquidity_commit_readback poolRead receiptRead poolSize receiptSize poolFrame receiptFrame

/-- Deposit readback at the Core syscall boundary, with a transaction frame for clean accounts.
Callback separation and the whole-transaction write footprint remain explicit obligations. -/
theorem ins_deposit_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 10} {initial s t : SvmState}
    {ip ap al seedPtr sl : UInt64} {call : CpiInvocation} {W : Ptr → Prop}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (decoded : call = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem call) (notSystem : ¬ isSystemProgInv s.mem call)
    (lamports : ∀ x, (inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → ¬ inSpan w.lamportsPtr 8 x)
    (others : ∀ x, (inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → memEq32 s.mem w.ownerPtr call.progKeyPtr = true →
      ¬ cpiAccountWritableByte s.mem call w x)
    (poolRead : TxCommitFrame.SlotReadback b t 0) (receiptRead : TxCommitFrame.SlotReadback b t 1)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial t W)
    (avoid : AgaveAuto.SlotsAvoid c metas signers
      (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 3 ∨ k = b.key 4 ∨ k = b.key 5 ∨ k = b.key 7) W) :
    let post := commitTx c metas signers t
    insTotalShares post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat ∧
      insSharesOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat ∧
      insPendingOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
      byteArrayReadU32 (post.acctOrEmpty (b.key 1)).data InsRecOff.magic.toNat =
        s.readU32 (b.dataPtr 1 + InsRecOff.magic) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key 1)).data InsRecOff.pool.toNat =
        readPubkey s (b.dataPtr 1 + InsRecOff.pool) ∧
      insDelayOf post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat ∧
      AgaveAuto.AccountFrame c post
        (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 3 ∨ k = b.key 4 ∨ k = b.key 5 ∨ k = b.key 7) := by
  have readback := ins_liquidity_cpi_commit_readback (b := b) (pi := 0) (ri := 1)
    env decoded run notToken notSystem
    lamports others poolRead receiptRead poolSize receiptSize
  exact ⟨readback.1, readback.2.1, readback.2.2.1, readback.2.2.2.1, readback.2.2.2.2.1,
    readback.2.2.2.2.2, AgaveAuto.accountFrame_of_avoid b.hB pre frame avoid⟩

/-- Core liquidity opcodes cannot execute as SPL instructions against the admitted market account. -/
theorem ins_liquidity_spl_rejects {mem : UInt64 → UInt8} {call : CpiInvocation}
    {dex market owner : CpiAccountInfo} {rest : List CpiAccountInfo}
    (token : isSplTokenV1Inv mem call) (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨
      mem call.dataPtr = 24 ∨ mem call.dataPtr = 25)
    (infos : call.infos = dex :: market :: owner :: rest)
    (marketSize : MktOff.size ≤ market.dataLen) :
    defaultCpiHandler mem call = (1, mem) := by
  obtain ⟨w0, w1, w2, w3⟩ := token
  have notMint : (market.dataLen == 82) = false := beq_false_of_ne fun eq =>
    (by decide : ¬ MktOff.size ≤ (82 : UInt64)) (eq ▸ marketSize)
  rcases opcode with opcode | opcode | opcode | opcode
  all_goals simp [defaultCpiHandler, w0, w1, w2, w3, length, opcode, infos, notMint,
    CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]

/-- A nine-byte Core liquidity call cannot be interpreted as System transfer, allocate, or assign. -/
theorem ins_liquidity_system_rejects {mem : UInt64 → UInt8} {call : CpiInvocation}
    (system : isSystemProgInv mem call) (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨
      mem call.dataPtr = 24 ∨ mem call.dataPtr = 25) :
    defaultCpiHandler mem call = (1, mem) := by
  have byte0 : (memReadU32 mem call.dataPtr).toUInt8 = mem call.dataPtr := by
    unfold memReadU32
    exact u32_byte0 _ _ _ _
  have notByte (v : UInt32) (hv : v.toUInt8 ≠ 8 ∧ v.toUInt8 ≠ 9 ∧ v.toUInt8 ≠ 24 ∧ v.toUInt8 ≠ 25) :
      (memReadU32 mem call.dataPtr == v) = false := beq_false_of_ne fun eq => by
    have small := (congrArg UInt32.toUInt8 eq).symm.trans byte0
    rcases opcode with op | op | op | op
    all_goals rw [op] at small
    · exact hv.1 small
    · exact hv.2.1 small
    · exact hv.2.2.1 small
    · exact hv.2.2.2 small
  change ((memReadU64 mem call.progKeyPtr ||| memReadU64 mem (call.progKeyPtr + 8) |||
    memReadU64 mem (call.progKeyPtr + 16) ||| memReadU64 mem (call.progKeyPtr + 24)) == 0) = true at system
  simp [defaultCpiHandler, system, length, notByte 1 (by decide), notByte 2 (by decide)]

/-- Successful Core liquidity callbacks target neither canonical System nor SPL Token v1. -/
theorem ins_liquidity_cpi_external {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation}
    {dex market owner : CpiAccountInfo} {rest : List CpiAccountInfo}
    (env : CpiAgaveStrict progId h) (run : h mem call = (0, proposed))
    (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨
      mem call.dataPtr = 24 ∨ mem call.dataPtr = 25)
    (infos : call.infos = dex :: market :: owner :: rest)
    (marketSize : MktOff.size ≤ market.dataLen) :
    ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call := by
  constructor
  · intro token
    rw [env.policy.1 mem call (Or.inl token),
      ins_liquidity_spl_rejects token length opcode infos marketSize] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  · intro system
    rw [env.policy.1 mem call (Or.inr system), ins_liquidity_system_rejects system length opcode] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1

/-- Decoded Core liquidity calls discharge the canonical exclusions before the external commit readback. -/
theorem ins_liquidity_external_cpi_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas signers ix progId n} {pi ri : Fin n} {s t : SvmState}
    {ip ap al seedPtr sl : UInt64} {call : CpiInvocation}
    {dex market owner : CpiAccountInfo} {rest : List CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (decoded : call = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (length : call.dataLen = 9)
    (opcode : s.mem call.dataPtr = 8 ∨ s.mem call.dataPtr = 9 ∨
      s.mem call.dataPtr = 24 ∨ s.mem call.dataPtr = 25)
    (infos : call.infos = dex :: market :: owner :: rest)
    (marketSize : MktOff.size ≤ market.dataLen)
    (lamports : ∀ x, (inSpan (b.dataPtr pi.val) InsPoolOff.size x ∨
        inSpan (b.dataPtr ri.val) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → ¬ inSpan w.lamportsPtr 8 x)
    (others : ∀ x, (inSpan (b.dataPtr pi.val) InsPoolOff.size x ∨
        inSpan (b.dataPtr ri.val) InsRecOff.size x) → ∀ w ∈ call.infos,
      cpiMetaAllowsWrite s.mem call w = true → memEq32 s.mem w.ownerPtr call.progKeyPtr = true →
      ¬ cpiAccountWritableByte s.mem call w x)
    (poolRead : TxCommitFrame.SlotReadback b t pi) (receiptRead : TxCommitFrame.SlotReadback b t ri)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct pi).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct ri).data.size) :
    let post := commitTx c metas signers t
    insTotalShares post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.totalShares)).toNat ∧
      insSharesOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.shares)).toNat ∧
      insPendingOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.pendingWithdrawShares)).toNat ∧
      byteArrayReadU32 (post.acctOrEmpty (b.key ri)).data InsRecOff.magic.toNat =
        s.readU32 (b.dataPtr ri.val + InsRecOff.magic) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key ri)).data InsRecOff.pool.toNat =
        readPubkey s (b.dataPtr ri.val + InsRecOff.pool) ∧
      insDelayOf post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.withdrawDelaySlots)).toNat := by
  obtain ⟨_, _, _, proposed, callback, _⟩ := sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  rw [← decoded] at callback
  obtain ⟨notToken, notSystem⟩ := ins_liquidity_cpi_external env callback length opcode infos marketSize
  exact ins_liquidity_cpi_commit_readback env decoded run notToken notSystem lamports others
    poolRead receiptRead poolSize receiptSize

/-- Every opcode except deposit and withdrawal already preserves a complete ledger. -/
theorem ins_compiled_nonliquidity_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (opcode : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨keys, inv⟩
  have nonempty : 0 < ix.size := by omega
  have excluded := opcode.resolve_left short
  by_cases init : byteArrayRead ix 0 = 0
  · exact ⟨keys, ins_compiled_init_preserves bounds env.policy nonempty init inv⟩
  by_cases close : byteArrayRead ix 0 = 3
  · obtain ⟨keys', _, ledger⟩ := ins_compiled_close_preserves bounds nonempty close inv
    exact ⟨keys', ledger⟩
  by_cases request : byteArrayRead ix 0 = 4
  · exact ⟨keys, ins_compiled_request_preserves bounds nonempty request inv⟩
  by_cases cancel : byteArrayRead ix 0 = 5
  · exact ⟨keys, ins_compiled_cancel_preserves bounds nonempty cancel inv⟩
  have neNat {a : UInt8} {k : Nat} (hk : k < 256) (h : a ≠ UInt8.ofNat k) : a.toNat ≠ k :=
    fun eq => h (UInt8.toNat_inj.mp (eq.trans (UInt8.toNat_ofNat_of_lt hk).symm))
  have unsupported : 6 ≤ (byteArrayRead ix 0).toNat := by
    have n0 := neNat (k := 0) (by omega) init
    have n1 := neNat (k := 1) (by omega) excluded.1
    have n2 := neNat (k := 2) (by omega) excluded.2
    have n3 := neNat (k := 3) (by omega) close
    have n4 := neNat (k := 4) (by omega) request
    have n5 := neNat (k := 5) (by omega) cancel
    omega
  rw [ins_compiled_invalid_eq bounds (Or.inr unsupported)]
  exact ⟨keys, inv⟩

/-- Step assembly isolates precisely the two outstanding compiled liquidity refinements. -/
theorem ins_compiled_step_preserves_of_liquidity {progId pool : Pubkey}
    (liquidity : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {keys : List Pubkey} {dead : Nat},
      AgaveTxBounds c metas signers ix → CpiAgaveStrict progId hCpi → progId ≠ splTokenProgId →
      0 < ix.size → (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2) →
      InsShareLedgerInv progId pool keys dead c →
      ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
        (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (step : InsCompiledStepNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  cases step with
  | execute metas signers ix hCpi bounds env tokenDistinct =>
    by_cases short : ix.size = 0
    · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
      exact ⟨keys, dead, inv, Or.inr rfl⟩
    by_cases deposit : byteArrayRead ix 0 = 1
    · exact liquidity bounds env tokenDistinct (by omega) (Or.inl deposit) inv
    by_cases withdraw : byteArrayRead ix 0 = 2
    · exact liquidity bounds env tokenDistinct (by omega) (Or.inr withdraw) inv
    obtain ⟨keys', ledger⟩ :=
      ins_compiled_nonliquidity_preserves bounds env (Or.inr ⟨deposit, withdraw⟩) inv
    exact ⟨keys', dead, ledger, Or.inr rfl⟩
  | external ext different isOffCurve isProgPda allowedSigners run =>
    exact ⟨keys, dead, ins_external_preserves different run inv, Or.inr rfl⟩
  | frame accounts =>
    exact ⟨keys, dead, ins_frame_preserves accounts inv, Or.inr rfl⟩

/-- Trace induction propagates the exact dead-share amount after the virgin phase. -/
theorem ins_compiled_trace_preserves_of_step {progId pool : Pubkey}
    (preserves : ∀ {c c' : Chain} {keys : List Pubkey} {dead : Nat},
      InsCompiledStepNoSelf progId c c' → InsShareLedgerInv progId pool keys dead c →
      ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | snoc _ step ih =>
    obtain ⟨middleKeys, middleDead, middle, fixed⟩ := ih
    obtain ⟨finalKeys, finalDead, final, nextFixed⟩ := preserves step middle
    exact ⟨finalKeys, finalDead, final, fixed.elim Or.inl (fun eq => eq ▸ nextFixed)⟩

/-- Before the Core call, only the deposit pool and receipt can have changed account data. -/
theorem ins_deposit_pre_slots_avoid {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) :=
  deposit_slots_avoid_of b poolCanonical receiptCanonical poolSize receiptSize _
    (Or.inl rfl) (Or.inr rfl)

/-- Committing the pre-CPI writes frames every other account, including unparsed suffix accounts. -/
theorem ins_deposit_pre_commit_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 10} {initial written : SvmState}
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x)) :
    AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun k => k = b.key 0 ∨ k = b.key 1) := by
  exact AgaveAuto.accountFrame_of_avoid b.hB pre frame
    (ins_deposit_pre_slots_avoid b poolCanonical receiptCanonical poolSize receiptSize)


/-- Fresh creation adds zero pending shares, and top-ups preserve the queue exactly. -/
theorem ins_deposit_pendingSum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey}
    (nodup : keys.Nodup)
    (pending : insPendingOf c' rec = if rec ∈ keys then insPendingOf c rec else 0)
    (frame : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k) :
    insPendingSum c' (depositKeys rec keys) = insPendingSum c keys := by
  have delta := insPendingSum_delta nodup frame
  unfold depositKeys
  split
  · rename_i member
    simp only [ite_eq_left member] at pending delta
    omega
  · rename_i absent
    simp only [ite_eq_right absent] at pending delta
    simp only [insPendingSum, List.map_cons, List.sum_cons]
    change insPendingOf c' rec + insPendingSum c' keys = insPendingSum c keys
    omega

/-- Chain-level deposit assembly covers both the tracked pool and deposits into another pool. -/
theorem ins_deposit_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead minted nav amount : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (oldPoolSize : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : InsPoolOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveInsPool progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = InsRecOff.size.toNat)
    (oldReceipt : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ∨ InsRecBound progId target c rec)
    (created : InsRecBound progId target c' rec)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (changed : insSharesOf c' rec =
      (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else insSharesOf c rec) + minted)
    (pending : insPendingOf c' rec =
      if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else insPendingOf c rec)
    (delay : insDelayOf c' target = insDelayOf c target)
    (pricing : (insTotalShares c target = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧
        minted = amount - DEAD_INS_SHARES.toNat ∧ insTotalShares c' target = nav + amount) ∨
      (0 < insTotalShares c target ∧
        insTotalShares c' target = insTotalShares c target + minted)) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      insPendingSum c' keys' = insPendingSum c keys ∧
      dead' = if target = pool then
        deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead else dead := by
  have notRecOf {ch : Chain} (sz : InsPoolOff.size.toNat ≤ (ch.acctOrEmpty target).data.size)
      {bound : Pubkey} : ¬ InsRecBound progId bound ch target := by
    rintro ⟨a, h, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup h, size] at sz
    exact (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size) sz
  have bindingOf {ch : Chain} {bound : Pubkey} (r1 : InsRecBound progId bound ch rec)
      (r2 : InsRecBound progId target ch rec) : bound = target := by
    obtain ⟨a, h1, _, _, _, b1⟩ := r1
    obtain ⟨b, h2, _, _, _, b2⟩ := r2
    cases Option.some.inj (h1.symm.trans h2)
    exact b1.symm.trans b2
  have oldBinding {bound : Pubkey} (receipt : InsRecBound progId bound c rec) : bound = target := by
    rcases oldReceipt with zero | valid
    · obtain ⟨a, old, _, _, magic, _⟩ := receipt
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
      exact False.elim ((by decide : MAGIC_INS_RECPT ≠ 0) zero)
    · exact bindingOf receipt valid
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner⟩ := account
    obtain ⟨a', post, _, data⟩ := owned k a notTarget notRec old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have receipt := inv.receipts.sound k member
    have ⟨a, old, owner, _⟩ := receipt
    exact dataSame (fun eq => notRecOf oldPoolSize (eq ▸ receipt)) notRec ⟨a, old, owner⟩
  have receiptField (off : Nat) {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (byteArrayReadU64 (c'.acctOrEmpty k).data off).toNat =
        (byteArrayReadU64 (c.acctOrEmpty k).data off).toNat :=
    congrArg (fun data => (byteArrayReadU64 data off).toNat) (receiptData member notRec)
  have shares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      insSharesOf c' k = insSharesOf c k := receiptField InsRecOff.shares.toNat member notRec
  have queues (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      insPendingOf c' k = insPendingOf c k :=
    receiptField InsRecOff.pendingWithdrawShares.toNat member notRec
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = target
    · subst k
      exact iff_of_false (notRecOf poolSize) (notRecOf oldPoolSize)
    · exact identity k eq notRec
  by_cases tracked : target = pool
  · subst target
    have fresh : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ↔ rec ∉ keys := by
      constructor
      · intro zero member
        obtain ⟨a, old, _, _, magic, _⟩ := inv.receipts.sound rec member
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
        exact (by decide : MAGIC_INS_RECPT ≠ 0) zero
      · exact fun absent => oldReceipt.resolve_right fun receipt =>
          absent (inv.receipts.complete rec receipt)
    have iteSwap (f : Chain → Nat) :
        (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else f c) =
          if rec ∈ keys then f c else 0 := by
      by_cases member : rec ∈ keys
      · rw [ite_eq_right (fun zero => (fresh.mp zero) member), ite_eq_left member]
      · rw [ite_eq_left (fresh.mpr member), ite_eq_right member]
    have queue := pending.trans (iteSwap (insPendingOf · rec))
    obtain ⟨dead', ledger, fixed, exactDead⟩ := ins_deposit_ledger inv (live rfl) created receipts
      (changed.trans (congrArg (· + minted) (iteSwap (insSharesOf · rec)))) shares queue queues
      delay pricing
    exact ⟨depositKeys rec keys, dead', ledger, fixed,
      ins_deposit_pendingSum inv.receipts.nodup queue queues, by simpa only [ite_true] using exactDead⟩
  · have notRec : pool ≠ rec := fun eq => by
      obtain ⟨a, old, _, size, _⟩ := inv.poolLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      exact (by decide : InsRecOff.size.toNat ≠ InsPoolOff.size.toNat) (receiptSize.symm.trans size)
    obtain ⟨a, old, owner, size, magic⟩ := inv.poolLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have poolLive : isLiveInsPool progId c' pool :=
      ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have poolData := dataSame (Ne.symm tracked) notRec ⟨a, old, owner⟩
    have allReceipts (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k :=
      if eq : k = rec then eq ▸ iff_of_false (fun r => tracked (bindingOf r created).symm)
        (fun r => tracked (oldBinding r).symm)
      else receipts k eq
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := fun eq =>
      tracked (oldBinding (eq ▸ inv.receipts.sound rec (eq ▸ member))).symm
    refine ⟨keys, dead, ins_other_pool_ledger inv poolLive allReceipts
      (congrArg (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) poolData)
      (fun k member => shares k member (listedNotRec k member))
      (fun k member => queues k member (listedNotRec k member))
      (congrArg (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData),
      Or.inr rfl, sumMap_congr (fun k member => queues k member (listedNotRec k member)),
      by simp only [tracked, ite_false]⟩

/-- Owned writable CPI fields read back the callback proposal, including reassigned owner bytes. -/
theorem ins_cpi_owned_header {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) =
        memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) :=
  cpi_owned_header_shared ok member writable owned ownerFit lengthFit

/-- External assignment remains zero after syscall writeback, including growth and short data. -/
theorem ins_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 :=
  external_cpi_assigned_zero_shared env ok notToken notSystem member writable owned
    ownerFit lengthFit dataFit before after

/-- A newly assigned committed CPI slot has zero magic, even if the callee grows its data. -/
theorem ins_external_cpi_commit_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) : byteArrayReadU32 a.data 0 = 0 :=
  external_cpi_commit_zero_shared b j env (CpiInvokeAuto.signedCall_of_run run) notToken notSystem
    nd member writable owned ownerPtr lamportsPtr dataPtr dataLen header foreign lookup owner


/-- Zero magic excludes a newly assigned committed slot from every insurance receipt enumeration. -/
theorem ins_external_cpi_commit_not_receipt {progId pool : Pubkey} {post : Chain} {k : Pubkey}
    (zero : ∀ a, post.accts k = some a → a.owner = progId → byteArrayReadU32 a.data 0 = 0) :
    ¬ InsRecBound progId pool post k := by
  rintro ⟨a, lookup, owner, _, magic, _⟩
  have eq := zero a lookup owner
  change byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT at magic
  rw [eq] at magic
  exact (by decide : (0 : UInt32) ≠ MAGIC_INS_RECPT) magic

/-- The seven-info deposit wire excludes canonical callbacks before checking new receipt magic. -/
theorem ins_deposit_cpi_commit_assigned_not_receipt {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler) (run : CpiStep call 0 s t)
    (length : (call.inv s).dataLen = 9)
    (opcode : s.mem (call.inv s).dataPtr = 8 ∨ s.mem (call.inv s).dataPtr = 24)
    (infos : (call.inv s).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    (marketSize : MktOff.size ≤ market.dataLen)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId) :
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j) := by
  have ok := CpiInvokeAuto.signedCall_of_run run
  have external := ins_liquidity_cpi_external env ok.success length
    (opcode.imp id (fun h => Or.inr (Or.inl h))) infos marketSize
  apply ins_external_cpi_commit_not_receipt
  intro a lookup assigned
  exact ins_external_cpi_commit_zero b j nd header env run external.1 external.2
    member writable owned ownerPtr lamportsPtr dataPtr dataLen foreign lookup assigned

/-- An external owner/data frame with zero magic on assignments preserves receipt identities. -/
theorem ins_receipts_of_external_frame {progId pool : Pubkey} {c post : Chain}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId → 0 < a.data.size →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ 0 < a.data.size) ∨
        byteArrayReadU32 b.data 0 = 0) :
    ∀ k, InsRecBound progId pool post k ↔ InsRecBound progId pool c k := by
  intro k
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    rcases assigned k b hb bo with ⟨a, ha, ao, az⟩ | zero
    · obtain ⟨d, hd, _, data⟩ := owned k a ha ao az
      have same := Option.some.inj (hb.symm.trans hd)
      subst d
      exact ⟨a, ha, ao, data ▸ bs, data ▸ bm, data ▸ bv⟩
    · change byteArrayReadU32 b.data 0 = MAGIC_INS_RECPT at bm
      rw [zero] at bm
      exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_INS_RECPT) bm)
  · rintro ⟨a, ha, ao, size, magic, binding⟩
    have positive : 0 < a.data.size := by
      change a.data.size = InsRecOff.size.toNat at size
      rw [size]
      decide
    obtain ⟨b, hb, bo, data⟩ := owned k a ha ao positive
    exact ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic, data ▸ binding⟩

/-- A direct external CPI preserves owner, size and data bytes of every caller-owned slot.
The slot can itself occur among the writable CPI views. -/
theorem ins_cpi_caller_owned_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (foreign : accKey s program ≠ progId)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (owner : (b.acct j).owner = progId)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len :=
  cpi_noncallee_span b j wire frame hi nd headers mapped programWindow
    (by
      rw [(b.slot_hdr_info_of_unchanged nd (headers j nd)).2.1, owner]
      exact Ne.symm foreign)
    direct valid inside

/-- Commit reads back the original owner and size for any caller-owned writable CPI slot. -/
theorem ins_cpi_caller_owned_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (foreign : accKey s program ≠ progId)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (owner : (b.acct j).owner = progId) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) :=
  cpi_noncallee_readback b j wire frame hi writable headers mapped programWindow
    (by
      rw [(b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.1, owner]
      exact Ne.symm foreign)
    direct

/-- Shared CPI frame for caller-owned slots and external-assignment receipt exclusion. -/
theorem ins_cpi_commit_frame_shared {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (notRec : ∀ j (info : CpiAccountInfo), b.nonDup j = true →
      AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 →
      info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
      (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) :
    (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
      TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
    (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
      (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  have foreign : accKey s program ≠ progId := by
    have noSelf := env.noSelf u.mem (call.inv u) (CpiInvokeAuto.proposal call u) ok.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey s program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ progId at noSelf
    rwa [key] at noSelf
  refine ⟨fun j writable owned => ins_cpi_caller_owned_readback b j wire frame hi writable
      headers mapped programWindow foreign direct owned,
    fun j info nd member writable owned ownerPtr lamportsPtr dataPtr dataLen before =>
      notRec j info nd (fun x hx => (headers j nd x hx).trans (wire.above x (Nat.le_trans hi
        (Nat.le_trans (by decide) (Nat.le_trans (b.slot_info nd).1 hx.1)))).symm)
        member writable owned ownerPtr lamportsPtr dataPtr dataLen before⟩

/-- The deposit CPI frames caller-owned slots and excludes receipts on external assignments. -/
theorem ins_deposit_cpi_commit_frame {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 24)
    (infos : (call.inv u).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    (marketSize : MktOff.size ≤ market.dataLen) :
    (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
      TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
    (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
      (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) :=
  ins_cpi_commit_frame_shared b wire frame hi headers mapped programWindow direct env ok
    (fun j _ nd header member writable owned ownerPtr lamportsPtr dataPtr dataLen before =>
      ins_deposit_cpi_commit_assigned_not_receipt b j nd header env ok.run length opcode infos
        marketSize member writable owned ownerPtr lamportsPtr dataPtr dataLen before)

end Percolator.Verify.TypedShareLedgerIns

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerIns."
