import Percolator.Verify.AbstractShareLedgerInsA
namespace Percolator.Verify.AbstractShareLedgerIns
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.TypedModuleMathAndIns in
/-- Deposit exposes parsing, pricing, optional zero-magic initialization, writes, and the Core CPI.
The handler uses cursor parsing and an already allocated receipt, with no System creation calls. -/
theorem ins_deposit_split {input : Ptr} {s t : SvmState} (run : InsuranceModule.handleDeposit input s = .ok () t) :
    ∃ a : InsLiquidityAccounts, InsLiquidityAdmission a input s ∧
      ∃ (kind : UInt8) (minShares nav : UInt64) (navState : SvmState)
        (minted newTotal : UInt64) (priced initialized : SvmState) (accs : Ptr) (cpiStart cpiEnd : SvmState),
        peekPoolKind input s = .ok kind s ∧
        minShares = (if a.ix.len ≥ 17 then s.readU64 (a.ix.ptr + 9) else 0) ∧
        s.readU64 (a.ix.ptr + 1) > 0 ∧ depositNav kind a.market.dataPtr s = .ok nav navState ∧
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
          pure (minted, total)) navState = .ok (minted, newTotal) priced ∧ minted ≥ minShares ∧
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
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
        cpiDepositInsurance a.core accs (s.readU64 (a.ix.ptr + 1)) (poolDepositOp kind) cpiStart = .ok () cpiEnd ∧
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
  have length : 9 ≤ ix.len.toNat := hreq.2.elim (fun eq => eq ▸ by decide) fun large =>
    Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp large)
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, length, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      mk_canonical10 hrequireNonDup hrequireNonDup_1 hrequireNonDup_2 hrequireNonDup_3
        hrequireNonDup_4 hrequireNonDup_5 hrequireNonDup_6 hrequireNonDup_7 hrequireNonDup_8 hrequireNonDup_9,
      hreq_1, hreq_2, hreq_3, hreq_8, hreq_9, hreq_10⟩, kind, minShares, nav, navState, minted, newTotal, priced, ?_⟩
  refine mk_split4 peek minEq hreq_11 navRun hreq_21 hreq_22 (by simpa only [bind_assoc] using priceRun) hreq_23 ?_
  cases hc : priced.readU32 ((AccountView.dataPtr receipt) + InsRecOff.magic) == 0
  · simp only [hc, Bool.false_eq_true, ite_false] at run ⊢
    simpa only [bind_assoc, pure_bind] using run
  · simp only [hc, ite_true] at run ⊢
    simpa only [bind_assoc, pure_bind] using run
open Percolator.Verify.TypedModuleMathAndIns in
/-- Optional receipt initialization retains the pool and initializes the receipt ledger fields. -/
theorem ins_deposit_initialize_frame {a : InsLiquidityAccounts} {priced initialized : SvmState}
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size) (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (poolKey : SpanValid a.pool.keyPtr 32) (_ownerKey : SpanValid a.owner.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (run : (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized) : MemStackOr priced initialized (inSpan a.receipt.dataPtr InsRecOff.size) ∧
      initialized.stackSp = priced.stackSp ∧ initialized.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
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
    have zeroHandler := zeroWords_cpiPres a.receipt.dataPtr 0 (InsRecOff.size >>> 3) priced () _ (by assumption)
    have sharesZero := readU64_zero_of_span receiptSpan (off := InsRecOff.shares) (by decide) zero.1
    have pendingZero := readU64_zero_of_span receiptSpan (off := InsRecOff.pendingWithdrawShares) (by decide) zero.1
    exact ⟨by svm_pres_close, by svm_pres_close,
      by simp only [fresh, ite_true]
         rw [← sharesZero]
         svm_pres_close,
      by simp only [fresh, ite_true]
         rw [← pendingZero]
         svm_pres_close,
      by svm_pres_close, by svm_pres_close, Eq.trans (by svm_pres_close) zeroHandler⟩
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
    {minted newTotal : UInt64} {accs : Ptr} (room : 97 ≤ initialized.stackSp.toNat)
    (stackHi : initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat) (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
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
      inSpan a.receipt.dataPtr InsRecOff.size x) ∧ MathSpecs.StackStep initialized written 96 ∧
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
    {priced initialized written : SvmState} {minted newTotal : UInt64} {accs : Ptr} (room : 97 ≤ priced.stackSp.toNat)
    (stackHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat) (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (poolKey : SpanValid a.pool.keyPtr 32) (ownerKey : SpanValid a.owner.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (init : (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
          pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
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
      (∀ base size, SpanValid base size → spansDisjoint a.pool.dataPtr InsPoolOff.size base size →
        spansDisjoint a.receipt.dataPtr InsRecOff.size base size → AccMemUnchanged priced written base size) ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + InsRecOff.shares)) + minted ∧
      written.cpiHandler = priced.cpiHandler := by
  obtain ⟨initFrame, stackEq, shares, pending, magic, binding, initHandler⟩ :=
    ins_deposit_initialize_frame poolSpan receiptSpan separate poolKey ownerKey poolKeySeparate ownerKeySeparate init
  obtain ⟨writeFrame, step, total, changed, queue, stamp, bound, delay, writeHandler⟩ :=
    ins_deposit_writes_frame (stackEq ▸ room) (stackEq ▸ stackHi) poolSpan receiptSpan separate writes
  have frame : MemStackOr priced written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (initFrame.weaken fun _ => Or.inr).trans_same writeFrame
  have poolFrame : AccMemUnchanged priced initialized a.pool.dataPtr InsPoolOff.size :=
    initFrame.accMemUnchanged poolSpan fun _ => not_inSpan_of_spansDisjoint (spansDisjoint_symm separate)
  have raw := congrArg UInt64.ofNat changed
  simp only [UInt64.ofNat_toNat, UInt64.ofNat_add] at raw
  exact ⟨frame, (MathSpecs.StackStep.of_sp_eq 0 stackEq).trans step, total,
    by rw [changed, shares]
       split
       all_goals rfl,
    queue.trans pending, stamp.trans magic, bound.trans binding,
    delay.trans (poolFrame.readU64 poolSpan (by decide)).symm,
    fun base size valid pd rd => frame.accMemUnchanged valid fun _ h d =>
      d.elim (not_inSpan_of_spansDisjoint pd h) (not_inSpan_of_spansDisjoint rd h),
    raw.trans (shares ▸ rfl), writeHandler.trans initHandler⟩
end Percolator.Verify.AbstractShareLedgerIns
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerIns."
