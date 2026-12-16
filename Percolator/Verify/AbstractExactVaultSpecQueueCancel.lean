import Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
import Percolator.Verify.AbstractExactVaultSpecFrame

/-! # Exact Vault Spec Keystone: Op 6 `CancelWithdrawVault` (Issue #171)

`handleCancelWithdrawVault_exact` is the record-level exact spec of the compiled handler: the post vault
record is `cancelVault` and the post receipt record is `cancelReceipt` of the entry records, every field
determined. `handleCancelWithdrawVault_ledger` re-derives the queue ledger identity from it. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecQueueCancel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
open Percolator.Verify.AbstractExactVaultSpecFrame Percolator.Verify.AbstractVaultAmmRewards

/-- Op 6 after the clock read: queue decrement, accrual and the five receipt stores. -/
def cancelTail (vault receipt : AccountView) (curSlot : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let vData := AccountView.dataPtr vault
  let oldPend ← loadU64 (AccountView.dataPtr receipt) PvRecOff.pendingWithdrawShares
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend oldPend
  storeU64 vData PvOff.totalPendingShares newPend
  accruePvReceipt (AccountView.dataPtr receipt) curSlot
  storeU64 (AccountView.dataPtr receipt) PvRecOff.pendingWithdrawShares 0
  storeU64 (AccountView.dataPtr receipt) PvRecOff.withdrawRequestSlot 0
  storeU64 (AccountView.dataPtr receipt) PvRecOff.withdrawUnlockSlot 0
  storeU64 (AccountView.dataPtr receipt) PvRecOff.exitCapPayout 0
  storeU64 (AccountView.dataPtr receipt) PvRecOff.startSlot curSlot

/-- Guards and exact post records of a successful Op 6 run, entry records `v`, `r` to post `v'`, `r'`. -/
structure CancelExact (v v' : VaultRec) (r r' : ReceiptRec) (slot : UInt64) : Prop where
  vault : v' = cancelVault v r.pendingWithdrawShares
  receipt : r' = cancelReceipt r slot
  covered : r.pendingWithdrawShares.toNat ≤ v.totalPendingShares.toNat

/-- Write footprint and written words of `cancelTail` from `s` to `t`, at data pointers `v` and `r`. -/
structure CancelWrites (v r : Ptr) (slot : UInt64) (s t : SvmState) : Prop where
  vault : Kept s t v PvOff.size [(296, 8)]
  receipt : Kept s t r PvRecOff.size [(88, 8), (96, 8), (104, 8), (112, 8), (120, 8), (136, 8), (144, 8)]
  total : t.readU64 (v + PvOff.totalPendingShares) =
    s.readU64 (v + PvOff.totalPendingShares) - s.readU64 (r + PvRecOff.pendingWithdrawShares)
  cum : (ReceiptRec.read t r).cumShareSlots = (accrue (ReceiptRec.read s r) slot).cumShareSlots
  last : t.readU64 (r + PvRecOff.lastAccrualSlot) = slot
  pending : t.readU64 (r + PvRecOff.pendingWithdrawShares) = 0
  request : t.readU64 (r + PvRecOff.withdrawRequestSlot) = 0
  unlock : t.readU64 (r + PvRecOff.withdrawUnlockSlot) = 0
  cap : t.readU64 (r + PvRecOff.exitCapPayout) = 0
  start : t.readU64 (r + PvRecOff.startSlot) = slot
  covered : (s.readU64 (r + PvRecOff.pendingWithdrawShares)).toNat ≤
    (s.readU64 (v + PvOff.totalPendingShares)).toNat

/-- The footprint and written words determine both post records. -/
theorem CancelWrites.exact {v r : Ptr} {slot : UInt64} {s t : SvmState} (W : CancelWrites v r slot s t) :
    CancelExact (VaultRec.read s v) (VaultRec.read t v) (ReceiptRec.read s r) (ReceiptRec.read t r) slot := by
  obtain ⟨KV, KR, wT, wC, wL, wP, wR, wU, wE, wS, covered⟩ := W
  refine ⟨?_, ?_, covered⟩
  · rw [VaultRec.read_ledger (KV.mono (dirty' := vaultLedger) (by decide)), wT,
      KV.readU64 (off := PvOff.totalShares) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalDeposited) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalTakeoverFees) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalTakeoverCount) (by decide) (by decide)]
    rfl
  · simp only [ReceiptRec.read, accrue] at wC
    simp only [ReceiptRec.read, cancelReceipt, accrue, wC, wL, wP, wR, wU, wE, wS,
      KR.readU32 (off := PvRecOff.magic) (by decide) (by decide),
      KR.readKey (off := PvRecOff.vault) (by decide) (by decide),
      KR.readKey (off := PvRecOff.owner) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.shares) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.lastDepositSlot) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.minShares) (by decide) (by decide)]

/-- Write footprint of `cancelTail`: one vault word and seven receipt words. -/
theorem cancel_kept {vault receipt : AccountView} {slot : UInt64} {s t : SvmState}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hv : SpanValid (dataPtr vault) PvOff.size)
    (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hd : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (run : cancelTail vault receipt slot s = .ok () t) :
    Kept s t (dataPtr vault) PvOff.size [(296, 8)] ∧ Kept s t (dataPtr receipt) PvRecOff.size
      [(88, 8), (96, 8), (104, 8), (112, 8), (120, 8), (136, 8), (144, 8)] := by
  unfold cancelTail at run
  svm_symexec run using [accruePvReceipt]
  have F : SymFrame (fun x => inSpan (dataPtr vault + PvOff.totalPendingShares) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.cumShareSlots) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.lastAccrualSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.pendingWithdrawShares) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.withdrawRequestSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.withdrawUnlockSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.exitCapPayout) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.startSlot) 8 x) s t := by svm_frame_close
  have KV : Kept s t (dataPtr vault) PvOff.size [(296, 8)] :=
    Kept.of_frame F hv (Nat.le_trans hi hv.1) fun x hx w => by
      rcases w with w | w | w | w | w | w | w | w
      · exact inDirty_field _ _ _ _ _ (by decide) (hv.field_noWrap (w := 8) (by decide)).1 w
      all_goals exact (other_account hr (by decide) hd hx w).elim
  have KR : Kept s t (dataPtr receipt) PvRecOff.size
      [(88, 8), (96, 8), (104, 8), (112, 8), (120, 8), (136, 8), (144, 8)] :=
    Kept.of_frame F hr (Nat.le_trans hi hr.1) fun x hx w => by
      rcases w with w | w | w | w | w | w | w | w
      · exact (other_account hv (by decide) (spansDisjoint_symm hd) hx w).elim
      all_goals exact inDirty_field _ _ _ _ _ (by decide) (hr.field_noWrap (w := 8) (by decide)).1 w
  exact ⟨KV, KR⟩

/-- `cancelTail` writes exactly the queue total and seven receipt words, with these values. -/
theorem cancel_writes {vault receipt : AccountView} {slot : UInt64} {s t : SvmState}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hv : SpanValid (dataPtr vault) PvOff.size)
    (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hd : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (run : cancelTail vault receipt slot s = .ok () t) :
    CancelWrites (dataPtr vault) (dataPtr receipt) slot s t := by
  obtain ⟨KV, KR⟩ := cancel_kept hi hv hr hd run
  unfold cancelTail at run
  svm_symexec run using [accruePvReceipt]
  have aP : s₁.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) := by svm_frame_close
  have aS : s₁.readU64 (dataPtr receipt + PvRecOff.shares) = s.readU64 (dataPtr receipt + PvRecOff.shares) := by
    svm_frame_close
  have aL : s₁.readU64 (dataPtr receipt + PvRecOff.lastAccrualSlot) =
      s.readU64 (dataPtr receipt + PvRecOff.lastAccrualSlot) := by svm_frame_close
  have aC : s₁.readU64 (dataPtr receipt + PvRecOff.cumShareSlots) =
      s.readU64 (dataPtr receipt + PvRecOff.cumShareSlots) := by svm_frame_close
  have wC : t.readU64 (dataPtr receipt + PvRecOff.cumShareSlots) =
      s₂.readU64 (dataPtr receipt + PvRecOff.cumShareSlots) := by svm_frame_close
  rw [hs₂, SvmState.readU64_writeU64_same, aP, aS, aL, aC] at wC
  exact ⟨KV, KR, by svm_frame_close, wC, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close, hsub⟩

/-- **Op 6 exact spec (Issue #171)**: the accounts are the handler's own strict parse, and under span
    validity and disjointness of the vault and receipt data the post records are exactly the models. -/
theorem handleCancelWithdrawVault_exact {input : Ptr} {s t : SvmState}
    (room : 40 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (dataPtr receipt + PvRecOff.owner) = readPubkey s (keyPtr owner) ∧
      readPubkey s (dataPtr receipt + PvRecOff.vault) = readPubkey s (keyPtr vault) ∧
      (SpanValid (dataPtr vault) PvOff.size → SpanValid (dataPtr receipt) PvRecOff.size →
        spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size →
        CancelExact (VaultRec.read s (dataPtr vault)) (VaultRec.read t (dataPtr vault))
          (ReceiptRec.read s (dataPtr receipt)) (ReceiptRec.read t (dataPtr receipt)) s.slot) := by
  unfold handleCancelWithdrawVault at run
  svm_symexec run using [checkPvVault]
  obtain ⟨curSlot, sC, hClk, run⟩ := (bind_ok_iff ..).mp run
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok room hi (pv_getClockSlot_eq _ _ _ hClk)
  have ⟨clkF, clkS⟩ := clock_frame (by omega) hClk
  subst hSlot
  refine ⟨vault, receipt, owner, _, progId, hparse, hreq_1, hreq_9, hreq_8, fun hv hr hd => ?_⟩
  have tail : cancelTail vault receipt s.slot sC = .ok () t := run
  have exact := (cancel_writes (Nat.le_trans clkS.2 hi) hv hr hd tail).exact
  rwa [VaultRec.read_same (Kept.of_frame clkF hv (Nat.le_trans hi hv.1) fun _ _ w => w.elim),
    ReceiptRec.read_same (Kept.of_frame clkF hr (Nat.le_trans hi hr.1) fun _ _ w => w.elim)] at exact

/-- **Op 6 queue ledger from the exact spec**: the vault queue total drops by exactly the receipt's
    cancelled request, which it covered, and the receipt's request is cleared. -/
theorem handleCancelWithdrawVault_ledger {input : Ptr} {s t : SvmState}
    (room : 40 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, progId) s ∧
      (SpanValid (dataPtr vault) PvOff.size → SpanValid (dataPtr receipt) PvRecOff.size →
        spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size →
        (t.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat +
          (s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat ∧
        t.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        t.readU64 (dataPtr vault + PvOff.totalShares) = s.readU64 (dataPtr vault + PvOff.totalShares) ∧
        t.readU64 (dataPtr receipt + PvRecOff.shares) = s.readU64 (dataPtr receipt + PvRecOff.shares)) := by
  obtain ⟨vault, receipt, owner, ix, progId, parse, _, _, _, exact⟩ := handleCancelWithdrawVault_exact room hi run
  refine ⟨vault, receipt, owner, ix, progId, parse, fun hv hr hd => ?_⟩
  obtain ⟨ev, er, covered⟩ := exact hv hr hd
  refine ⟨?_, congrArg ReceiptRec.pendingWithdrawShares er, congrArg VaultRec.totalShares ev,
    congrArg ReceiptRec.shares er⟩
  rw [show t.readU64 (dataPtr vault + PvOff.totalPendingShares) = _ from congrArg VaultRec.totalPendingShares ev]
  exact cancel_pending_toNat _ _ covered

end Percolator.Verify.AbstractExactVaultSpecQueueCancel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecQueueCancel."
