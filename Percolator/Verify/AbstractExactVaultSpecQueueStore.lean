import Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
import Percolator.Verify.AbstractExactVaultSpecFrame

/-! # Exact Vault Spec Keystone: Op 5 Store Tail (Issue #171)

`requestStore` is the part of `handleRequestWithdrawVault` after the exit cap is priced: the queue-total
add, the receipt accrual and the four receipt stores. `request_writes` gives its write footprint and
written words once, and `RequestWrites.exact` turns them into exact post records of its start state.
`requestTail` puts the exit-cap pricing in front, and `request_tail_exact` proves the cap is `exitCap`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecQueueStore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
open Percolator.Verify.AbstractExactVaultSpecFrame

/-- Op 5 after the exit cap is priced: queue-total add, accrual and the four receipt stores. -/
def requestStore (vault receipt : AccountView) (reqShares curSlot unlockSlot capPayout : UInt64) :
    SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let oldPend ← loadU64 (AccountView.dataPtr vault) PvOff.totalPendingShares
  storeU64 (AccountView.dataPtr vault) PvOff.totalPendingShares (← checkedAdd64 oldPend reqShares)
  accruePvReceipt (AccountView.dataPtr receipt) curSlot
  storeU64 (AccountView.dataPtr receipt) PvRecOff.pendingWithdrawShares reqShares
  storeU64 (AccountView.dataPtr receipt) PvRecOff.withdrawRequestSlot curSlot
  storeU64 (AccountView.dataPtr receipt) PvRecOff.withdrawUnlockSlot unlockSlot
  storeU64 (AccountView.dataPtr receipt) PvRecOff.exitCapPayout capPayout

/-- Op 5 after the fresh NAV load: price the exit cap, then `requestStore`. -/
def requestTail (vault receipt : AccountView) (reqShares curSlot unlockSlot totSh totCap : UInt64) :
    SolanaM Unit := do
  let capPayout ← if totCap == 0 then pure 0 else Math.mulDiv64 reqShares totCap totSh
  requestStore vault receipt reqShares curSlot unlockSlot capPayout

/-- Exact post records of the Op 5 stores, start records `v`, `r` to post `v'`, `r'`, with the no-wrap
    guard of the queue-total add. -/
structure StoreExact (v v' : VaultRec) (r r' : ReceiptRec) (shares slot unlock cap : UInt64) : Prop where
  vault : v' = requestVault v shares
  receipt : r' = queueReceipt r shares slot unlock cap
  queue : v.totalPendingShares.toNat + shares.toNat < 2 ^ 64

/-- Write footprint and written words of `requestStore` from `s` to `t`, at data pointers `v` and `r`. -/
structure RequestWrites (v r : Ptr) (shares slot unlock cap : UInt64) (s t : SvmState) : Prop where
  vault : Kept s t v PvOff.size [(296, 8)]
  receipt : Kept s t r PvRecOff.size [(88, 8), (96, 8), (112, 8), (120, 8), (136, 8), (144, 8)]
  total : t.readU64 (v + PvOff.totalPendingShares) = s.readU64 (v + PvOff.totalPendingShares) + shares
  cum : (ReceiptRec.read t r).cumShareSlots = (accrue (ReceiptRec.read s r) slot).cumShareSlots
  last : t.readU64 (r + PvRecOff.lastAccrualSlot) = slot
  pending : t.readU64 (r + PvRecOff.pendingWithdrawShares) = shares
  request : t.readU64 (r + PvRecOff.withdrawRequestSlot) = slot
  unlock : t.readU64 (r + PvRecOff.withdrawUnlockSlot) = unlock
  cap : t.readU64 (r + PvRecOff.exitCapPayout) = cap
  queue : (s.readU64 (v + PvOff.totalPendingShares)).toNat + shares.toNat < 2 ^ 64

/-- The footprint and written words determine both post records. -/
theorem RequestWrites.exact {v r : Ptr} {shares slot unlock cap : UInt64} {s t : SvmState}
    (W : RequestWrites v r shares slot unlock cap s t) :
    StoreExact (VaultRec.read s v) (VaultRec.read t v) (ReceiptRec.read s r) (ReceiptRec.read t r)
      shares slot unlock cap := by
  obtain ⟨KV, KR, wT, wC, wL, wP, wR, wU, wE, queue⟩ := W
  refine ⟨?_, ?_, queue⟩
  · rw [VaultRec.read_ledger (KV.mono (dirty' := vaultLedger) (by decide)), wT,
      KV.readU64 (off := PvOff.totalShares) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalDeposited) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalTakeoverFees) (by decide) (by decide),
      KV.readU64 (off := PvOff.totalTakeoverCount) (by decide) (by decide)]
    rfl
  · simp only [ReceiptRec.read, accrue] at wC
    simp only [ReceiptRec.read, queueReceipt, accrue, wC, wL, wP, wR, wU, wE,
      KR.readU32 (off := PvRecOff.magic) (by decide) (by decide),
      KR.readKey (off := PvRecOff.vault) (by decide) (by decide),
      KR.readKey (off := PvRecOff.owner) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.shares) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.lastDepositSlot) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.startSlot) (by decide) (by decide),
      KR.readU64 (off := PvRecOff.minShares) (by decide) (by decide)]

/-- Write footprint of `requestStore`: one vault word and six receipt words. -/
theorem request_kept {vault receipt : AccountView} {shares slot unlock cap : UInt64} {s t : SvmState}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hv : SpanValid (dataPtr vault) PvOff.size)
    (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hd : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (run : requestStore vault receipt shares slot unlock cap s = .ok () t) :
    Kept s t (dataPtr vault) PvOff.size [(296, 8)] ∧ Kept s t (dataPtr receipt) PvRecOff.size
      [(88, 8), (96, 8), (112, 8), (120, 8), (136, 8), (144, 8)] := by
  unfold requestStore at run
  svm_symexec run using [accruePvReceipt, checkedAdd64]
  have F : SymFrame (fun x => inSpan (dataPtr vault + PvOff.totalPendingShares) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.cumShareSlots) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.lastAccrualSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.pendingWithdrawShares) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.withdrawRequestSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.withdrawUnlockSlot) 8 x ∨
      inSpan (dataPtr receipt + PvRecOff.exitCapPayout) 8 x) s t := by svm_frame_close
  have KV : Kept s t (dataPtr vault) PvOff.size [(296, 8)] :=
    Kept.of_frame F hv (Nat.le_trans hi hv.1) fun x hx w => by
      rcases w with w | w | w | w | w | w | w
      · exact inDirty_field _ _ _ _ _ (by decide) (hv.field_noWrap (w := 8) (by decide)).1 w
      all_goals exact (other_account hr (by decide) hd hx w).elim
  have KR : Kept s t (dataPtr receipt) PvRecOff.size [(88, 8), (96, 8), (112, 8), (120, 8), (136, 8), (144, 8)] :=
    Kept.of_frame F hr (Nat.le_trans hi hr.1) fun x hx w => by
      rcases w with w | w | w | w | w | w | w
      · exact (other_account hv (by decide) (spansDisjoint_symm hd) hx w).elim
      all_goals exact inDirty_field _ _ _ _ _ (by decide) (hr.field_noWrap (w := 8) (by decide)).1 w
  exact ⟨KV, KR⟩

/-- `requestStore` writes exactly the queue total and six receipt words, with these values. -/
theorem request_writes {vault receipt : AccountView} {shares slot unlock cap : UInt64} {s t : SvmState}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hv : SpanValid (dataPtr vault) PvOff.size)
    (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hd : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (run : requestStore vault receipt shares slot unlock cap s = .ok () t) :
    RequestWrites (dataPtr vault) (dataPtr receipt) shares slot unlock cap s t := by
  obtain ⟨KV, KR⟩ := request_kept hi hv hr hd run
  unfold requestStore at run
  svm_symexec run using [accruePvReceipt, checkedAdd64]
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
    by svm_frame_close, by svm_frame_close, hadd⟩

/-- **Op 5 tail, exact**: from the post-NAV state `s` the stores produce exactly `requestVault` and
    `queueReceipt` with cap `exitCap`, given 8 bytes of stack room. -/
theorem request_tail_exact {vault receipt : AccountView} {shares slot unlock totSh totCap : UInt64}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hv : SpanValid (dataPtr vault) PvOff.size) (hr : SpanValid (dataPtr receipt) PvRecOff.size)
    (hd : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (run : requestTail vault receipt shares slot unlock totSh totCap s = .ok () t) :
    StoreExact (VaultRec.read s (dataPtr vault)) (VaultRec.read t (dataPtr vault))
      (ReceiptRec.read s (dataPtr receipt)) (ReceiptRec.read t (dataPtr receipt))
      shares slot unlock (exitCap shares totCap totSh) := by
  unfold requestTail at run
  by_cases zero : (totCap == 0) = true
  · simp only [zero, ↓reduceIte] at run
    have store : requestStore vault receipt shares slot unlock 0 s = .ok () t := run
    rw [beq_iff_eq.mp zero, exitCap_zero]
    exact (request_writes hi hv hr hd store).exact
  · simp only [zero, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨cap, sM, priced, store⟩ := (bind_ok_iff ..).mp run
    have frame := SymFrame.of_mulDiv64 room priced
    have value := eq_exitCap _ _ _ _ (Math.mulDiv64_ok_spec _ _ _ _ _ _ room priced).2.1
    subst value
    have exact := (request_writes (Nat.le_trans frame.spLe hi) hv hr hd store).exact
    rwa [VaultRec.read_same (Kept.of_frame frame hv (Nat.le_trans hi hv.1) fun _ _ w => w.elim),
      ReceiptRec.read_same (Kept.of_frame frame hr (Nat.le_trans hi hr.1) fun _ _ w => w.elim)] at exact

end Percolator.Verify.AbstractExactVaultSpecQueueStore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecQueueStore."
