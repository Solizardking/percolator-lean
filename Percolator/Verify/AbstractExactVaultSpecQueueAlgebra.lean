import Percolator.Verify.AbstractExactVaultSpecModel

/-! # Exact Vault Spec Keystone: Withdrawal Queue Model And Algebra (Issue #171)

Pure record models of Op 5 (`RequestWithdrawVault`) and Op 6 (`CancelWithdrawVault`): the reward
accrual of a receipt (`accrue`), the request-time exit cap (`exitCap`), and the post records of the
vault and the receipt. No `SvmState` appears in the lemmas. The lemmas are the no-wrap facts a consumer needs
to read the models in `Nat`, and `inDirty_field`, which places a written word inside a dirty list. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel

/-- `accruePvReceipt` on a record: add `active shares * elapsed slots` (saturating) and stamp the slot. -/
def accrue (r : ReceiptRec) (slot : UInt64) : ReceiptRec :=
  { r with
    cumShareSlots := PercolatorVault.satAdd64 r.cumShareSlots
      (satMul64 (if r.shares ≥ r.pendingWithdrawShares then r.shares - r.pendingWithdrawShares else 0)
        (if slot > r.lastAccrualSlot then slot - r.lastAccrualSlot else 0))
    lastAccrualSlot := slot }

/-- Request-time exit cap `floor(shares * totCap / totalShares)` as a machine word. -/
def exitCap (shares totCap totalShares : UInt64) : UInt64 :=
  UInt64.ofNat (shares.toNat * totCap.toNat / totalShares.toNat)

/-- Receipt after the Op 5 stores: accrue, then queue `shares` at `slot` with the given unlock slot and cap. -/
def queueReceipt (r : ReceiptRec) (shares slot unlock cap : UInt64) : ReceiptRec :=
  { accrue r slot with
    pendingWithdrawShares := shares
    withdrawRequestSlot := slot
    withdrawUnlockSlot := unlock
    exitCapPayout := cap }

/-- Receipt after Op 5 on vault `v` at `slot` with fresh realized capital `totCap`: unlock after the vault's
    delay, exit cap `floor(shares * totCap / totalShares)`. -/
def requestReceipt (r : ReceiptRec) (v : VaultRec) (shares slot totCap : UInt64) : ReceiptRec :=
  queueReceipt r shares slot (slot + v.withdrawDelaySlots) (exitCap shares totCap v.totalShares)

/-- Vault after Op 5: the queue total grows by the requested shares. -/
def requestVault (v : VaultRec) (shares : UInt64) : VaultRec :=
  { v with totalPendingShares := v.totalPendingShares + shares }

/-- Receipt after Op 6: accrue, clear the request and restart the reward window at `slot`. -/
def cancelReceipt (r : ReceiptRec) (slot : UInt64) : ReceiptRec :=
  { accrue r slot with
    pendingWithdrawShares := 0
    withdrawRequestSlot := 0
    withdrawUnlockSlot := 0
    exitCapPayout := 0
    startSlot := slot }

/-- Vault after Op 6: the queue total drops by the cancelled request. -/
def cancelVault (v : VaultRec) (pending : UInt64) : VaultRec :=
  { v with totalPendingShares := v.totalPendingShares - pending }

/-- The exit cap never wraps: requested shares are at most the share supply. -/
theorem exitCap_toNat (shares totCap totalShares : UInt64) (le : shares.toNat ≤ totalShares.toNat) :
    (exitCap shares totCap totalShares).toNat = shares.toNat * totCap.toNat / totalShares.toNat := by
  have bound : shares.toNat * totCap.toNat / totalShares.toNat ≤ totCap.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)
  have lt := totCap.toNat_lt
  unfold exitCap
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The exit cap is at most the realized capital it prices against. -/
theorem exitCap_le (shares totCap totalShares : UInt64) (le : shares.toNat ≤ totalShares.toNat) :
    (exitCap shares totCap totalShares).toNat ≤ totCap.toNat := by
  rw [exitCap_toNat shares totCap totalShares le]
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)

/-- A word whose `Nat` value is the floor quotient is the exit cap. -/
theorem eq_exitCap (q shares totCap totalShares : UInt64)
    (h : q.toNat = shares.toNat * totCap.toNat / totalShares.toNat) : q = exitCap shares totCap totalShares := by
  rw [exitCap, ← h, UInt64.ofNat_toNat]

/-- With no realized capital the exit cap is zero. -/
theorem exitCap_zero (shares totalShares : UInt64) : exitCap shares 0 totalShares = 0 := by
  show UInt64.ofNat (shares.toNat * 0 / totalShares.toNat) = 0
  rw [Nat.mul_zero, Nat.zero_div]
  rfl

/-- Queue growth in `Nat` when the checked add did not overflow. -/
theorem request_pending_toNat (total shares : UInt64) (h : total.toNat + shares.toNat < 2 ^ 64) :
    (total + shares).toNat = total.toNat + shares.toNat := by
  simp only [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- Queue shrink in `Nat` when the checked subtract did not underflow. -/
theorem cancel_pending_toNat (total pending : UInt64) (h : pending.toNat ≤ total.toNat) :
    (total - pending).toNat + pending.toNat = total.toNat := by
  have h1 : (total - pending).toNat = total.toNat - pending.toNat :=
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr h)
  rw [h1]
  omega

/-- A byte of the field `[base + off, base + off + w)` lies in any dirty list that names the field. -/
theorem inDirty_field (base off w x : Ptr) (dirty : List (Nat × Nat)) (mem : (off.toNat, w.toNat) ∈ dirty)
    (nw : (base + off).toNat = base.toNat + off.toNat) (hx : inSpan (base + off) w x) :
    InDirty base dirty x := by
  exact ⟨(off.toNat, w.toNat), mem, by
    rw [← nw]
    exact hx⟩

/-- A byte of a field of one account is not a byte of a disjoint account. -/
theorem other_account {b1 l1 b2 l2 off w x : Ptr} (valid : SpanValid b2 l2)
    (fit : off.toNat + w.toNat ≤ l2.toNat) (disj : spansDisjoint b1 l1 b2 l2) (hx : inSpan b1 l1 x)
    (hw : inSpan (b2 + off) w x) : False := by
  have inner := valid.inSpan_sub fit hw
  unfold inSpan at hx inner
  unfold spansDisjoint at disj
  omega

end Percolator.Verify.AbstractExactVaultSpecQueueAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecQueueAlgebra."
