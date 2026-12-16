/-
  Percolator.Verify.PromiseCompanionFootprintsB
  Compiled owner-scoped write footprint of `LimitMatcher` (#176), on the kit of `PromiseCompanionFootprintsA`.
  PROVED here, for ALL six opcodes of the compiled `LimitMatcher.dispatch` (unknown opcodes never succeed):
  * `limitMatcher_dispatch_foot`: a successful dispatch on a valid serialized input with `2048 ≤ s.stackSp.toNat`
    (`HandlerFoot 2048`) writes only data bytes of real non-duplicate slots whose owner field is the matcher's own
    program id, plus its own stack below the entry stack pointer.
  * `limitMatcher_foreign_kept` / `limitMatcher_exec_foreign_kept`: lifted through `commitTx` and
    `executeChainTxnWithCpi`, every pre-existing account owned by ANY other program (Core `Dex` / `Market` /
    `Portfolio`, every other companion, SPL token accounts, system accounts) is equal before and after.
  `LimitMatcher` performs no CPI, so no CPI write window is involved. The chain-level statements are about
  top-level transactions. For a run as a CPI callee only `limitMatcher_dispatch_foot` applies.
  NOT proved here: the seven CPI-bearing companions (`InsuranceModule`, `PercolatorVault`, `IncentivesModule`,
  `GovernanceModule`, `RewardModule`, `OracleAdapter`, `EwmaOracle`) and `OracleAmmMatcher`. Nothing is assumed.
-/
import Percolator.LimitMatcher
import Percolator.Verify.PromiseCompanionFootprintsA

namespace Percolator.Verify.PromiseCompanionFootprintsB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DispatchWaveAuto
open Percolator.LimitMatcher Percolator.Verify.PromiseCompanionFootprintsA

/-! ### Book spans -/
/-- A write of `k` bytes at offset `c` of order slot `i < 8` stays inside the 896-byte book record. -/
theorem ord_rec {d i c x : Ptr} {k : Nat} (hi : i < MAX_ORDERS) (le : c.toNat + k ≤ 80)
    (h : WSpan (orderPtrAt d i + c) k x) : Rec d 896 x := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have e : orderPtrAt d i + c = d + (BookOff.ordersBase + i * BookOff.orderStride + c) := by
    simp only [orderPtrAt, UInt64.add_assoc]
  have n : (BookOff.ordersBase + i * BookOff.orderStride + c).toNat = 256 + 80 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.ordersBase, BookOff.orderStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
macro_rules | `(tactic| rec_span) => `(tactic| (
  with_reducible refine ord_rec ?_ ?_
  · first
      | assumption
      | exact And.left (by assumption)
  · decide))

/-! ### Kernels: every write stays in the book record -/
theorem clearOrderSlot_Foot {d i : Ptr} (hi : i < MAX_ORDERS) : Foot (Rec d 896) 0 (clearOrderSlot d i) := by
  unfold clearOrderSlot
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem clearOrderSlot_foot {d i : Ptr} {s t : SvmState} (hi : i < MAX_ORDERS)
    (h : clearOrderSlot d i s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  clearOrderSlot_Foot hi s () t (Nat.zero_le _) h
theorem clearAll_Foot {d : Ptr} (i : UInt64) : Foot (Rec d 896) 0 (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.bind (clearOrderSlot_Foot hi) fun _ => ih
  | case2 i hi =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.pureOp _
theorem clearAll_foot {d i : Ptr} {s t : SvmState} (h : clearAllOrdersLoop d i s = .ok () t) :
    SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  clearAll_Foot i s () t (Nat.zero_le _) h
theorem computeTrig_Foot {W : Ptr → Prop} {b : Bool} {m d l sl : UInt64} :
    Foot W 8 (computeTriggerExecPrice b m d l sl) := by
  unfold computeTriggerExecPrice
  apply Foot.relax
  case h => foot_go
  case le => decide
/-- The fill kernel, analysed structurally (each join point once). -/
theorem tryFill_Foot {d o q i c : Ptr} (hi : i < MAX_ORDERS) (hq : q.toNat + 16 ≤ 896) :
    Foot (Rec d 896) 24 (tryFillOrderSlot d o q i c) := by
  unfold tryFillOrderSlot
  apply Foot.relax
  case h => foot_go [computeTrig_Foot]
  case le => decide
theorem scan_Foot {d o q c : Ptr} (hq : q.toNat + 16 ≤ 896) (i : UInt64) :
    Foot (Rec d 896) (24 * (8 - i.toNat)) (scanAndFillSlotLoop d o q c i) := by
  induction i using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [tryFill_Foot hi hq, ih]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, MAX_ORDERS] at lt ⊢
      omega
  | case2 i hi =>
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
theorem fillBatch_Foot {d p c k : Ptr} (hk : k ≤ MAX_LEGS) (i : UInt64) :
    Foot (Rec d 896) (192 * (k.toNat - i.toNat)) (fillBatchOffersLoop d p c i k) := by
  induction i using fillBatchOffersLoop.induct p k with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have le := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h =>
      foot_go [scan_Foot (by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.quotesBase, UInt64.toNat_ofNat]
        omega) 0, ih]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at lt ⊢
      omega
  | case2 i hi =>
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
theorem fillBatch_foot {d p c k : Ptr} {s t : SvmState} (hk : k ≤ MAX_LEGS) (hr : 1536 ≤ s.stackSp.toNat)
    (h : fillBatchOffersLoop d p c 0 k s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 1536 :=
  ((fillBatch_Foot hk 0).relax (by
    have := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this ⊢
    omega)) s () t hr h
/-- The `SysvarInstructions` caller check is read-only. -/
theorem checkCaller_foot {a b l p q : Ptr} {s t : SvmState}
    (h : checkCallerIsPercolatorTradeWithMatcher a b l p q s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 := by
  have foot : Foot (fun _ => False) 0 (checkCallerIsPercolatorTradeWithMatcher a b l p q) := by
    unfold checkCallerIsPercolatorTradeWithMatcher
    apply Foot.relax
    case h => foot_go
    case le => decide
  exact foot s () t (Nat.zero_le _) h

/-! ### Handlers: every write is program-owned data of a real slot -/
theorem initBook_foot : HandlerFoot 0 handleInitBook := by
  intro input accs ixLen s t hv _ h
  unfold handleInitBook at h
  svm_symexec +split h
  all_goals own_done 896 slot4 hv hparse
theorem placeOrder_foot : HandlerFoot 0 handlePlaceOrder := by
  intro input accs ixLen s t hv _ h
  unfold handlePlaceOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem fillOrders_foot : HandlerFoot 2048 handleFillOrders := by
  intro input accs ixLen s t hv hr h
  unfold handleFillOrders at h
  svm_symexec +split h using [checkCaller_foot, fillBatch_foot]
  all_goals own_done 896 slot3 hv hparse
theorem cancelOrder_foot : HandlerFoot 0 handleCancelOrder := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem cancelAll_foot : HandlerFoot 0 handleCancelAll := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelAll at h
  svm_symexec +split h using [clearAll_foot]
  all_goals own_done 896 slot2 hv hparse
theorem crankTrailing_foot : HandlerFoot 40 handleCrankTrailing := by
  intro input accs ixLen s t hv hr h
  unfold handleCrankTrailing at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 896 slot2 hv hparse

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `LimitMatcher.dispatch` (any opcode) writes only data of
    real slots owned by the matcher program itself. -/
theorem limitMatcher_dispatch_foot : HandlerFoot 2048 LimitMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold LimitMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact initBook_foot hv (Nat.zero_le _) h
  · exact placeOrder_foot hv (Nat.zero_le _) h
  · exact fillOrders_foot hv hr h
  · exact cancelOrder_foot hv (Nat.zero_le _) h
  · exact cancelAll_foot hv (Nat.zero_le _) h
  · exact crankTrailing_foot hv (by omega) h
/-- **Foreign-account preservation**: a successful `LimitMatcher` transaction commits every pre-existing account
    owned by another program unchanged (`c'.accts k = c.accts k`). -/
theorem limitMatcher_foreign_kept (progId : Pubkey) :
    TxPreserves progId (LimitMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  limitMatcher_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: any `LimitMatcher` transaction, successful or reverted, keeps every foreign account. -/
theorem limitMatcher_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId LimitMatcher.dispatch metas signers ix hCpi) :=
  limitMatcher_dispatch_foot.exec (by decide) hB hPol

end Percolator.Verify.PromiseCompanionFootprintsB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprintsB."
