import Percolator.Verify.AbstractVaultDepositNavPost
import Percolator.Verify.AbstractExactVaultSpecWithdrawCommit

/-! # Exact Vault Spec: `handleDepositVault` (Op 2) Records (Issue #171)

Record-level exact spec of the compiled deposit. Vault: the post record is `depositVault` of the entry
record (new supply, saturating cumulative deposit, every other field unchanged). Receipt: the post
record is `depositReceipt` of the record after the receipt branch (`T.ready`, equal to the entry state
for an existing receipt), with the accrual of `accrueRec` on a top-up. Both hold on the pre-CPI state
and, through the reusable CPI frame, on the final state of `dispatch` (`dispatch_deposit_exact`).
Scope: the priced arm (`totalShares ≠ 0`). The record a fresh receipt is initialized to and the Core
portfolio credit are not restated here (`AbstractVaultDeposit.dispatch_spot_no_dilution_final_nav`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecCpi
open Percolator.Verify.AbstractExactVaultSpecWithdrawCommit (accrueRec accrue_exact)
open LeanSVM.Verify.MathAuto (toNat_add_eq)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Pure model of a deposit on the vault record. -/
def depositVault (v : VaultRec) (amount total : UInt64) : VaultRec :=
  { v with totalShares := total, totalDeposited := PercolatorVault.satAdd64 v.totalDeposited amount }

/-- The update kernel is exact on the vault record: supply and cumulative deposit, nothing else. -/
theorem apply_deposit_vault_exact {rData vData : Ptr} {existing : Bool} {slot amount minted total : UInt64}
    {s t : SvmState} (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size)
    (hd : spansDisjoint rData PvRecOff.size vData PvOff.size) (above : s.stackSp.toNat ≤ vData.toNat)
    (run : pvApplyDepositReceipt rData vData existing slot amount minted total s = .ok () t) :
    VaultRec.read t vData = depositVault (VaultRec.read s vData) amount total := by
  have K : Kept s t vData PvOff.size [(152, 8), (272, 8)] :=
    Kept.of_frame (apply_deposit_frame hr hv run) hv above fun x hx w => by
      rcases w with r | a | b
      · exact absurd r (not_inSpan_of_spansDisjoint hd hx)
      · have nat := (hv.field_noWrap (off := PvOff.totalShares) (w := 8) (by decide)).1
        unfold inSpan at a
        exact ⟨(152, 8), List.mem_cons_self, nat ▸ a.1, nat ▸ a.2⟩
      · have nat := (hv.field_noWrap (off := PvOff.totalDeposited) (w := 8) (by decide)).1
        unfold inSpan at b
        exact ⟨(272, 8), List.mem_cons_of_mem _ List.mem_cons_self, nat ▸ b.1, nat ▸ b.2⟩
  have E := Percolator.Verify.AbstractVaultAmmRewards.compiled_pv_applyDeposit_effects hr hv hd run
  rw [VaultRec.read_ledger (K.mono (by decide)), E.2.2.2.1, E.2.2.2.2.2.2,
    K.readU64 (off := PvOff.totalTakeoverFees) (by decide) (by decide),
    K.readU64 (off := PvOff.totalTakeoverCount) (by decide) (by decide),
    K.readU64 (off := PvOff.totalPendingShares) (by decide) (by decide)]
  rfl

/-- **Op 2 exact vault record, pre-CPI state.** Along the compiled pricing trace, after the floor mint
    and the receipt update the vault record is exactly `depositVault` of the entry record. -/
theorem deposit_vault_exact {input : Ptr} {s sPre sPost : SvmState} (T : DepositPricingTrace input s)
    {amount shares minted total : UInt64} (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat)
    (mint : Math.mulDiv64 amount shares T.nav T.aligned = .ok minted sPre)
    (applied : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot amount minted total sPre = .ok () sPost) :
    VaultRec.read sPost T.vault.dataPtr = depositVault (VaultRec.read s T.vault.dataPtr) amount total := by
  have pre := (pricing_prefix_frame layout count T.receiptRun T.clockRun T.countRun T.contextRun T.navRun
    T.spotRun).trans_false_right (SymFrame.of_mulDiv64 room mint)
  have K0 : Kept s sPre T.vault.dataPtr PvOff.size [] :=
    Kept.of_frame pre layout.vaultValid layout.vaultAbove fun x hx w =>
      absurd w (not_inSpan_of_spansDisjoint layout.receiptVault hx)
  rw [apply_deposit_vault_exact layout.receiptValid layout.vaultValid layout.receiptVault
    (Nat.le_trans pre.spLe layout.vaultAbove) applied, VaultRec.read_same K0]

/-- Pure model of a deposit on a receipt record (after the accrual of a top-up, if any). -/
def depositReceipt (r : ReceiptRec) (slot minted : UInt64) : ReceiptRec :=
  { r with
    shares := r.shares + minted
    lastDepositSlot := slot
    startSlot := slot
    lastAccrualSlot := slot
    minShares := if r.shares == 0 then r.shares + minted
      else if r.minShares <= r.shares + minted then r.minShares else r.shares + minted }

private theorem apply_fresh {rData vData : Ptr} {slot amount minted total : UInt64} {s t : SvmState}
    (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size)
    (hd : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData false slot amount minted total s = .ok () t) :
    ReceiptRec.read t rData = depositReceipt (ReceiptRec.read s rData) slot minted := by
  unfold pvApplyDepositReceipt at run
  svm_symexec run
  simp only [ReceiptRec.read, depositReceipt, ReceiptRec.mk.injEq]
  and_intros
  all_goals svm_pres_close

/-- The update kernel is exact on the receipt record: a top-up accrues first, then both arms credit. -/
theorem apply_deposit_receipt_exact {rData vData : Ptr} {existing : Bool} {slot amount minted total : UInt64}
    {s t : SvmState} (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size)
    (hd : spansDisjoint rData PvRecOff.size vData PvOff.size) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyDepositReceipt rData vData existing slot amount minted total s = .ok () t) :
    ReceiptRec.read t rData = depositReceipt
      (if existing then accrueRec (ReceiptRec.read s rData) slot else ReceiptRec.read s rData) slot minted := by
  cases existing
  · exact apply_fresh hr hv hd run
  · unfold pvApplyDepositReceipt at run
    simp only [↓reduceIte] at run
    obtain ⟨_, a, acc, rest⟩ := (bind_ok_iff ..).mp run
    have fresh : pvApplyDepositReceipt rData vData false slot amount minted total a = .ok () t := by
      unfold pvApplyDepositReceipt
      simpa only [Bool.false_eq_true, ↓reduceIte, pure_bind] using rest
    rw [apply_fresh hr hv hd fresh, (accrue_exact hr hi acc).1]
    rfl

/-- **Op 2 exact receipt record, pre-CPI state**, relative to the state after the receipt branch. -/
theorem deposit_receipt_exact {input : Ptr} {s sPre sPost : SvmState} (T : DepositPricingTrace input s)
    {amount shares minted total : UInt64} (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mint : Math.mulDiv64 amount shares T.nav T.aligned = .ok minted sPre)
    (applied : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot amount minted total sPre = .ok () sPost) :
    ReceiptRec.read sPost T.receipt.dataPtr = depositReceipt
      (if s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0
        then accrueRec (ReceiptRec.read T.ready T.receipt.dataPtr) T.slot
        else ReceiptRec.read T.ready T.receipt.dataPtr) T.slot minted := by
  have branch := (receipt_frame layout.receiptValid T.receiptRun).1.spLe
  have tail := (pricing_tail_frame layout count T.receiptRun T.clockRun T.countRun T.contextRun T.navRun
    T.spotRun).trans_false_right (SymFrame.of_mulDiv64 room mint)
  have K0 : Kept T.ready sPre T.receipt.dataPtr PvRecOff.size [] :=
    Kept.of_frame tail layout.receiptValid
      (Nat.le_trans branch (Nat.le_trans hi layout.receiptValid.1)) fun _ _ w => w.elim
  rw [apply_deposit_receipt_exact layout.receiptValid layout.vaultValid layout.receiptVault
    (Nat.le_trans tail.spLe (Nat.le_trans branch hi)) applied, ReceiptRec.read_same K0]

/-- **Op 2 exact records on the final state of the compiled dispatcher.** A successful opcode-2 dispatch
    along the pricing trace `T` mints exactly the floor quotient and ends with the vault record
    `depositVault` and the receipt record `depositReceipt`. The Core CPI forwards neither account, so
    the only premises beyond the run are address geometry. -/
theorem dispatch_deposit_exact {input : Ptr} {s s1 sPre sPost : SvmState} (T : DepositPricingTrace input s)
    {minted : UInt64} (op : s.readU8 (T.ix.ptr + 0) = 2) (run : PercolatorVault.dispatch input s = .ok () s1)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl) (count : T.nMkts.toNat ≤ 8)
    (room : 8 ≤ T.aligned.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (shares : T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0)
    (mul : Math.mulDiv64 (s.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre)
    (applyRun : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot (s.readU64 (T.ix.ptr + 1)) minted
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost)
    (supply : DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg])
    (out : ∀ x, inSpan T.vault.dataPtr PvOff.size x ∨ inSpan T.receipt.dataPtr PvRecOff.size x →
      ¬ CpiCommitted.CpiFoot sPost [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg] x) :
    minted.toNat = (s.readU64 (T.ix.ptr + 1)).toNat *
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat / T.nav.toNat ∧
    VaultRec.read s1 T.vault.dataPtr = depositVault (VaultRec.read s T.vault.dataPtr)
      (s.readU64 (T.ix.ptr + 1)) (s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) ∧
    ReceiptRec.read s1 T.receipt.dataPtr = depositReceipt
      (if s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0
        then accrueRec (ReceiptRec.read T.ready T.receipt.dataPtr) T.slot
        else ReceiptRec.read T.ready T.receipt.dataPtr) T.slot minted := by
  obtain ⟨_, n, vault, ix, progId, receipt, pfl, perc, depositor, token, dex, mint, dexVault, tokProg,
    mCtx, nMkts, slot, navDep, ready, clock, counted, pre, navOut, aligned, amount, totSh,
    hp, hc, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    hr, hclock, hn, _, hctx, hnav, hspot, _, hreads, rfl, rfl, hmint⟩ := dispatch_spot_no_dilution T.parse op run
  cases hp.symm.trans T.parse
  cases hc.symm.trans T.cursor
  cases hc1.symm.trans T.cursor1
  cases hc2.symm.trans T.cursor2
  cases hc3.symm.trans T.cursor3
  cases hc4.symm.trans T.cursor4
  cases hc5.symm.trans T.cursor5
  cases hc6.symm.trans T.cursor6
  cases hc7.symm.trans T.cursor7
  cases hc8.symm.trans T.cursor8
  cases hr.symm.trans T.receiptRun
  cases hclock.symm.trans T.clockRun
  cases hn.symm.trans T.countRun
  cases hctx.symm.trans T.contextRun
  cases hnav.symm.trans T.navRun
  cases hspot.symm.trans T.spotRun
  obtain ⟨m, total, mintState, postState, applied, transferred, _, _, arithmetic⟩ := hmint room
  obtain ⟨hmul, floor, htotal, _⟩ := arithmetic shares
  rw [(hreads layout count).2.1] at htotal floor
  cases hmul.symm.trans mul
  obtain rfl : total = s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted :=
    UInt64.toNat_inj.mp (by rw [toNat_add_eq (htotal ▸ total.toNat_lt), htotal])
  cases applied.symm.trans applyRun
  have keeps := deposit_tail_keeps supply.room supply.nonzero supply.headers supply.nowrap transferred
  exact ⟨floor, (keeps.vaultRec layout.vaultValid fun x hx => out x (Or.inl hx)).trans
      (deposit_vault_exact T layout count room mul applyRun),
    (keeps.receiptRec layout.receiptValid fun x hx => out x (Or.inr hx)).trans
      (deposit_receipt_exact T layout count room hi mul applyRun)⟩

end Percolator.Verify.AbstractExactVaultSpecDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecDeposit."
