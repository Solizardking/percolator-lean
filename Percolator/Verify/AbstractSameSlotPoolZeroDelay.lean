import Percolator.Verify.AbstractSameSlotPoolTypes
import Percolator.Verify.AbstractInsWithdrawExists
import Percolator.Verify.AbstractVaultWithdrawFinal
import Percolator.Verify.AbstractVaultWithdrawFullM
import Percolator.Verify.AbstractVaultWithdrawFlat
import LeanSVM.Verify.Hygiene
/-! # Explicit Zero-Delay Theorems (Issue #138): Uncapped formulas, positive-gain & same-slot witnesses. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractSameSlotPoolZeroDelay
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open AbstractSameSlotPoolTypes AbstractInsWithdrawExists AbstractVaultWithdrawExists
  AbstractVaultWithdrawCpi AccountView
open AbstractVaultWithdrawFinal AbstractVaultWithdrawFull AbstractVaultWithdrawFlat
/-- When `withdrawDelaySlots = 0`, `wdPayNat` equals the uncapped pro-rata payout. -/
theorem ins_zero_delay_wdPayNat (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr) (ins : UInt64) (hdel :
    s.readU64 (pData + InsPoolOff.withdrawDelaySlots) = 0) (hfit : floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat
    (s.readU64 (pData + InsPoolOff.totalShares)).toNat ≤ 2 ^ 64 - 1) : wdPayNat s ix pData rData ins = floorMulDiv
    (s.readU64 (ix.ptr + 1)).toNat ins.toNat (s.readU64 (pData + InsPoolOff.totalShares)).toNat :=
  (by simp only [wdPayNat, capNat, hdel, show ¬(0 : UInt64) > 0 from by decide, ↓reduceIte] :
    wdPayNat s ix pData rData ins = min _ (2 ^ 64 - 1)).trans (Nat.min_eq_left hfit)
/-- When `withdrawDelaySlots = 0`, `payoutOfFull` reduces to the uncapped flat vault payout `payoutOf`. -/
theorem vault_zero_delay_payoutOfFull (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) (hdel : s.readU64 (dataPtr
    a.vault + PvOff.withdrawDelaySlots) = 0) : payoutOfFull a ix s = payoutOf a ix s := payoutOfFull_flat_eq a ix s hdel
/-- Positive-gain arithmetic witness (empty initial pool with `DEAD_SHARES = 1000` reserve). -/
theorem zero_delay_positive_gain_fresh_pool (slot d g : Nat) (hd : 1000 < d) (hgain : (d + 1) * d ≤ (d - 1000) * (d +
    g)) : eligible ⟨0, 0⟩ slot ⟨d - 1000, 0, slot, 0⟩ = d - 1000 ∧ d < floorMulDiv (d - 1000) (d + g) d :=
  ⟨zero_delay_eligible slot _, Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr hgain)⟩
/-- Concrete empty-pool witness (`DEAD_SHARES = 1000`). -/
theorem zero_delay_positive_gain_fresh_pool_witness (slot : Nat) : eligible ⟨0, 0⟩ slot ⟨999000, 0, slot, 0⟩ = 999000 ∧
    floorMulDiv 999000 (1000000 + 2000) 1000000 = 1000998 ∧ 1000000 < floorMulDiv 999000 (1000000 + 2000) 1000000 :=
  ⟨zero_delay_eligible slot _, by decide, by decide⟩
/-- Positive-gain arithmetic witness (non-empty pool with exact share-minting formula). -/
theorem zero_delay_positive_gain_existing_pool (slot preNav preSh d g : Nat) (hsh : 0 < floorMulDiv d preSh preNav)
    (hgain : (d + 1) * (preSh + floorMulDiv d preSh preNav) ≤ floorMulDiv d preSh preNav * (preNav + d + g)) :
    let sh := floorMulDiv d preSh preNav
    eligible ⟨0, 0⟩ slot ⟨sh, 0, slot, 0⟩ = sh ∧ d < floorMulDiv sh (preNav + d + g) (preSh + sh) :=
  ⟨zero_delay_eligible slot _, Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr hgain)⟩
/-- Concrete non-empty-pool witness. -/
theorem zero_delay_positive_gain_existing_pool_witness (slot : Nat) : let sh := floorMulDiv 1000000 1000000 1000000
    sh = 1000000 ∧ eligible ⟨0, 0⟩ slot ⟨sh, 0, slot, 0⟩ = 1000000 ∧ floorMulDiv sh (1000000 + 1000000 + 2) (1000000
    + sh) = 1000001 ∧ 1000000 < floorMulDiv sh (1000000 + 1000000 + 2) (1000000 + sh) :=
  ⟨by decide, zero_delay_eligible slot _, by decide, by decide⟩
section InsBufZeroDelay
variable {s : SvmState} {input : Ptr} {n : UInt64} {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64} {pool receipt
  owner dex mkt destTok mint vault tokProg percProg : AccountView} (parsed : Parsed10 s input n pool receipt owner dex
  mkt destTok mint vault tokProg percProg progId ix) (guards : WdGuards s pool receipt owner dex mkt destTok mint vault
  tokProg percProg progId ix) (room : MathSpecs.StackRoom s 96) (align : s.stackSp.toNat % 8 = 0) (receiptMem :
  WireAuto.CpiBufAuto.inAccMem (dataPtr receipt) 136) (poolMem : WireAuto.CpiBufAuto.inAccMem (dataPtr pool) 168)
  (disjoint : (dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (dataPtr receipt).toNat ∨ (dataPtr receipt).toNat +
  136 ≤ (dataPtr pool + InsPoolOff.totalShares).toNat) (hSameSlot : s.readU64 (dataPtr receipt +
  InsRecOff.lastDepositSlot) = s.slot) (hCool0 : s.readU64 (dataPtr pool + InsPoolOff.cooldownSlots) = 0) (hDel0 :
  s.readU64 (dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0) (hFit : floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
  ins.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ 2 ^ 64 - 1) (minOk : (if ix.len == 17 then
  s.readU64 (ix.ptr + 9) else 0).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins)
include parsed guards room align receiptMem poolMem disjoint hSameSlot hCool0 hDel0 hFit minOk
private theorem mkZeroDelayHyps {kind : UInt8} (market : ∀ t, MemStackOr s t (fun _ => False) → wdIns kind percProg mkt
    pool.dataPtr t = .ok ins t) (pay : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE → 0 < wdPayNat s ix
    pool.dataPtr receipt.dataPtr ins → PayPre tE kind pool dex mkt destTok mint vault tokProg percProg pool.dataPtr
    receipt.dataPtr (wdPayNat s ix pool.dataPtr receipt.dataPtr ins)) : WdHyps kind s input n pool receipt owner dex
    mkt destTok mint vault tokProg percProg progId ix ins := let _ := And.intro hSameSlot hFit
  ⟨parsed, guards, room, align, receiptMem, poolMem, disjoint, fun h => absurd (hCool0 ▸ h) (by decide),
    fun h => absurd (hDel0 ▸ h) (by decide), market, minOk, pay⟩
/-- Handler-level compiled zero-delay same-slot withdrawal witness for the Insurance pool (`kind = 0`). -/
theorem ins_zero_delay_same_slot_withdraw_exists (market : ∀ t, MemStackOr s t (fun _ => False) → wdIns 0 percProg mkt
    pool.dataPtr t = .ok ins t) (pay : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE → 0 < wdPayNat s ix
    pool.dataPtr receipt.dataPtr ins → PayPre tE 0 pool dex mkt destTok mint vault tokProg percProg pool.dataPtr
    receipt.dataPtr (wdPayNat s ix pool.dataPtr receipt.dataPtr ins)) : WdConcl 0 IxOp.withdrawInsurance s input pool
    receipt dex mkt destTok mint vault tokProg percProg ix ins ∧ wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
    floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat :=
  ⟨handleWithdrawInsurance_exists (mkZeroDelayHyps parsed guards room align receiptMem poolMem disjoint hSameSlot hCool0
    hDel0 hFit minOk market pay), ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩
/-- Handler-level compiled zero-delay same-slot withdrawal witness for the Buffer pool (`kind = 1`). -/
theorem buf_zero_delay_same_slot_withdraw_exists (market : ∀ t, MemStackOr s t (fun _ => False) → wdIns 1 percProg mkt
    pool.dataPtr t = .ok ins t) (pay : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE → 0 < wdPayNat s ix
    pool.dataPtr receipt.dataPtr ins → PayPre tE 1 pool dex mkt destTok mint vault tokProg percProg pool.dataPtr
    receipt.dataPtr (wdPayNat s ix pool.dataPtr receipt.dataPtr ins)) : WdConcl 1 IxOp.withdrawBuffer s input pool
    receipt dex mkt destTok mint vault tokProg percProg ix ins ∧ wdPayNat s ix pool.dataPtr receipt.dataPtr ins =
    floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat :=
  ⟨handleWithdrawBuffer_exists (mkZeroDelayHyps parsed guards room align receiptMem poolMem disjoint hSameSlot hCool0
    hDel0 hFit minOk market pay), ins_zero_delay_wdPayNat s ix pool.dataPtr receipt.dataPtr ins hDel0 hFit⟩
end InsBufZeroDelay
/-- Handler-level compiled zero-delay same-slot withdrawal witness for a flat `PercolatorVault`. -/
theorem vault_zero_delay_same_slot_withdraw_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s :
    SvmState) {P : SvmState → Prop} (hdr : Hdr input a ix progId s) (room : MathSpecs.StackRoom s 600) (align :
    s.stackSp.toNat % 8 = 0) (lay : Lay a ix) (hSameSlot : s.readU64 (dataPtr a.receipt + PvRecOff.lastDepositSlot) =
    s.slot) (hLock0 : s.readU64 (dataPtr a.vault + PvOff.lockupSlots) = 0) (hDel0 : s.readU64 (dataPtr a.vault +
    PvOff.withdrawDelaySlots) = 0) (hPreIm0 : s.readU64 (dataPtr a.vaultPfl + PflOff.totalIm) = 0) (hPend : (if
    s.readU64 (ix.ptr + 1) ≥ s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then s.readU64 (dataPtr
    a.receipt + PvRecOff.pendingWithdrawShares) else s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (dataPtr a.vault +
    PvOff.totalPendingShares)).toNat) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s) (T : ∀ r u, r.toNat =
    floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat (s.readU64 (dataPtr a.vault +
    PvOff.totalShares)).toNat → PreCpi a (s.readU64 (ix.ptr + 1)) (s.readU64 (dataPtr a.receipt + PvRecOff.shares))
    (s.readU64 (dataPtr a.vault + PvOff.totalShares)) (Wall a) 80 s u → u.readU64 (dataPtr a.vault +
    PvOff.totalPendingShares) = s.readU64 (dataPtr a.vault + PvOff.totalPendingShares) - (if s.readU64 (ix.ptr + 1) ≥
    s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then s.readU64 (dataPtr a.receipt +
    PvRecOff.pendingWithdrawShares) else s.readU64 (ix.ptr + 1)) → ∃ v, hwCpi a r 0 0 u = .ok () v ∧ P v) :
    (∃ v, handleWithdrawVault input s = .ok () v ∧ P v) ∧ payoutOfFull a ix s = payoutOf a ix s :=
  ⟨handleWithdrawVault_flat_cps input a ix progId s hdr room align lay ⟨hLock0 ▸ UInt64.toNat_zero ▸ (s.readU64
    (dataPtr a.receipt + PvRecOff.lastDepositSlot)).toNat_lt, decide_eq_true ((by rw [hSameSlot, hLock0,
    UInt64.add_zero] : s.readU64 (dataPtr a.receipt + PvRecOff.lastDepositSlot) + s.readU64 (dataPtr a.vault +
    PvOff.lockupSlots) = s.slot) ▸ UInt64.le_refl s.slot), by simp only [hPreIm0, beq_self_eq_true, Bool.true_or],
    hPend⟩ fh h T, payoutOfFull_flat_eq a ix s hDel0⟩
end Percolator.Verify.AbstractSameSlotPoolZeroDelay
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolZeroDelay."
