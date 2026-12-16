import Percolator.OracleAmmMatcher
import Percolator.Verify.AbstractEntrypointDispatch

/-!
Full `OracleAmmMatcher.entrypoint` → `OracleAmmMatcher.dispatch` → `handleOracleAmmQuote`
validation bridge (`OracleAmmEntryPre` and `OracleAmmEntryPre.entrypoint_of_body`):
threads EVERY entrypoint check (`parseIxOnly`, `op = 2`, `parseStrict3`, `ctx` writable / owner /
size / magic, `k = 1`, `mode ∈ {0, 1, 4}`, `maxQty > 0`, `mark > 0`, `allowedMarkets` allowlist
lookup `findAmmMarketSlotLoop`, and `lpPfl` owner / size / magic / dex / matcherCtx / key binding)
directly into `oracleAmmQuoteBody` (Issue #157 Astra P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowAmmEntry

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractEntrypointDispatch Percolator.Verify.AbstractWindDownAndLiveness

/-- Full entrypoint-level preconditions for `OracleAmmMatcher.entrypoint` Op 2
    (`handleOracleAmmQuote`), covering allowlist, ownership, and portfolio-context validation. -/
structure OracleAmmEntryPre (ammInput : Ptr) (ctx feedAcc lpPfl : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (reqSeq mid maxQty mark maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong ramping : UInt8) (s : SvmState) where
  n0 : UInt64
  acc0 : AccountView
  ix0 : LeanSVM.ByteSlice
  pid0 : Ptr
  parseIx : parseIxOnly ammInput s = .ok (n0, acc0, ix0, pid0) s
  ix0Len : 1 ≤ ix0.len.toNat
  opEq : s.readU8 ix0.ptr = 2
  parse3 : parseStrict3 ammInput PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s
  ixLen : 80 ≤ ix.len.toNat
  ctxWr : AccountView.isWritable ctx s = .ok true s
  ctxOwn : pubkeyEq (AccountView.ownerPtr ctx) progId s = .ok true s
  ctxLen : AccountView.dataLen ctx s = .ok AmmOff.size s
  ctxMagic : s.readU32 (AccountView.dataPtr ctx + AmmOff.magic) = MAGIC_MRET
  kOne : (s.readU8 (ix.ptr + 1)).toUInt64 = 1
  reqSeqEq : s.readU64 (ix.ptr + 24) = reqSeq
  modeEq : s.readU8 (ix.ptr + 32 + 0) = mode
  sideEq : s.readU8 (ix.ptr + 32 + 1) = takerIsLong
  rampEq : s.readU8 (ix.ptr + 32 + 2) = ramping
  midEq : s.readU64 (ix.ptr + 32 + 8) = mid
  maxQtyEq : s.readU64 (ix.ptr + 32 + 16) = maxQty
  markEq : s.readU64 (ix.ptr + 32 + 32) = mark
  maxMoveEq : s.readU64 (ix.ptr + 32 + 40) = maxMove
  modeValid : mode = 0 ∨ mode = 1 ∨ mode = 4
  maxQtyPos : 0 < maxQty.toNat
  markPos : 0 < mark.toNat
  nAllowedEq : (s.readU8 (AccountView.dataPtr ctx + AmmOff.allowedCount)).toUInt64 = nAllowed
  nAllowedLo : 1 ≤ nAllowed.toNat
  nAllowedHi : nAllowed.toNat ≤ MAX_LEGS.toNat
  findSlot : findAmmMarketSlotLoop (AccountView.dataPtr ctx) mid 0 nAllowed s = .ok mSlot s
  mSlotLt : mSlot.toNat < nAllowed.toNat
  lpOwn : pubkeyEq (AccountView.ownerPtr lpPfl)
    (AccountView.dataPtr ctx + AmmOff.percolatorProg) s = .ok true s
  lpLen : AccountView.dataLen lpPfl s = .ok PflOff.size s
  lpMagic : s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO
  lpDex : pubkeyEq (AccountView.dataPtr lpPfl + PflOff.dex)
    (AccountView.dataPtr ctx + AmmOff.dex) s = .ok true s
  lpCtx : pubkeyEq (AccountView.dataPtr lpPfl + PflOff.matcherCtx)
    (AccountView.keyPtr ctx) s = .ok true s
  lpKey : pubkeyEq (AccountView.keyPtr lpPfl)
    (AccountView.dataPtr ctx + AmmOff.lpPfl) s = .ok true s

/-- Lifts any `oracleAmmQuoteBody` execution to FULL `handleOracleAmmQuote`,
    `OracleAmmMatcher.dispatch`, and `OracleAmmMatcher.entrypoint` execution. -/
theorem OracleAmmEntryPre.entrypoint_of_body {ammInput : Ptr} {ctx feedAcc lpPfl : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {reqSeq mid maxQty mark maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong ramping : UInt8} {s t : SvmState}
    (E : OracleAmmEntryPre ammInput ctx feedAcc lpPfl ix progId
      reqSeq mid maxQty mark maxMove mSlot nAllowed mode takerIsLong ramping s)
    (hBody : oracleAmmQuoteBody (AccountView.dataPtr ctx)
      (AccountView.dataPtr ctx + AmmOff.slotsBase + mSlot * AmmOff.slotStride)
      (AccountView.dataPtr lpPfl) feedAcc reqSeq mid maxQty mark maxMove mSlot nAllowed
      mode takerIsLong ramping s = .ok () t) :
    handleOracleAmmQuote ammInput s = .ok () t ∧
    OracleAmmMatcher.dispatch ammInput s = .ok () t ∧
    OracleAmmMatcher.entrypoint ammInput s = (0, t) := by
  have hM : (mode == 0 || mode == 1 || mode == 4) = true := by
    rcases E.modeValid with rfl | rfl | rfl
    all_goals rfl
  have hQ : decide (0 < maxQty) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.maxQtyPos)
  have hP : decide (0 < mark) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.markPos)
  have h1 : decide (1 ≤ nAllowed) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr E.nAllowedLo)
  have h2 : decide (nAllowed ≤ MAX_LEGS) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr E.nAllowedHi)
  have rd {α : Type} {a b : α} (h : a = b) : SvmStep.ok a s = SvmStep.ok b s := congrArg (SvmStep.ok · s) h
  have hHandle : handleOracleAmmQuote ammInput s = .ok () t := by
    unfold handleOracleAmmQuote
    refine bind_step E.parse3 (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr E.ixLen))) ?_)
    refine bind_step E.ctxWr (bind_step (guard rfl) ?_)
    refine bind_step E.ctxOwn (bind_step (guard rfl) ?_)
    refine bind_step E.ctxLen (bind_step (guard (by simp)) ?_)
    refine bind_step (rd E.ctxMagic) (bind_step (guard (by simp)) ?_)
    refine bind_step (rd rfl) (bind_step (guard (by simp [E.kOne])) ?_)
    refine bind_step (rd E.reqSeqEq) ?_
    refine bind_step (rd E.modeEq) ?_
    refine bind_step (rd E.sideEq) ?_
    refine bind_step (rd E.rampEq) ?_
    refine bind_step (rd E.midEq) ?_
    refine bind_step (rd E.maxQtyEq) ?_
    refine bind_step (rd E.markEq) ?_
    refine bind_step (rd E.maxMoveEq) ?_
    refine bind_step (guard (by simp only [hM, hQ, hP, gt_iff_lt, Bool.and_self])) (bind_step (rd rfl) ?_)
    rw [E.nAllowedEq]
    refine bind_step (guard (by simp only [h1, h2, ge_iff_le, Bool.and_self])) (bind_step E.findSlot ?_)
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.mSlotLt))) ?_
    refine bind_step E.lpOwn (bind_step (guard rfl) ?_)
    refine bind_step E.lpLen (bind_step (guard (by simp)) ?_)
    refine bind_step (rd E.lpMagic) (bind_step (guard (by simp)) ?_)
    refine bind_step E.lpDex (bind_step (guard rfl) ?_)
    refine bind_step E.lpCtx (bind_step (guard rfl) ?_)
    exact bind_step E.lpKey (bind_step (guard rfl) hBody)
  have hDisp : OracleAmmMatcher.dispatch ammInput s = .ok () t := by
    unfold OracleAmmMatcher.dispatch
    refine bind_step E.parseIx (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr E.ix0Len))) ?_)
    refine bind_step (a := 2) (rd (by simpa only [u64_add_0] using E.opEq)) ?_
    simp only [show ((2 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact hHandle
  exact ⟨hHandle, hDisp, (entry_ok_iff .oracle_amm_matcher).mpr hDisp⟩

end Percolator.Verify.AbstractOp23LpGrowAmmEntry

#print axioms Percolator.Verify.AbstractOp23LpGrowAmmEntry.OracleAmmEntryPre.entrypoint_of_body
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowAmmEntry."
