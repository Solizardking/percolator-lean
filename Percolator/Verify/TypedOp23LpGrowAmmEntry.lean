import Percolator.OracleAmmMatcher
import Percolator.Verify.TypedEntrypointDispatch

/-!
Full `OracleAmmMatcher.entrypoint` → `OracleAmmMatcher.dispatch` → `handleOracleAmmQuote`
validation bridge (`OracleAmmEntryPre` and `OracleAmmEntryPre.entrypoint_of_body`):
threads EVERY entrypoint check (`parseIxOnly`, `op = 2`, `parseStrict3`, `ctx` writable / owner /
size / magic, `k = 1`, `mode ∈ {0, 1, 4}`, `maxQty > 0`, `mark > 0`, `allowedMarkets` allowlist
lookup `findAmmMarketSlotLoop`, and `lpPfl` owner / size / magic / dex / matcherCtx / key binding)
directly into `oracleAmmQuoteBody` (Issue #157 Astra P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowAmmEntry

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator Percolator.OracleAmmMatcher
open Percolator.Verify.TypedEntrypointDispatch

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

private theorem req_step {c : Bool} {e : UInt64} {s : SvmState} {k : Unit → SolanaM Unit} {t : SvmState}
    (hc : c = true) (hk : k () s = .ok () t) :
    (SolanaM.require c e >>= k) s = .ok () t := by
  simp only [SolanaM.require, hc, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure]
  exact hk

private theorem loadU8_step {p off : Ptr} {s : SvmState} {v : UInt8} {k : UInt8 → SolanaM Unit} {t : SvmState}
    (hv : s.readU8 (p + off) = v) (hk : k v s = .ok () t) :
    (loadU8 p off >>= k) s = .ok () t := by
  simp only [loadU8, rawLoadU8, Bind.bind, SolanaM.bind, hv]
  exact hk

private theorem loadU32_step {p off : Ptr} {s : SvmState} {v : UInt32} {k : UInt32 → SolanaM Unit} {t : SvmState}
    (hv : s.readU32 (p + off) = v) (hk : k v s = .ok () t) :
    (loadU32 p off >>= k) s = .ok () t := by
  simp only [loadU32, rawLoadU32, Bind.bind, SolanaM.bind, hv]
  exact hk

private theorem loadU64_step {p off : Ptr} {s : SvmState} {v : UInt64} {k : UInt64 → SolanaM Unit} {t : SvmState}
    (hv : s.readU64 (p + off) = v) (hk : k v s = .ok () t) :
    (loadU64 p off >>= k) s = .ok () t := by
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, hv]
  exact hk

private theorem bind_ok_step {α : Type} {m : SolanaM α} {k : α → SolanaM Unit} {s s1 t : SvmState} {v : α}
    (hm : m s = .ok v s1) (hk : k v s1 = .ok () t) : (m >>= k) s = .ok () t := by
  simp only [Bind.bind, SolanaM.bind, hm]
  exact hk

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
  have hLen80 : decide (80 ≤ ix.len) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr E.ixLen)
  have hParams : ((mode == 0 || mode == 1 || mode == 4) && decide (0 < maxQty) && decide (0 < mark)) = true := by
    have hM : (mode == 0 || mode == 1 || mode == 4) = true := by
      rcases E.modeValid with rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
    have hQ : decide (0 < maxQty) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.maxQtyPos)
    have hP : decide (0 < mark) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.markPos)
    simp only [hM, hQ, hP, Bool.and_self]
  have hAllB : (decide (1 ≤ nAllowed) && decide (nAllowed ≤ MAX_LEGS)) = true := by
    have h1 : decide (1 ≤ nAllowed) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr E.nAllowedLo)
    have h2 : decide (nAllowed ≤ MAX_LEGS) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr E.nAllowedHi)
    simp only [h1, h2, Bool.and_self]
  have hLtB : decide (mSlot < nAllowed) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr E.mSlotLt)
  have hHandle : handleOracleAmmQuote ammInput s = .ok () t := by
    unfold handleOracleAmmQuote
    refine bind_ok_step E.parse3 ?_
    refine req_step hLen80 ?_
    refine bind_ok_step E.ctxWr (req_step rfl ?_)
    refine bind_ok_step E.ctxOwn (req_step rfl ?_)
    refine bind_ok_step E.ctxLen (req_step (by simp) ?_)
    refine loadU32_step E.ctxMagic (req_step (by simp) ?_)
    refine loadU8_step (v := s.readU8 (ix.ptr + 1)) rfl ?_
    refine req_step (by simp [E.kOne]) ?_
    refine loadU64_step E.reqSeqEq ?_
    refine loadU8_step E.modeEq ?_
    refine loadU8_step E.sideEq ?_
    refine loadU8_step E.rampEq ?_
    refine loadU64_step E.midEq ?_
    refine loadU64_step E.maxQtyEq ?_
    refine loadU64_step E.markEq ?_
    refine loadU64_step E.maxMoveEq ?_
    refine req_step hParams ?_
    refine loadU8_step (v := s.readU8 (AccountView.dataPtr ctx + AmmOff.allowedCount)) rfl ?_
    rw [E.nAllowedEq]
    refine req_step hAllB ?_
    refine bind_ok_step E.findSlot ?_
    refine req_step hLtB ?_
    refine bind_ok_step E.lpOwn (req_step rfl ?_)
    refine bind_ok_step E.lpLen (req_step (by simp) ?_)
    refine loadU32_step E.lpMagic (req_step (by simp) ?_)
    refine bind_ok_step E.lpDex (req_step rfl ?_)
    refine bind_ok_step E.lpCtx (req_step rfl ?_)
    refine bind_ok_step E.lpKey (req_step rfl ?_)
    exact hBody
  have hDisp : OracleAmmMatcher.dispatch ammInput s = .ok () t := by
    unfold OracleAmmMatcher.dispatch
    refine bind_ok_step E.parseIx ?_
    refine req_step (decide_eq_true (UInt64.le_iff_toNat_le.mpr E.ix0Len)) ?_
    refine loadU8_step (v := 2) (by simpa only [u64_add_0] using E.opEq) ?_
    simp only [show ((2 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact hHandle
  exact ⟨hHandle, hDisp, (entry_ok_iff .oracle_amm_matcher).mpr hDisp⟩

end Percolator.Verify.TypedOp23LpGrowAmmEntry

#print axioms Percolator.Verify.TypedOp23LpGrowAmmEntry.OracleAmmEntryPre.entrypoint_of_body
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowAmmEntry."
