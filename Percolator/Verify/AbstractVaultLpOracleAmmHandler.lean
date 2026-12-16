import Percolator.OracleAmmMatcher
import Percolator.Verify.AbstractVaultLpOracleAmmFront
import LeanSVM.Verify.CalleeLink

/-!
Agave-compliant marshaling CPI handler `oracleAmmCpiHandler` for compiled
`OracleAmmMatcher.handleOracleAmmQuote` (Issues #131, #150, Astra 6.3 P0 fix).

Dispatches on `isProgInvBool ammProg mem inv`:
- When `inv` targets `ammProg`, marshals `[ctx, feedAcc, lpPfl]` and the 80-byte request buffer via
  Agave's `marshalCpiCalleeState`, executes compiled `handleOracleAmmQuote ACC_MEM_LO` at `(slot, ts)`,
  and commits ONLY authorized `ammProg`-owned data writes via `commitCpiCalleeWritable` +
  `oracleAmmWriteAllowed`.
- When `inv` targets any other program (SPL Token, System, etc.), delegates verbatim to
  `defaultCpiHandler`.

Proves `oracleAmmCpiHandler_satisfies_cpiPolicyAgave` unconditionally for any `ammProg` distinct
from `splTokenProgId` and `systemProgId`!
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpOracleAmmHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractVaultLpDeferredCpi

/-- Authorized owned-data write filter for Agave CPI compliance. -/
def oracleAmmWriteAllowed (mem : Ptr → UInt8) (inv : CpiInvocation) (x : Ptr) : Bool :=
  inv.infos.any (fun info =>
    cpiMetaAllowsWrite mem inv info &&
    memEq32 mem info.ownerPtr inv.progKeyPtr &&
    decide (inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x))

/-- Agave-compliant marshaling CPI handler for `OracleAmmMatcher`: marshals the callee buffer via
`marshalCpiCalleeState`, runs compiled `handleOracleAmmQuote ACC_MEM_LO` at `(slot, ts)`, commits
authorized owned-data writes via `commitCpiCalleeWritable`, and delegates all other targets to
`defaultCpiHandler`. -/
def oracleAmmCpiHandler (ammProg : Pubkey) (slot ts : UInt64)
    (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  if isProgInvBool ammProg mem inv then
    match marshalCpiCalleeState ammProg mem inv with
    | none => (1, mem)
    | some cs0 =>
      match handleOracleAmmQuote ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } with
      | .ok () cs' =>
        let raw := commitCpiCalleeWritable mem inv cs'
        (0, fun x => if oracleAmmWriteAllowed mem inv x then raw x else mem x)
      | .err e _ => (if e == 0 then 1 else e, mem)
  else
    defaultCpiHandler mem inv

/-- `oracleAmmCpiHandler` unconditionally satisfies `CpiPolicyAgave coreProgId` whenever
`ammProg ≠ splTokenProgId` and `ammProg ≠ systemProgId` (zero assumed CPI policy!). -/
theorem oracleAmmCpiHandler_satisfies_cpiPolicyAgave
    (coreProgId ammProg : Pubkey) (slot ts : UInt64)
    (hNeSpl : ammProg ≠ splTokenProgId) (hNeSys : ammProg ≠ systemProgId) :
    CpiPolicyAgave coreProgId (oracleAmmCpiHandler ammProg slot ts) := by
  have hDef := defaultCpiHandler_satisfies_cpiPolicyAgave coreProgId
  refine ⟨?_, ?_⟩
  · intro mem inv hSplOrSys
    have hNot : ¬ isProgInv ammProg mem inv :=
      hSplOrSys.elim (fun h hP => isProgInv_not_spl_of_ne hNeSpl hP h)
        (fun h hP => isProgInv_not_sys_of_ne hNeSys hP h)
    unfold oracleAmmCpiHandler
    rw [(isProgInvBool_eq_false_iff ammProg mem inv).mpr hNot]
    rfl
  · intro mem mem' inv hNotSpl hNotSys hNotCore hOk
    unfold oracleAmmCpiHandler at hOk
    split at hOk
    · have hUnch {x : Ptr} {raw : Ptr → UInt8}
          (hOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
            memEq32 mem info.ownerPtr inv.progKeyPtr = true →
            ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) :
          (if oracleAmmWriteAllowed mem inv x then raw x else mem x) = mem x := by
        have hFalse : oracleAmmWriteAllowed mem inv x = false := List.any_eq_false.mpr fun info hIn => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          exact fun hWO => hOut info hIn hWO.1 hWO.2
        rw [hFalse]
        rfl
      split at hOk
      · exact absurd (Prod.mk.inj hOk).1 (by decide)
      · split at hOk
        · cases hOk
          refine ⟨fun x hND _ _ _ => hUnch hND, ?_, ?_⟩
          · intro info _ _ _ hDisj _ _
            exact Nat.le_of_eq (congrArg UInt64.toNat (CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk =>
              (hUnch fun info' hIn' hW' hO' => (hDisj info' hIn' hW' hO' k hk).1).symm))
          · intro hAccLo x hxLt _
            exact hUnch (fun info hIn _ _ hInSp => by
              have hLo := (hAccLo info hIn).2.1
              unfold inSpanNat at hInSp
              omega)
        · have hE0 := (Prod.mk.inj hOk).1
          split at hE0
          · exact absurd hE0 (by decide)
          · rename_i hNe
            exact absurd (beq_iff_eq.mpr hE0) hNe
    · exact hDef.2 mem mem' inv hNotSpl hNotSys hNotCore hOk

/-- `validateMatcherHeader` is pure (modifies zero state). -/
theorem validateMatcherHeader_pure {mcData reqSeq : UInt64} {s t : SvmState}
    (h : validateMatcherHeader mcData reqSeq s = .ok () t) : t = s :=
  (AbstractTradeAndLiqSpecs.matcherHeader_valid h).2.2.2

/-- `matcherBackSetup` preserves all memory at or above `STACK_MEM_HI` and writes `f.mcData` to
`f.ctxBuf + 16` and `f.k` to `f.ctxBuf + 24`. -/
theorem matcherBackSetup_above_stack_mem {f : MatcherFront} {s t : SvmState}
    (room : 80 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hRun : matcherBackSetup f s = .ok () t) :
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    t.readU64 (f.ctxBuf + 16) = f.mcData ∧ t.readU64 (f.ctxBuf + 24) = f.k := by
  have hRm : StackRoom s 80 := ⟨room, hi⟩
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold matcherBackSetup at hRun
  svm_symexec hRun
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · apply hframe.mem x
    intro hBad
    have hSp6 : s₆.stackSp = freshCtx := by
      rw [hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [hSp6] at halloc_1
    rcases hBad with hStk | ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · omega
    all_goals
      have hLt := wspan_lt_hi (by
        simp only [UInt64.reduceToNat] at *
        omega) h
      omega
  · svm_pres_close
  · svm_pres_close

/-- Lift byte-wise 32-byte response equality to `readU32`. -/
theorem resp32_readU32 {dCore dQuote : Ptr} {sC tM : SvmState}
    (h : ∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCore + off) = tM.readU8 (dQuote + off))
    (off : UInt64) (hOff : off.toNat + 4 ≤ 32) :
    sC.readU32 (dCore + off) = tM.readU32 (dQuote + off) := by
  have byte (i : UInt64) (hi : i.toNat < 4) : sC.mem (dCore + off + i) = tM.mem (dQuote + off + i) := by
    have hSum : (off + i).toNat < 32 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    simpa only [SvmState.readU8, u64_add_assoc] using h (off + i) hSum
  have h0 := byte 0 (by decide)
  simp only [u64_add_0] at h0
  simp only [SvmState.readU32, h0, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

/-- Lift byte-wise 32-byte response equality to `readU64`. -/
theorem resp32_readU64 {dCore dQuote : Ptr} {sC tM : SvmState}
    (h : ∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCore + off) = tM.readU8 (dQuote + off))
    (off : UInt64) (hOff : off.toNat + 8 ≤ 32) :
    sC.readU64 (dCore + off) = tM.readU64 (dQuote + off) := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hLo := resp32_readU32 h off (by omega)
  have hHi := resp32_readU32 h (off + 4) (by
    rw [u64_add_toNat_noWrap (by omega), h4]
    omega)
  unfold SvmState.readU64
  rw [hLo, u64_add_assoc, u64_add_assoc, hHi]

#print axioms oracleAmmCpiHandler_satisfies_cpiPolicyAgave
#print axioms validateMatcherHeader_pure
#print axioms matcherBackSetup_above_stack_mem
#print axioms resp32_readU32
#print axioms resp32_readU64

end Percolator.Verify.AbstractVaultLpOracleAmmHandler

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpOracleAmmHandler."
