import Percolator.OracleAmmMatcher
import Percolator.Verify.TypedVaultLpOracleAmmFront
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

namespace Percolator.Verify.TypedVaultLpOracleAmmHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedVaultLpDeferredCpi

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

private theorem isProgInv_ne_spl {ammProg : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    (hNe : ammProg ≠ splTokenProgId) (hSpl : isSplTokenV1Inv mem inv) :
    ¬ isProgInv ammProg mem inv := by
  intro hP
  apply hNe
  rcases ammProg with ⟨w0, w1, w2, w3⟩
  unfold isProgInv at hP
  unfold isSplTokenV1Inv at hSpl
  unfold splTokenProgId
  have e0 : w0 = CPI.TOKEN_PROG_W0 := hP.1.symm.trans hSpl.1
  have e1 : w1 = CPI.TOKEN_PROG_W1 := hP.2.1.symm.trans hSpl.2.1
  have e2 : w2 = CPI.TOKEN_PROG_W2 := hP.2.2.1.symm.trans hSpl.2.2.1
  have e3 : w3 = CPI.TOKEN_PROG_W3 := hP.2.2.2.symm.trans hSpl.2.2.2
  subst e0 e1 e2 e3
  rfl

private theorem u64_or_eq_zero {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  have hB : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
  have hAnd := BitVec.or_eq_zero_iff.mp hB
  exact ⟨UInt64.toBitVec_inj.mp hAnd.1, UInt64.toBitVec_inj.mp hAnd.2⟩

private theorem isProgInv_ne_sys {ammProg : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    (hNe : ammProg ≠ systemProgId) (hSys : isSystemProgInv mem inv) :
    ¬ isProgInv ammProg mem inv := by
  intro hP
  apply hNe
  rcases ammProg with ⟨w0, w1, w2, w3⟩
  unfold isProgInv at hP
  unfold isSystemProgInv memIsZero32 at hSys
  simp only [beq_iff_eq, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2] at hSys
  obtain ⟨h012, e3⟩ := u64_or_eq_zero hSys
  obtain ⟨h01, e2⟩ := u64_or_eq_zero h012
  obtain ⟨e0, e1⟩ := u64_or_eq_zero h01
  subst e0 e1 e2 e3
  rfl

private theorem memReadU64_eq_of_bytes {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have b0 := h 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at b0
  have r32 (off : Nat) (ho : off + 4 ≤ 8) :
      memReadU32 m1 (p + UInt64.ofNat off) = memReadU32 m2 (p + UInt64.ofNat off) := by
    have step (j : Nat) (hj : j < 4) :
        m1 (p + UInt64.ofNat off + UInt64.ofNat j) = m2 (p + UInt64.ofNat off + UInt64.ofNat j) := by
      rw [u64_add_assoc, ← UInt64.ofNat_add]
      exact h (off + j) (by omega)
    unfold memReadU32
    have s0 := step 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at s0
    rw [s0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, step 1 (by decide),
      show (2 : UInt64) = UInt64.ofNat 2 from rfl, step 2 (by decide),
      show (3 : UInt64) = UInt64.ofNat 3 from rfl, step 3 (by decide)]
  unfold memReadU64
  have r0 := r32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at r0
  rw [r0, show (4 : UInt64) = UInt64.ofNat 4 from rfl, r32 4 (by decide)]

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
      hSplOrSys.elim (isProgInv_ne_spl hNeSpl) (isProgInv_ne_sys hNeSys)
    unfold oracleAmmCpiHandler
    rw [(isProgInvBool_eq_false_iff ammProg mem inv).mpr hNot]
    rfl
  · intro mem mem' inv hNotSpl hNotSys hNotCore hOk
    unfold oracleAmmCpiHandler at hOk
    cases hTarget : isProgInvBool ammProg mem inv with
    | false =>
      rw [hTarget] at hOk
      exact hDef.2 mem mem' inv hNotSpl hNotSys hNotCore hOk
    | true =>
      simp only [hTarget, ↓reduceIte] at hOk
      cases hM : marshalCpiCalleeState ammProg mem inv with
      | none =>
        rw [hM] at hOk
        exact absurd (Prod.mk.inj hOk).1 (by decide)
      | some cs0 =>
        rw [hM] at hOk
        dsimp only at hOk
        cases hQ : handleOracleAmmQuote ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } with
        | err e _ =>
          rw [hQ] at hOk
          have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hOk).1
          split at hE0
          · exact absurd hE0 (by decide)
          · rename_i hNe
            exact absurd (beq_iff_eq.mpr hE0) hNe
        | ok u t =>
          cases u
          rw [hQ] at hOk
          have hMemEq : mem' = fun x =>
              if oracleAmmWriteAllowed mem inv x then commitCpiCalleeWritable mem inv t x else mem x :=
            (Prod.mk.inj hOk).2.symm
          subst hMemEq
          have hUnch {x : Ptr}
              (hOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
                memEq32 mem info.ownerPtr inv.progKeyPtr = true →
                ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) :
              (if oracleAmmWriteAllowed mem inv x then commitCpiCalleeWritable mem inv t x else mem x) =
                mem x := by
            have hFalse : oracleAmmWriteAllowed mem inv x = false := by
              unfold oracleAmmWriteAllowed
              rw [List.any_eq_false]
              intro info hIn
              simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
              intro hWO
              exact hOut info hIn hWO.1 hWO.2
            rw [hFalse]
            rfl
          refine ⟨fun x hND _ _ _ => hUnch hND, ?_, ?_⟩
          · intro info _ _ _ hDisj _ _
            have hEq := memReadU64_eq_of_bytes
              (m1 := fun x => if oracleAmmWriteAllowed mem inv x then
                commitCpiCalleeWritable mem inv t x else mem x)
              (m2 := mem) (p := info.lamportsPtr) (fun k hk =>
              hUnch (fun info' hIn' hW' hO' => (hDisj info' hIn' hW' hO' k hk).1))
            rw [hEq]
            exact Nat.le_refl _
          · intro hAccLo x hxLt _
            exact hUnch (fun info hIn _ _ hInSp => by
              have hLo := (hAccLo info hIn).2.1
              unfold inSpanNat at hInSp
              omega)

/-- `validateMatcherHeader` is pure (modifies zero state). -/
theorem validateMatcherHeader_pure {mcData reqSeq : UInt64} {s t : SvmState}
    (h : validateMatcherHeader mcData reqSeq s = .ok () t) : t = s := by
  unfold validateMatcherHeader at h
  svm_symexec h
  exact hpost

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
    rcases hBad with hStk | hW
    · omega
    · have hSp6 : s₆.stackSp = freshCtx := by
        rw [hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
        rfl
      rcases hW with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      all_goals
        have hLt := wspan_lt_hi (by
          rw [hSp6] at halloc_1
          simp only [UInt64.reduceToNat] at *
          have := halloc
          have := halloc_1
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

end Percolator.Verify.TypedVaultLpOracleAmmHandler

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmHandler."
