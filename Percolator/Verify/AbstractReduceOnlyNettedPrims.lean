import Percolator.Verify.AbstractReduceOnlyOffMark

/-! No-ADL `legCloseCapU64` and netted sub-argument stack writes. -/

namespace Percolator.Verify.AbstractReduceOnlyNettedPrims

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm
open Percolator.Verify.AbstractReduceOnlyTradeBase AbstractReduceOnlyTradeGates AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlyOffMark

theorem legCloseCapU64_side_ok {oi raw rLeg : UInt64} {s : SvmState}
    (hNoAdl : oi = raw) (hMkt : rLeg ≤ oi) (hPos : 0 < rLeg.toNat) :
    (if (oi == 0 || raw == 0) = true then SolanaM.pure 0
     else if (oi == raw) = true then SolanaM.pure (if rLeg < oi then rLeg else oi)
     else do
       let q ← LeanSVM.Math.mulDiv64 rLeg oi raw
       SolanaM.pure (if q < oi then q else oi)) s = .ok rLeg s := by
  have hle := UInt64.le_iff_toNat_le.mp hMkt
  have h1 : oi ≠ 0 := fun e => by
    rw [e] at hle
    simp at hle
    omega
  have hOiPos : (oi == 0 || raw == 0) = false := by simp [h1, hNoAdl ▸ h1]
  have hCap : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hMkt
  simp [hOiPos, beq_iff_eq.mpr hNoAdl, hCap]
  rfl
theorem legCloseCapU64_noAdl_ok {d m p : Ptr} {slot : UInt64} (hi : slot.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slot) D M H L)
    (targetSide : UInt8) (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hFind : findLegLoop p M.marketId 0 s = .ok slot s)
    (hSide : L.side = targetSide) (hRawPos : 0 < L.rawBasis.toNat)
    (hNoAdl : (if targetSide = SIDE_LONG then M.oiLong else M.oiShort) =
      (if targetSide = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hMkt : L.rawBasis ≤ (if targetSide = SIDE_LONG then M.oiLong else M.oiShort)) :
    legCloseCapU64 m p M.marketId targetSide s = .ok L.rawBasis s := by
  have hNotMax : ¬ (slot ≥ MAX_LEGS) := fun h => by
    have hLe := UInt64.le_iff_toNat_le.mp h
    have h8 : MAX_LEGS.toNat = 8 := c_max
    omega
  have hR0 : (L.rawBasis == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
    rw [e] at hRawPos
    simp at hRawPos
  unfold legCloseCapU64
  refine bind_step hFind ?_
  simp only [hNotMax, ↓reduceIte]
  refine bind_step (fieldRun Leg.side c.rl) ?_
  simp only [show (L.side != targetSide) = false from by simp [hSide], Bool.false_eq_true, ↓reduceIte]
  refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
  simp only [hR0, Bool.false_eq_true, ↓reduceIte]
  rcases hTarget with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hNoAdl hMkt ⊢
    exact bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.rawBasisLong c.rm)
      (legCloseCapU64_side_ok hNoAdl hMkt hRawPos))
  · have hNeEq : ¬ (SIDE_SHORT = SIDE_LONG) := by decide
    simp only [hNeEq, ↓reduceIte] at hNoAdl hMkt
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (fieldRun Market.oiShort c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm)
      (legCloseCapU64_side_ok hNoAdl hMkt hRawPos))
theorem stack_writeU64_memStackOr {s : SvmState} {addr v : UInt64}
    (hNw : addr.toNat + 8 ≤ 2 ^ 64) (hHi : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU64 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU64_outside_span s addr x v hNw fun hIn => Nat.not_le_of_lt (Nat.lt_of_lt_of_le hIn.2 hHi) hgt
theorem stack_writeU8_memStackOr {s : SvmState} {addr : UInt64} {v : UInt8}
    (hHi : addr.toNat < STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU8 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU8_ne s addr x v fun e => Nat.not_le_of_lt hHi (e ▸ hgt)
theorem write_subArgs_ok (s1 : SvmState) (subArgs mktKey qty execPrice freshCtx : UInt64)
    (allowWide : UInt8) (b : Nat) (hb : subArgs.toNat + 40 ≤ b)
    (hNw : subArgs.toNat + 40 ≤ 2 ^ 64) (hHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    ∃ t2 t3 t4 t5 t6 t7 : SvmState,
      TradeArgs.set_mktKey subArgs mktKey s1 = .ok () t2 ∧
      TradeArgs.set_execPrice subArgs execPrice t2 = .ok () t3 ∧
      TradeArgs.set_freshCtx subArgs freshCtx t3 = .ok () t4 ∧
      TradeArgs.set_mode subArgs 1 t4 = .ok () t5 ∧
      TradeArgs.set_allowWideClose subArgs allowWide t5 = .ok () t6 ∧
      TradeArgs.set_qty subArgs qty t6 = .ok () t7 ∧
      MemStackOr s1 t7 (fun _ => False) ∧
      HandlerAuto.MemBelowBoundOr b s1 t7 (fun _ => False) ∧
      t7.stackSp = s1.stackSp ∧ t7.slot = s1.slot ∧
      t7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      t7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
      t7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
      t7.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
      t7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      t7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  let s2 := s1.writeU64 (subArgs + 0) mktKey
  let s3 := s2.writeU64 (subArgs + 24) execPrice
  let s4 := s3.writeU64 (subArgs + 32) freshCtx
  let s5 := s4.writeU8 (subArgs + 8) 1
  let s6 := s5.writeU8 (subArgs + 9) allowWide
  let s7 := s6.writeU64 (subArgs + 16) qty
  have w64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) {st : SvmState} (v : UInt64) :
      MemStackOr st (st.writeU64 (subArgs + c) v) (fun _ => False) := by
    have ha : (subArgs + c).toNat = subArgs.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact stack_writeU64_memStackOr (by
      rw [ha]
      omega) (by
      rw [ha]
      omega)
  have w8 (c : UInt64) (hc : c.toNat < 40) {st : SvmState} (v : UInt8) :
      MemStackOr st (st.writeU8 (subArgs + c) v) (fun _ => False) := by
    have ha : (subArgs + c).toNat = subArgs.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact stack_writeU8_memStackOr (by
      rw [ha]
      omega)
  have b64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) {st : SvmState} (v : UInt64) :=
    below_writeU64_at (s := st) (a := subArgs) (c := c) (v := v) (b := b) hc hb hNw
  have b8 (c : UInt64) (hc : c.toNat < 40) {st : SvmState} (v : UInt8) :=
    below_writeU8_at (s := st) (a := subArgs) (c := c) (v := v) (b := b) hc hb hNw
  refine ⟨s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl,
    (((((w64 0 (by decide) mktKey).trans_same (w64 24 (by decide) execPrice)).trans_same
      (w64 32 (by decide) freshCtx)).trans_same (w8 8 (by decide) 1)).trans_same
      (w8 9 (by decide) allowWide)).trans_same (w64 16 (by decide) qty),
    (((((b64 0 (by decide) mktKey).trans_same (b64 24 (by decide) execPrice)).trans_same
      (b64 32 (by decide) freshCtx)).trans_same (b8 8 (by decide) 1)).trans_same
      (b8 9 (by decide) allowWide)).trans_same (b64 16 (by decide) qty),
    rfl, rfl, by svm_raw_read, by svm_raw_read, by svm_raw_read,
    by svm_raw_read, by svm_raw_read, by svm_raw_read⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyNettedPrims."

end Percolator.Verify.AbstractReduceOnlyNettedPrims
