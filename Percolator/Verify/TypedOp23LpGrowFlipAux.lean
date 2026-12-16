import Percolator.Verify.TypedOp23LpGrowNetAux
import Percolator.Verify.TypedOp23SettledCoreSpMeta

/-! Shared stack-buffer and post-Step-1 helpers for Case C (`tradeNettedCore` `mode = 4` LP Flip). -/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFlipAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1HelpersB (findLegLoop_miss)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledStep Percolator.Verify.TypedOp23LpGrowNetAux

/-- Write `(mktKey, execPrice, freshCtx, mode = 1, allowWide, cBoth)` into stack `subArgs`. -/
theorem writeSubArgs_mode1_ok {s : SvmState} {subArgs mktKey execPrice freshCtx cBoth : UInt64}
    {allowWide : UInt8} {bound : Nat} (hFit : subArgs.toNat + 40 ≤ bound)
    (hHi : bound ≤ STACK_MEM_HI.toNat) :
    ∃ s2 s3 s4 s5 s6 s7 : SvmState,
      TradeArgs.set_mktKey subArgs mktKey s = .ok () s2 ∧
      TradeArgs.set_execPrice subArgs execPrice s2 = .ok () s3 ∧
      TradeArgs.set_freshCtx subArgs freshCtx s3 = .ok () s4 ∧
      TradeArgs.set_mode subArgs 1 s4 = .ok () s5 ∧
      TradeArgs.set_allowWideClose subArgs allowWide s5 = .ok () s6 ∧
      TradeArgs.set_qty subArgs cBoth s6 = .ok () s7 ∧
      MemStackOr s s7 (fun _ => False) ∧
      MemBelowBoundOr bound s s7 (fun _ => False) ∧
      s7.stackSp = s.stackSp ∧ s7.slot = s.slot ∧
      s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      s7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
      s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
      s7.readU64 (subArgs + TradeArgs.qtyOff) = cBoth ∧
      s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  have hNw : subArgs.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans hFit hHi) (by decide)
  obtain ⟨s2, s3, s4, h1, h2, h3, _, hB14, hSp4, hSl4, hMk4, hPx4, hFc4⟩ :=
    writeSubArgs_hdr_ok (s := s) (subArgs := subArgs) (mktKey := mktKey) (execPrice := execPrice)
      (freshCtx := freshCtx) hFit hHi
  let s5 := s4.writeU8 (subArgs + 8) 1
  let s6 := s5.writeU8 (subArgs + 9) allowWide
  let s7 := s6.writeU64 (subArgs + 16) cBoth
  have hB : MemBelowBoundOr bound s s7 (fun _ => False) :=
    ((hB14.trans_same (below_writeU8_at (s := s4) (c := 8) (by decide) hFit hNw)).trans_same
      (below_writeU8_at (s := s5) (c := 9) (by decide) hFit hNw)).trans_same
      (below_writeU64_at (s := s6) (c := 16) (by decide) hFit hNw)
  have hOk64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) : subArgs.toNat + c.toNat + 8 ≤ 2 ^ 64 := by omega
  have hOk8 (c : UInt64) (hc : c.toNat + 1 ≤ 40) : subArgs.toNat + c.toNat + 1 ≤ 2 ^ 64 := by omega
  refine ⟨s2, s3, s4, s5, s6, s7, h1, h2, h3, rfl, rfl, rfl,
    fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hHi)) Or.inr),
    hB, hSp4, hSl4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s7.readU64 (subArgs + 0) = mktKey
    rw [readU64_writeU64_field_disj _ subArgs 0 16 cBoth (by decide) (hOk64 0 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 0 9 allowWide (by decide) (hOk64 0 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 0 8 1 (by decide) (hOk64 0 (by decide)) (hOk8 8 (by decide))]
    exact hMk4
  · change s7.readU8 (subArgs + 8) = 1
    rw [readU8_writeU64_field_disj _ subArgs 8 16 cBoth (by decide) (hOk8 8 (by decide)) (hOk64 16 (by decide))]
    have hNe89 : subArgs + 8 ≠ subArgs + 9 := fun e => by
      have h1 := congrArg UInt64.toNat e
      rw [u64_add_toNat_noWrap (by
            have : (8 : UInt64).toNat = 8 := rfl
            omega),
          u64_add_toNat_noWrap (by
            have : (9 : UInt64).toNat = 9 := rfl
            omega)] at h1
      have : (8 : UInt64).toNat = 8 := rfl
      have : (9 : UInt64).toNat = 9 := rfl
      omega
    exact (mem_writeU8_ne s5 (subArgs + 9) (subArgs + 8) allowWide hNe89).trans (mem_writeU8_same _ _ _)
  · change s7.readU8 (subArgs + 9) = allowWide
    rw [readU8_writeU64_field_disj _ subArgs 9 16 cBoth (by decide) (hOk8 9 (by decide)) (hOk64 16 (by decide))]
    exact mem_writeU8_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · change s7.readU64 (subArgs + 24) = execPrice
    rw [readU64_writeU64_field_disj _ subArgs 24 16 cBoth (by decide) (hOk64 24 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 24 9 allowWide (by decide) (hOk64 24 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 24 8 1 (by decide) (hOk64 24 (by decide)) (hOk8 8 (by decide))]
    exact hPx4
  · change s7.readU64 (subArgs + 32) = freshCtx
    rw [readU64_writeU64_field_disj _ subArgs 32 16 cBoth (by decide) (hOk64 32 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 32 9 allowWide (by decide) (hOk64 32 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 32 8 1 (by decide) (hOk64 32 (by decide)) (hOk8 8 (by decide))]
    exact hFc4

/-- Any word in stack-allocated `subArgs` is preserved across Step 1 (`Below _ _ (QuadWall ...)`). -/
theorem subArgs_read_after_quad {d m pL pS subArgs off : Ptr} (qf : QuadFrame d m pL pS)
    {s7 sMid : SvmState} {bound : Nat} (hSp7 : s7.stackSp = subArgs)
    (hFit : subArgs.toNat + 40 ≤ bound) (hHi : bound ≤ STACK_MEM_HI.toNat)
    (hB : Below s7 sMid (QuadWall d m pL pS)) (hoff : off.toNat + 8 ≤ 40) :
    sMid.readU64 (subArgs + off) = s7.readU64 (subArgs + off) := by
  have hNw : subArgs.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    have := Nat.le_trans (Nat.le_trans hFit hHi) (by decide : STACK_MEM_HI.toNat ≤ 2 ^ 64)
    omega
  have ha : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_mem_agree (by omega) fun x hx => hB.1 x fun h => by
    rcases h with hlt | hw
    · rw [hSp7] at hlt
      exact absurd hlt (Nat.not_lt_of_le (by
        have := hx.1
        omega))
    · have hGt : STACK_MEM_HI.toNat ≤ x.toNat := by
        rcases hw with hd | hm | hl | hs
        · exact Nat.le_trans qf.pfL.vd.1 hd.1
        · exact Nat.le_trans qf.pfL.vm.1 hm.1
        · exact Nat.le_trans qf.pfL.vp.1 hl.1
        · exact Nat.le_trans qf.pfS.vp.1 hs.1
      have := hx.2
      omega

/-- After Step 1 closes LP's opposite leg at `cBoth = sideCapVal`, `legCloseCapU64` on LP's old side
    returns `0` (either freed slot → miss, or flat slot → `SIDE_FLAT ≠ oppSide`). -/
theorem flip_lp_closed_zero_cap {m pLp : Ptr} {mid slotLp : UInt64} {oppSide : UInt8}
    {sMid : SvmState} (hiLp : slotLp.toNat < 8) (hOppNe : SIDE_FLAT ≠ oppSide)
    (hNoOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotLp →
      (Leg.read sMid (legPtrAt pLp j)).active = 0 ∨ (Leg.read sMid (legPtrAt pLp j)).marketId ≠ mid)
    (hHitOrFree : ((Leg.read sMid (legPtrAt pLp slotLp)).active = 0) ∨
      (findLegLoop pLp mid 0 sMid = .ok slotLp sMid ∧
        (Leg.read sMid (legPtrAt pLp slotLp)).side = SIDE_FLAT)) :
    legCloseCapU64 m pLp mid oppSide sMid = .ok 0 sMid := by
  rcases hHitOrFree with hZero | ⟨hFind, hFlat⟩
  · exact legCloseCapU64_zero_of_miss (findLegLoop_miss pLp mid 0 sMid fun j _ hj => by
      by_cases hEq : j = slotLp
      · subst hEq
        exact Or.inl hZero
      · exact hNoOther j hj hEq)
  · exact legCloseCapU64_zero_of_ne_side hFind hiLp (hFlat ▸ hOppNe)

/-- If Step 1 kept LP's slot active (with `posPnl > 0`), `findLegLoop` still hits `slotLp` at `sMid`
    because all slots `< slotLp` were preserved by Step 1. -/
theorem findLegLoop_preserve_hit {p : Ptr} {mid slot : UInt64} {s sMid : SvmState}
    (hi : slot.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      Leg.read sMid (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hPrev : ∀ j : UInt64, j.toNat < slot.toNat →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid)
    (hAct : (Leg.read sMid (legPtrAt p slot)).active ≠ 0)
    (hMid : (Leg.read sMid (legPtrAt p slot)).marketId = mid) :
    findLegLoop p mid 0 sMid = .ok slot sMid := by
  have go : ∀ k : Nat, k ≤ slot.toNat →
      findLegLoop p mid (UInt64.ofNat k) sMid = .ok slot sMid := by
    intro k hk
    induction hdiff : slot.toNat - k generalizing k with
    | zero =>
      have hkEq : UInt64.ofNat k = slot := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [hkEq]
      unfold findLegLoop
      rw [dite_eq_right (fun h => by
        have := UInt64.le_iff_toNat_le.mp h
        change 8 ≤ slot.toNat at this
        omega)]
      have hRd : Leg.read sMid (legPtrAt p slot) = Leg.read sMid (legPtrAt p slot) := rfl
      refine bind_step (fieldRun Leg.active hRd) ?_
      simp only [bne_iff_ne.mpr hAct, ↓reduceIte]
      refine bind_step (fieldRun Leg.marketId hRd) ?_
      simp only [beq_iff_eq.mpr hMid, ↓reduceIte]
      rfl
    | succ d ih =>
      have hk8 : (UInt64.ofNat k).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      have hkNe : UInt64.ofNat k ≠ slot := fun e => by
        have := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
        omega
      unfold findLegLoop
      rw [dite_eq_right (fun h => by
        have := UInt64.le_iff_toNat_le.mp h
        change 8 ≤ (UInt64.ofNat k).toNat at this
        omega)]
      have hRd : Leg.read sMid (legPtrAt p (UInt64.ofNat k)) =
          Leg.read sMid (legPtrAt p (UInt64.ofNat k)) := rfl
      refine bind_step (fieldRun Leg.active hRd) ?_
      have hStep := ih (k + 1) (by omega) (by omega)
      have hSucc : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
      rw [← hSucc] at hStep
      have hPr := hPrev (UInt64.ofNat k) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [← hOth (UInt64.ofNat k) hk8 hkNe] at hPr
      rcases hPr with h0 | hm
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hStep
      · by_cases hA : (Leg.read sMid (legPtrAt p (UInt64.ofNat k))).active = 0
        · simp only [hA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact hStep
        · simp only [bne_iff_ne.mpr hA, ↓reduceIte]
          refine bind_step (fieldRun Leg.marketId hRd) ?_
          simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte]
          exact hStep
  exact go 0 (Nat.zero_le _)

theorem step_flip_combine {s sB s1 sMid sR s6 sPost : SvmState} {k1 k2 k3 k4 k5 k6 : Nat}
    (spB : StackStep s sB k1) (h1 : s1.stackSp.toNat = sB.stackSp.toNat - 40)
    (hSpMid : StackStep s1 sMid k2) (hSpR : StackStep sMid sR k3)
    (hSp6 : s6.stackSp = sR.stackSp) (spCore2 : StackStep s6 sPost k4)
    (hk : k1 + 40 + k2 + k3 + k4 ≤ k5) (hk6 : k5 ≤ k6) : StackStep s sPost k6 :=
  have h6n : s6.stackSp.toNat = sR.stackSp.toNat := congrArg UInt64.toNat hSp6
  ⟨by have := spB.1
      have := hSpMid.1
      have := hSpR.1
      have := spCore2.1
      omega,
   by have := spB.2
      have := hSpMid.2
      have := hSpR.2
      have := spCore2.2
      omega⟩

theorem sideRedVal_eq_raw_of_cap (oi raw rLeg : UInt64) :
    sideRedVal oi raw rLeg (sideCapVal oi raw rLeg) = rLeg := by
  simp [sideRedVal]

theorem red_lt_raw_of_lt_cap {oi raw rLeg qty : UInt64} (hoi : 0 < oi.toNat)
    (hadl : oi ≤ raw) (hQtyPos : 0 < qty.toNat) (hLt : qty < sideCapVal oi raw rLeg) :
    sideRedVal oi raw rLeg qty < rLeg := by
  have hNe : qty ≠ sideCapVal oi raw rLeg := UInt64.ne_of_lt hLt
  have hCapLe : (sideCapVal oi raw rLeg).toNat ≤ floorMulDiv rLeg.toNat oi.toNat raw.toNat := by
    unfold sideCapVal
    split
    · rename_i heq
      have hEqN : oi.toNat = raw.toNat := congrArg UInt64.toNat (beq_iff_eq.mp heq)
      have hFl : floorMulDiv rLeg.toNat oi.toNat raw.toNat = rLeg.toNat := by
        unfold floorMulDiv
        rw [hEqN, Nat.mul_div_cancel _ (by omega)]
      rw [hFl]
      split
      · exact Nat.le_refl _
      · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
    · dsimp only
      have hRawPos : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
      have hFlLt : floorMulDiv rLeg.toNat oi.toNat raw.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (floorMulDiv_le_left (UInt64.le_iff_toNat_le.mp hadl) hRawPos) rLeg.toNat_lt
      split
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFlLt]
        exact Nat.le_refl _
      · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›))
          (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFlLt]
            exact Nat.le_refl _)
  have hQtyLt : qty.toNat < floorMulDiv rLeg.toNat oi.toNat raw.toNat :=
    Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hLt) hCapLe
  have hRawPos : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
  have hMul : (qty.toNat + 1) * raw.toNat ≤ rLeg.toNat * oi.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ hQtyLt) (Nat.div_mul_le_self _ _)
  have hRPos : 1 ≤ rLeg.toNat := Classical.byContradiction fun h0 => by
    have hr0 : rLeg.toNat = 0 := by omega
    rw [hr0, Nat.zero_mul] at hMul
    have : 0 < (qty.toNat + 1) * raw.toNat := Nat.mul_pos (by omega) hRawPos
    omega
  have hAdlN := UInt64.le_iff_toNat_le.mp hadl
  have hCeilLt : ceilMulDiv qty.toNat raw.toNat oi.toNat < rLeg.toNat := by
    unfold ceilMulDiv
    have h1 : qty.toNat * raw.toNat + oi.toNat ≤ rLeg.toNat * oi.toNat := by
      have : qty.toNat * raw.toNat + raw.toNat = (qty.toNat + 1) * raw.toNat := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : qty.toNat * raw.toNat + oi.toNat - 1 < rLeg.toNat * oi.toNat := by omega
    exact (Nat.div_lt_iff_lt_mul hoi).mpr h2
  unfold sideRedVal
  simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i heq
    have hEqN : oi.toNat = raw.toNat := congrArg UInt64.toNat (beq_iff_eq.mp heq)
    have hQLtR : qty < rLeg := UInt64.lt_iff_toNat_lt.mpr (by
      have hFl : floorMulDiv rLeg.toNat oi.toNat raw.toNat = rLeg.toNat := by
        unfold floorMulDiv
        rw [hEqN, Nat.mul_div_cancel _ (by omega)]
      omega)
    simp only [hQLtR, ↓reduceIte]
  · have hCPos : 0 < ceilMulDiv qty.toNat raw.toNat oi.toNat := ceilMulDiv_pos hQtyPos hRawPos hoi
    have hCNz : UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) ≠ 0 := fun e => by
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hCeilLt rLeg.toNat_lt)] at this
      change ceilMulDiv qty.toNat raw.toNat oi.toNat = 0 at this
      omega
    have hCLt : UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) < rLeg :=
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hCeilLt rLeg.toNat_lt)]
        exact hCeilLt)
    simp only [beq_eq_false_iff_ne.mpr hCNz, Bool.false_eq_true, ↓reduceIte, hCLt]

end Percolator.Verify.TypedOp23LpGrowFlipAux

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFlipAux."
