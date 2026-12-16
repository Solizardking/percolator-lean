import Percolator.Verify.AbstractOp23LpGrowNetAux
import Percolator.Verify.AbstractOp23SettledCoreSpMeta

/-! Shared stack-buffer and post-Step-1 helpers for Case C (`tradeNettedCore` `mode = 4` LP Flip). -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowFlipAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractOp23LpGrowNetAux
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1HelpersB (findLegLoop_miss)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)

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
  have hKeep : ∀ c : UInt64, c = 0 ∨ c = 24 ∨ c = 32 →
      s7.readU64 (subArgs + c) = s4.readU64 (subArgs + c) := by
    rintro c (rfl | rfl | rfl)
    all_goals rw [readU64_writeU64_field_disj _ _ _ 16 cBoth (by decide) (hOk64 _ (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ _ _ 9 allowWide (by decide) (hOk64 _ (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ _ _ 8 1 (by decide) (hOk64 _ (by decide)) (hOk8 8 (by decide))]
  refine ⟨s2, s3, s4, s5, s6, s7, h1, h2, h3, rfl, rfl, rfl,
    fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hHi)) Or.inr),
    hB, hSp4, hSl4, (hKeep 0 (Or.inl rfl)).trans hMk4, ?_, ?_, SvmState.readU64_writeU64_same _ _ _,
    (hKeep 24 (Or.inr (Or.inl rfl))).trans hPx4, (hKeep 32 (Or.inr (Or.inr rfl))).trans hFc4⟩
  · change s7.readU8 (subArgs + 8) = 1
    rw [readU8_writeU64_field_disj _ _ 8 16 cBoth (by decide) (hOk8 8 (by decide)) (hOk64 16 (by decide))]
    exact (mem_writeU8_ne s5 _ _ allowWide fun e => absurd ((UInt64.add_right_inj _).mp e) (by decide)).trans
      (mem_writeU8_same _ _ _)
  · change s7.readU8 (subArgs + 9) = allowWide
    rw [readU8_writeU64_field_disj _ _ 9 16 cBoth (by decide) (hOk8 9 (by decide)) (hOk64 16 (by decide))]
    exact mem_writeU8_same _ _ _

/-- Allocate stack `subArgs` below `sB` and write `(mktKey, execPrice, freshCtx, mode = 1, allowWide, cBoth)`. -/
theorem allocSubArgs_mode1_ok {s sB : SvmState} {mktKey execPrice freshCtx cBoth : UInt64} {allowWide : UInt8}
    {n : Nat} (room : StackRoom sB (n + 40)) (hM : MemStackOr s sB (fun _ => False))
    (hBel : Below s sB (fun _ => False)) (hSl : sB.slot = s.slot) (hAl : sB.stackSp.toNat % 8 = 0) :
    ∃ s2 s3 s4 s5 s6 s7 : SvmState,
      stackAlloc TradeArgs.size sB = .ok (sB.stackSp - 40) { sB with stackSp := sB.stackSp - 40 } ∧
      TradeArgs.set_mktKey (sB.stackSp - 40) mktKey { sB with stackSp := sB.stackSp - 40 } = .ok () s2 ∧
      TradeArgs.set_execPrice (sB.stackSp - 40) execPrice s2 = .ok () s3 ∧
      TradeArgs.set_freshCtx (sB.stackSp - 40) freshCtx s3 = .ok () s4 ∧
      TradeArgs.set_mode (sB.stackSp - 40) 1 s4 = .ok () s5 ∧
      TradeArgs.set_allowWideClose (sB.stackSp - 40) allowWide s5 = .ok () s6 ∧
      TradeArgs.set_qty (sB.stackSp - 40) cBoth s6 = .ok () s7 ∧
      (sB.stackSp - 40).toNat + 40 ≤ sB.stackSp.toNat ∧ s7.stackSp = sB.stackSp - 40 ∧
      s7.stackSp.toNat = sB.stackSp.toNat - 40 ∧
      MemStackOr s s7 (fun _ => False) ∧ Below s s7 (fun _ => False) ∧ s7.slot = s.slot ∧
      s7.stackSp.toNat % 8 = 0 ∧ StackRoom s7 n ∧
      s7.readU64 (sB.stackSp - 40 + TradeArgs.mktKeyOff) = mktKey ∧
      s7.readU8 (sB.stackSp - 40 + TradeArgs.modeOff) = 1 ∧
      s7.readU8 (sB.stackSp - 40 + TradeArgs.allowWideCloseOff) = allowWide ∧
      s7.readU64 (sB.stackSp - 40 + TradeArgs.qtyOff) = cBoth ∧
      s7.readU64 (sB.stackSp - 40 + TradeArgs.execPriceOff) = execPrice ∧
      s7.readU64 (sB.stackSp - 40 + TradeArgs.freshCtxOff) = freshCtx := by
  have hR1 := room.1
  have hR2 := room.2
  have hSpNat : (sB.stackSp - 40).toNat = sB.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ sB.stackSp.toNat
      omega))
  have hFit : (sB.stackSp - 40).toNat + 40 ≤ sB.stackSp.toNat := by omega
  obtain ⟨s2, s3, s4, s5, s6, s7, h1, h2, h3, h4, h5, h6, hM17, hB17, hSp7, hSl7, hMk, hMd, hAw, hQy, hPx, hFc⟩ :=
    writeSubArgs_mode1_ok (s := { sB with stackSp := sB.stackSp - 40 }) (mktKey := mktKey)
      (execPrice := execPrice) (freshCtx := freshCtx) (cBoth := cBoth) (allowWide := allowWide) hFit hR2
  have hSp7n : s7.stackSp.toNat = sB.stackSp.toNat - 40 := hSp7.symm ▸ hSpNat
  exact ⟨s2, s3, s4, s5, s6, s7, rfl, h1, h2, h3, h4, h5, h6, hFit, hSp7, hSp7n, hM.trans_same hM17,
    hBel.trans ⟨fun x hx => hB17 x (fun h => hx (h.elim Or.inl Or.inr)), by omega⟩,
    hSl7.trans hSl, by omega, ⟨by omega, by omega⟩, hMk, hMd, hAw, hQy, hPx, hFc⟩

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
    · exact Percolator.Verify.AbstractLiqMode1ExistsB.stack_not_wall qf (by
        have := hx.2
        omega) hw

private theorem findLegLoop_hit (p mid k idx : UInt64) (s : SvmState) (le : idx.toNat ≤ k.toNat)
    (hk : k.toNat < 8)
    (prev : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < k.toNat →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid)
    (hAct : (Leg.read s (legPtrAt p k)).active ≠ 0) (hMid : (Leg.read s (legPtrAt p k)).marketId = mid) :
    findLegLoop p mid idx s = .ok k s := by
  rw [findLegLoop]
  have hi : ¬ idx ≥ MAX_LEGS := fun h => absurd (ge8_of_ge h) (by omega)
  simp only [hi, ↓reduceDIte]
  by_cases eq : idx = k
  · subst eq
    have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr hAct
    have hmb : (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true := beq_iff_eq.mpr hMid
    svm_fwd
  · have lt : idx.toNat < k.toNat := Nat.lt_of_le_of_ne le (fun h => eq (UInt64.toNat_inj.mp h))
    have _hn := succ_toNat (show idx.toNat < 8 by omega)
    have next := findLegLoop_hit p mid k (idx + 1) s (by omega) hk (fun j hj hjk => prev j (by omega) hjk)
      hAct hMid
    by_cases hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · have hmb : ¬ (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true :=
        fun h => (prev idx (Nat.le_refl _) lt).resolve_left (bne_iff_ne.mp hab) (beq_iff_eq.mp h)
      svm_fwd using [fwd_of_eq next]
    · svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by omega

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
    findLegLoop p mid 0 sMid = .ok slot sMid :=
  findLegLoop_hit p mid slot 0 sMid (Nat.zero_le _) hi (fun j _ hj => by
    rw [hOth j (by omega) fun e => Nat.lt_irrefl _ (e ▸ hj)]
    exact hPrev j hj) hAct hMid

theorem step_flip_combine {s sB s1 sMid sR s6 sPost : SvmState} {k1 k2 k3 k4 k5 k6 : Nat}
    (spB : StackStep s sB k1) (h1 : s1.stackSp.toNat = sB.stackSp.toNat - 40)
    (hSpMid : StackStep s1 sMid k2) (hSpR : StackStep sMid sR k3)
    (hSp6 : s6.stackSp = sR.stackSp) (spCore2 : StackStep s6 sPost k4)
    (hk : k1 + 40 + k2 + k3 + k4 ≤ k5) (hk6 : k5 ≤ k6) : StackStep s sPost k6 := by
  have h6n : s6.stackSp.toNat = sR.stackSp.toNat := congrArg UInt64.toNat hSp6
  unfold StackStep at *
  omega

theorem red_lt_raw_of_lt_cap {oi raw rLeg qty : UInt64} (hoi : 0 < oi.toNat)
    (hadl : oi ≤ raw) (hQtyPos : 0 < qty.toNat) (hLt : qty < sideCapVal oi raw rLeg) :
    sideRedVal oi raw rLeg qty < rLeg := by
  have hNe : (qty == sideCapVal oi raw rLeg) = false := beq_eq_false_iff_ne.mpr (UInt64.ne_of_lt hLt)
  have hAdlN := UInt64.le_iff_toNat_le.mp hadl
  have hMin : ∀ q : UInt64, qty < (if q < oi then q else oi) → qty < q := fun q h => by
    split at h
    · exact h
    · exact UInt64.lt_of_lt_of_le h (UInt64.not_lt.mp ‹_›)
  unfold sideRedVal
  rw [hNe]
  unfold sideCapVal at hLt
  by_cases hEq : (oi == raw) = true
  · rw [ite_eq_left hEq] at hLt
    simp only [Bool.false_eq_true, ↓reduceIte, hEq, hMin rLeg hLt]
  · rw [ite_eq_right hEq] at hLt
    have hQF := UInt64.lt_iff_toNat_lt.mp (hMin _ hLt)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (floorMulDiv_le_left hAdlN (by omega)) rLeg.toNat_lt)] at hQF
    have hMul : (qty.toNat + 1) * raw.toNat ≤ rLeg.toNat * oi.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ hQF) (Nat.div_mul_le_self _ _)
    have hCeilLt : ceilMulDiv qty.toNat raw.toNat oi.toNat < rLeg.toNat := by
      rw [Nat.add_mul, Nat.one_mul] at hMul
      exact (Nat.div_lt_iff_lt_mul hoi).mpr (by omega)
    have hCNat : (UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat)).toNat =
        ceilMulDiv qty.toNat raw.toNat oi.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_trans hCeilLt rLeg.toNat_lt)
    have hCNz : UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) ≠ 0 := fun e => by
      have h0 : 0 = ceilMulDiv qty.toNat raw.toNat oi.toNat := (congrArg UInt64.toNat e).symm.trans hCNat
      have := ceilMulDiv_pos hQtyPos (by omega : 0 < raw.toNat) hoi
      omega
    simp only [hEq, beq_eq_false_iff_ne.mpr hCNz, Bool.false_eq_true, ↓reduceIte,
      UInt64.lt_iff_toNat_lt.mpr (hCNat ▸ hCeilLt)]

end Percolator.Verify.AbstractOp23LpGrowFlipAux

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowFlipAux."
