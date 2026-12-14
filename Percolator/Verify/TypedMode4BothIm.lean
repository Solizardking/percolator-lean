import Percolator.Verify.TypedMode4BothImMode23

/-!
Strengthened mode-4 IM theorem `tradeNettedCore_bothIm` and flip/grow corollary (Issue #159).
Closes the proof gap in `TypedTradeWire3.NettedOpenImEnforced`:
- `rem2 > 0` (mode-0 open/flip ran): BOTH `pBuyer` AND `pSeller` satisfy `PortImOk`.
- `rem2 = 0` and `cBoth < qty` (mode-2/3 hand-off): transferee satisfies `PortImOk`,
  transferor satisfies `LegNonIncreasing`.
- `cBoth = qty` (mode-1 close): BOTH satisfy `LegNonIncreasing`.
- Corollary: any portfolio ending with a flipped/opened or strictly larger open leg passes `PortImOk`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothIm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenStepTradeMode0Helpers
open Percolator.Verify.TypedMode4BothImCore Percolator.Verify.TypedMode4BothImModes
open Percolator.Verify.TypedMode4BothImMode23

/-- Exact residual quantity `rem2` reaching mode 0 in `tradeNettedCore`. -/
def nettedRem2 (qty closeB closeS remS remB : UInt64) : UInt64 :=
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  let cHo := if remS > 0 then (if rem1 < remS then rem1 else remS)
             else if remB > 0 then (if rem1 < remB then rem1 else remB) else 0
  rem1 - cHo

/-- Exact phase-resolved IM enforcement for `tradeNettedCore` (`mode = 4`, Issue #159).
    Strictly strengthens `TypedTradeWire3.NettedOpenImEnforced`. -/
def NettedBothImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty ∧ LegNonIncreasing pre post pBuyer ∧ LegNonIncreasing pre post pSeller) ∨
    (cBoth < qty ∧
      ∃ (remS remB : UInt64) (s3 sRS sRB : SvmState),
        legCloseCapU64 m pSeller mid SIDE_LONG s3 = .ok remS sRS ∧
        legCloseCapU64 m pBuyer mid SIDE_SHORT sRS = .ok remB sRB ∧
        let rem2 := nettedRem2 qty closeB closeS remS remB
        (0 < rem2 → PortImOk post pBuyer pre.slot ∧ PortImOk post pSeller pre.slot) ∧
        (rem2 = 0 → remS > 0 → PortImOk post pBuyer pre.slot ∧ LegNonIncreasing pre post pSeller) ∧
        (rem2 = 0 → remS = 0 → remB > 0 →
          PortImOk post pSeller pre.slot ∧ LegNonIncreasing pre post pBuyer) ∧
        (rem2 = 0 → remS > 0 ∨ remB > 0))

theorem NettedBothImEnforced.toNettedOpenImEnforced {m pBuyer pSeller args : Ptr}
    {pre post : SvmState} (h : NettedBothImEnforced m pBuyer pSeller args pre post) :
    NettedOpenImEnforced m pBuyer pSeller args pre post := by
  obtain ⟨closeB, closeS, sB, sS, hB, hS, hCases⟩ := h
  refine ⟨closeB, closeS, sB, sS, hB, hS, ?_⟩
  rcases hCases with ⟨hEq, _, _⟩ | ⟨hLt, remS, remB, _, _, _, _, _, hPos, hM2, hM3, hOr⟩
  · exact Or.inl hEq
  · refine Or.inr ⟨hLt, ?_⟩
    by_cases hZ : nettedRem2 (pre.readU64 (args + TradeArgs.qtyOff)) closeB closeS remS remB = 0
    · rcases hOr hZ with hSpos | hBpos
      · exact Or.inl (hM2 hZ hSpos).1
      · by_cases hS0 : remS = 0
        · exact Or.inr (hM3 hZ hS0 hBpos).1
        · exact Or.inl (hM2 hZ (UInt64.pos_iff_ne_zero.mpr hS0)).1
    · exact Or.inl (hPos (UInt64.pos_iff_ne_zero.mpr hZ)).1

theorem NettedBothImEnforced.buyer_im_of_not_nonInc {m pBuyer pSeller args : Ptr}
    {pre post : SvmState} (h : NettedBothImEnforced m pBuyer pSeller args pre post)
    (hNot : ¬ LegNonIncreasing pre post pBuyer) : PortImOk post pBuyer pre.slot := by
  obtain ⟨closeB, closeS, _, _, _, _, hCases⟩ := h
  rcases hCases with ⟨_, hNiB, _⟩ | ⟨_, remS, remB, _, _, _, _, _, hPos, hM2, hM3, hOr⟩
  · exact absurd hNiB hNot
  · by_cases hZ : nettedRem2 (pre.readU64 (args + TradeArgs.qtyOff)) closeB closeS remS remB = 0
    · rcases hOr hZ with hSpos | hBpos
      · exact (hM2 hZ hSpos).1
      · by_cases hS0 : remS = 0
        · exact absurd (hM3 hZ hS0 hBpos).2 hNot
        · exact (hM2 hZ (UInt64.pos_iff_ne_zero.mpr hS0)).1
    · exact (hPos (UInt64.pos_iff_ne_zero.mpr hZ)).1

theorem NettedBothImEnforced.seller_im_of_not_nonInc {m pBuyer pSeller args : Ptr}
    {pre post : SvmState} (h : NettedBothImEnforced m pBuyer pSeller args pre post)
    (hNot : ¬ LegNonIncreasing pre post pSeller) : PortImOk post pSeller pre.slot := by
  obtain ⟨closeB, closeS, _, _, _, _, hCases⟩ := h
  rcases hCases with ⟨_, _, hNiS⟩ | ⟨_, remS, remB, _, _, _, _, _, hPos, hM2, hM3, hOr⟩
  · exact absurd hNiS hNot
  · by_cases hZ : nettedRem2 (pre.readU64 (args + TradeArgs.qtyOff)) closeB closeS remS remB = 0
    · rcases hOr hZ with hSpos | hBpos
      · exact absurd (hM2 hZ hSpos).2 hNot
      · by_cases hS0 : remS = 0
        · exact (hM3 hZ hS0 hBpos).1
        · exact absurd (hM2 hZ (UInt64.pos_iff_ne_zero.mpr hS0)).2 hNot
    · exact (hPos (UInt64.pos_iff_ne_zero.mpr hZ)).2

theorem NettedBothImEnforced.buyer_im_of_flip_or_grow {m pBuyer pSeller args : Ptr}
    {pre post : SvmState} (h : NettedBothImEnforced m pBuyer pSeller args pre post) {j : UInt64}
    (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt pBuyer j)).active ≠ 0 ∧ (Leg.read post (legPtrAt pBuyer j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt pBuyer j)).active = 0 ∨
      (Leg.read post (legPtrAt pBuyer j)).side ≠ (Leg.read pre (legPtrAt pBuyer j)).side ∨
      (Leg.read pre (legPtrAt pBuyer j)).rawBasis < (Leg.read post (legPtrAt pBuyer j)).rawBasis) :
    PortImOk post pBuyer pre.slot :=
  h.buyer_im_of_not_nonInc (LegNonIncreasing.not_of_flip_or_grow hj hOpen hChg)

theorem NettedBothImEnforced.seller_im_of_flip_or_grow {m pBuyer pSeller args : Ptr}
    {pre post : SvmState} (h : NettedBothImEnforced m pBuyer pSeller args pre post) {j : UInt64}
    (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt pSeller j)).active ≠ 0 ∧ (Leg.read post (legPtrAt pSeller j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt pSeller j)).active = 0 ∨
      (Leg.read post (legPtrAt pSeller j)).side ≠ (Leg.read pre (legPtrAt pSeller j)).side ∨
      (Leg.read pre (legPtrAt pSeller j)).rawBasis < (Leg.read post (legPtrAt pSeller j)).rawBasis) :
    PortImOk post pSeller pre.slot :=
  h.seller_im_of_not_nonInc (LegNonIncreasing.not_of_flip_or_grow hj hOpen hChg)

private theorem sub_store_mode_qty {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s t : SvmState} {α : Type} {k : Unit → SolanaM α} {r : α}
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hHi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLeSp : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pL pS sub >>= k) s = .ok r t) :
    ∃ s2 s', k () s' = .ok r t ∧ tradeCore d m pL pS sub s2 = .ok () s' ∧
      s2.readU8 (sub + TradeArgs.modeOff) = md ∧ s2.stackSp = s.stackSp ∧ s2.slot = s.slot ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  have hS : sub.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have hMd : s₂.readU8 (sub + TradeArgs.modeOff) = md := by svm_frame_close
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have hQuad := MemBelowBoundOr.quad_unchanged qf hHi0 mem
  exact ⟨s₂, s', run, hc, hMd, UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1),
    hframe.slotEq, hQuad.2.2.2.2.1, hQuad.2.2.2.2.2.1⟩

/-- **Exact strengthened mode-4 IM theorem** on compiled `tradeNettedCore` (Issue #159). -/
theorem tradeNettedCore_bothIm {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368)
    (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    NettedBothImEnforced m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_fr]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hQ0 := MemBelowBoundOr.quad_unchanged qf hHi
    (show SymExec.MemBelowSpOr s s₆ (fun _ => False) by svm_frame_close)
  have hRm6 : StackRoom s₆ 3312 := hstack.room_after (need := 3312) (hSp.mono (by omega))
  have hSp6Le : s₆.stackSp.toNat ≤ s.stackSp.toNat := hstack.2
  -- Step 1 (`cBoth > 0`): optional mode 1 bilateral close
  obtain ⟨s3, hRm3, hSp3Le, hSl3, hNiB3, hNiS3, h⟩ : ∃ s3, StackRoom s3 2256 ∧
      s3.stackSp.toNat ≤ s.stackSp.toNat ∧ s3.slot = s.slot ∧
      LegNonIncreasing s s3 pBuyer ∧ LegNonIncreasing s s3 pSeller ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have hMd : s₉.readU8 (subArgs + TradeArgs.modeOff) = 1 := by svm_frame_close
      have hQ1 := MemBelowBoundOr.quad_unchanged qf hHi
        (show SymExec.MemBelowSpOr s s₉ (fun _ => False) by svm_frame_close)
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have hLo0 := hSp.1
      have hSt1 := hstack.1
      have hSt2 := hstack.2
      have hRm9 : StackRoom s₉ 3312 := ⟨by omega, by omega⟩
      obtain ⟨hNiS, hNiB, hStk, hSl⟩ := tradeCore_mode1_nonInc qf.swap (hRm9.mono (by omega)) hMd hPos
      exact ⟨s3, hStk.room_after (need := 2256) (hRm9.mono (by omega)), Nat.le_trans hStk.2 hSt2,
        hSl.trans hframe.slotEq,
        (LegNonIncreasing.of_legs_eq hQ1.2.2.2.2.1).trans hNiB,
        (LegNonIncreasing.of_legs_eq hQ1.2.2.2.2.2.1).trans hNiS, h⟩
    · exact ⟨s₆, hRm6.mono (by omega), hSp6Le, hframe.slotEq,
        LegNonIncreasing.of_legs_eq hQ0.2.2.2.2.1, LegNonIncreasing.of_legs_eq hQ0.2.2.2.2.2.1, h⟩
  let qty := s.readU64 (args + TradeArgs.qtyOff)
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hr1Pos, h⟩ | ⟨hr1Z, h⟩
  · change qty - cBoth > 0 at hr1Pos
    have hcLt : cBoth < qty := by
      by_cases hlt : qty < minCS
      · exfalso
        have hEq : cBoth = qty := ite_eq_left hlt
        rw [show qty - cBoth = 0 from by rw [hEq, UInt64.sub_self]] at hr1Pos
        exact absurd hr1Pos (by decide)
      · rw [show cBoth = minCS from ite_eq_right hlt] at hr1Pos ⊢
        have hLe : minCS.toNat ≤ qty.toNat := Nat.le_of_not_lt (fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1))
        have hSubPos := UInt64.lt_iff_toNat_lt.mp hr1Pos
        rw [u64_sub_toNat_noWrap hLe] at hSubPos
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hR3 := hRm3.mono (by decide : 16 ≤ 2256)
    svm_symexec h 2 using [legCloseCapU64_fr]
    have hQ3b := MemBelowBoundOr.quad_unchanged qf hRm3.2 hframe.mem
    have hRm3b : StackRoom s3₂ 2240 := hstack.room_after (need := 2240) (hRm3.mono (by omega))
    have hSl3b : s3₂.slot = s.slot := hframe.slotEq.trans hSl3
    have hLe3b : s3₂.stackSp.toNat ≤ s.stackSp.toNat := Nat.le_trans hstack.2 hSp3Le
    have hNiB3b := hNiB3.trans (LegNonIncreasing.of_legs_eq hQ3b.2.2.2.2.1)
    have hNiS3b := hNiS3.trans (LegNonIncreasing.of_legs_eq hQ3b.2.2.2.2.2.1)
    let rem2 := nettedRem2 qty closeB closeS remS remB
    have hTail : ∃ s4, StackRoom s4 1184 ∧ s4.stackSp.toNat ≤ s.stackSp.toNat ∧ s4.slot = s.slot ∧
        tailProg rem2 s4 = .ok () s' ∧
        (rem2 = 0 → remS > 0 → PortImOk s4 pBuyer s.slot ∧ LegNonIncreasing s s4 pSeller) ∧
        (rem2 = 0 → remS = 0 → remB > 0 → PortImOk s4 pSeller s.slot ∧ LegNonIncreasing s s4 pBuyer) ∧
        (rem2 = 0 → remS > 0 ∨ remB > 0) := by
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hRS, h⟩ | ⟨hRS, h⟩
      · obtain ⟨u2, s4, hK, hC, hMd, hSpU, hSlU, hLSU, hLBU⟩ :=
          sub_store_mode_qty qf.swap hSub hHi hLe3b h
        have hRmU : StackRoom u2 2240 := StackRoom.of_sp_eq hRm3b hSpU
        obtain ⟨hImB, hNiS, hStk4, hSl4⟩ := tradeCore_mode23_im_nonInc qf.swap (hRmU.mono (by decide)) (Or.inl hMd) hC
        have hEqR : rem2 = rem1 - (if rem1 < remS then rem1 else remS) := by
          simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_left hRS]
        refine ⟨s4, hStk4.room_after (need := 1184) hRmU, Nat.le_trans hStk4.2 (hSpU ▸ hLe3b),
          hSl4.trans (hSlU.trans hSl3b), hEqR ▸ hK,
          fun _ _ => ⟨hSl3b ▸ hSlU ▸ hImB, (hNiS3b.trans (LegNonIncreasing.of_legs_eq hLSU)).trans hNiS⟩,
          fun _ h0 _ => absurd (h0 ▸ hRS) (by decide), fun _ => Or.inl hRS⟩
      · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hRB, h⟩ | ⟨hRB, h⟩
        · obtain ⟨u2, s4, hK, hC, hMd, hSpU, hSlU, hLBU, hLSU⟩ :=
            sub_store_mode_qty qf hSub hHi hLe3b h
          have hRmU : StackRoom u2 2240 := StackRoom.of_sp_eq hRm3b hSpU
          obtain ⟨hImS, hNiB, hStk4, hSl4⟩ := tradeCore_mode23_im_nonInc qf (hRmU.mono (by decide)) (Or.inr hMd) hC
          have hEqR : rem2 = rem1 - (if rem1 < remB then rem1 else remB) := by
            simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_right hRS, ite_eq_left hRB]
          refine ⟨s4, hStk4.room_after (need := 1184) hRmU, Nat.le_trans hStk4.2 (hSpU ▸ hLe3b),
            hSl4.trans (hSlU.trans hSl3b), hEqR ▸ hK, fun _ hP => absurd hP hRS,
            fun _ _ _ => ⟨hSl3b ▸ hSlU ▸ hImS, (hNiB3b.trans (LegNonIncreasing.of_legs_eq hLBU)).trans hNiB⟩,
            fun _ => Or.inr hRB⟩
        · have hEqR : rem2 = rem1 := by
            simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_right hRS, ite_eq_right hRB, UInt64.sub_zero]
          have hNe0 : rem2 ≠ 0 := hEqR ▸ UInt64.pos_iff_ne_zero.mp hr1Pos
          exact ⟨s3₂, hRm3b.mono (by omega), hLe3b, hSl3b, hEqR ▸ h,
            fun hZ => absurd hZ hNe0, fun hZ => absurd hZ hNe0, fun hZ => absurd hZ hNe0⟩
    obtain ⟨s4, hRm4, hLe4, hSl4, hTailRun, hM2, hM3, hOr⟩ := hTail
    have hTail0 : rem2 = 0 → s' = s4 := fun hZ => by
      dsimp only [tailProg] at hTailRun
      have hNotGt : ¬ (rem2 > 0) := by
        rw [hZ]
        decide
      rw [ite_eq_right hNotGt] at hTailRun
      exact ((pure_ok_iff ..).mp hTailRun).2
    refine ⟨closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1,
      Or.inr ⟨hcLt, remS, remB, s3, s3₁, s3₂, hlegCloseCapU64_2, hlegCloseCapU64_3, ?_,
        fun hZ hRS => hTail0 hZ ▸ hM2 hZ hRS, fun hZ hRS0 hRB => hTail0 hZ ▸ hM3 hZ hRS0 hRB, hOr⟩⟩
    intro hPos2
    dsimp only [tailProg] at hTailRun
    rw [ite_eq_left hPos2] at hTailRun
    obtain ⟨u2, s5, hK, hC, hMd, hSpU, hSlU, _, _⟩ :=
      sub_store_mode_qty (k := pure) qf hSub hHi hLe4 (by simpa only [bind_pure] using hTailRun)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hK
    obtain ⟨hImB, hImS, _⟩ := tradeCore_mode0_im qf (StackRoom.of_sp_eq (hRm4.mono (by decide)) hSpU) hMd hC
    exact ⟨hSl4 ▸ hSlU ▸ hImB, hSl4 ▸ hSlU ▸ hImS⟩
  · change ¬ (qty - cBoth > 0) at hr1Z
    have hcEq : cBoth = qty := by
      by_cases hlt : qty < minCS
      · exact ite_eq_left hlt
      · rw [show cBoth = minCS from ite_eq_right hlt] at hr1Z ⊢
        have hLe : minCS.toNat ≤ qty.toNat := Nat.le_of_not_lt (fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1))
        have hNotPos : ¬ (0 < (qty - minCS).toNat) := fun h1 => hr1Z (UInt64.lt_iff_toNat_lt.mpr h1)
        rw [u64_sub_toNat_noWrap hLe] at hNotPos
        exact UInt64.toNat_inj.mp (by omega)
    dsimp only at h
    rw [ite_eq_right hr1Z] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1, Or.inl ⟨hcEq, hNiB3, hNiS3⟩⟩

/-- Direct flip/increase corollary on compiled `tradeNettedCore` (Issue #159). -/
theorem tradeNettedCore_flip_or_grow_im {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368)
    (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read s' (legPtrAt pBuyer j)).active ≠ 0 → (Leg.read s' (legPtrAt pBuyer j)).side ≠ SIDE_FLAT →
      ((Leg.read s (legPtrAt pBuyer j)).active = 0 ∨
        (Leg.read s' (legPtrAt pBuyer j)).side ≠ (Leg.read s (legPtrAt pBuyer j)).side ∨
        (Leg.read s (legPtrAt pBuyer j)).rawBasis < (Leg.read s' (legPtrAt pBuyer j)).rawBasis) →
      PortImOk s' pBuyer s.slot) ∧
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read s' (legPtrAt pSeller j)).active ≠ 0 → (Leg.read s' (legPtrAt pSeller j)).side ≠ SIDE_FLAT →
      ((Leg.read s (legPtrAt pSeller j)).active = 0 ∨
        (Leg.read s' (legPtrAt pSeller j)).side ≠ (Leg.read s (legPtrAt pSeller j)).side ∨
        (Leg.read s (legPtrAt pSeller j)).rawBasis < (Leg.read s' (legPtrAt pSeller j)).rawBasis) →
      PortImOk s' pSeller s.slot) :=
  have hBoth := tradeNettedCore_bothIm qf hSp h
  ⟨fun _ hj hA hS hChg => hBoth.buyer_im_of_flip_or_grow hj ⟨hA, hS⟩ hChg,
    fun _ hj hA hS hChg => hBoth.seller_im_of_flip_or_grow hj ⟨hA, hS⟩ hChg⟩

end Percolator.Verify.TypedMode4BothIm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothIm."
