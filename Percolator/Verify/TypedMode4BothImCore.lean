import Percolator.Verify.TypedOpenStepTradeMode23Helpers

/-!
Core `tradeCore` IM and `LegNonIncreasing` guarantees across modes 0, 1, 2, 3 (Issue #159).
- Mode 0 (`open`): `PortImOk` holds for BOTH `fL` and `fS` at `s.slot`.
- Mode 1 (`bilateral close`): `LegNonIncreasing` holds for BOTH `fL` and `fS`.
- Mode 2/3 (`hand-off`): `PortImOk` holds for transferee `fS` at `s.slot` AND
  `LegNonIncreasing` holds for transferor `fL`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepTradeCoreEq Percolator.Verify.TypedOpenStepTradeMode0Helpers
open Percolator.Verify.TypedOpenStepTradeMode23Helpers

/-- Every open (`active ≠ 0`, `side ≠ SIDE_FLAT`) leg in `post` on portfolio `p` was already
    open on the same side in `pre` with `rawBasis` at most `pre`'s (no newly opened leg,
    no flip to the opposite side, and no increase in `rawBasis`). -/
def LegNonIncreasing (pre post : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    (Leg.read post (legPtrAt p j)).active ≠ 0 → (Leg.read post (legPtrAt p j)).side ≠ SIDE_FLAT →
      (Leg.read pre (legPtrAt p j)).active ≠ 0 ∧
      (Leg.read post (legPtrAt p j)).side = (Leg.read pre (legPtrAt p j)).side ∧
      (Leg.read post (legPtrAt p j)).rawBasis ≤ (Leg.read pre (legPtrAt p j)).rawBasis

theorem LegNonIncreasing.refl (s : SvmState) (p : Ptr) : LegNonIncreasing s s p :=
  fun _ _ hA _ => ⟨hA, rfl, UInt64.le_refl _⟩

theorem LegNonIncreasing.trans {s u t : SvmState} {p : Ptr}
    (h1 : LegNonIncreasing s u p) (h2 : LegNonIncreasing u t p) :
    LegNonIncreasing s t p := fun j hj hA2 hS2 => by
  obtain ⟨hA1, hSd12, hLe12⟩ := h2 j hj hA2 hS2
  obtain ⟨hA0, hSd01, hLe01⟩ := h1 j hj hA1 (hSd12 ▸ hS2)
  exact ⟨hA0, hSd12.trans hSd01, UInt64.le_trans hLe12 hLe01⟩

theorem LegNonIncreasing.of_legs_eq {s t : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegNonIncreasing s t p := fun j hj hA _ => by
  rw [h j hj] at hA ⊢
  exact ⟨hA, rfl, UInt64.le_refl _⟩

theorem LegNonIncreasing.not_of_flip_or_grow {pre post : SvmState} {p : Ptr} {j : UInt64}
    (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt p j)).active ≠ 0 ∧
      (Leg.read post (legPtrAt p j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt p j)).active = 0 ∨
      (Leg.read post (legPtrAt p j)).side ≠ (Leg.read pre (legPtrAt p j)).side ∨
      (Leg.read pre (legPtrAt p j)).rawBasis < (Leg.read post (legPtrAt p j)).rawBasis)
    (hNi : LegNonIncreasing pre post p) : False := by
  obtain ⟨hA0, hSd, hLe⟩ := hNi j hj hOpen.1 hOpen.2
  rcases hChg with h0 | hNe | hLt
  · exact hA0 h0
  · exact hNe hSd
  · exact Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hLe) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem portImOk_of_reads {p slot : Ptr} {s t : SvmState}
    (hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (h : PortImOk s p slot) : PortImOk t p slot :=
  ⟨hHdr ▸ h.1, fun j hj => hLegs j hj ▸ h.2 j hj⟩

theorem portImOk_of_symFrame {p slot : Ptr} (vp : SpanValid p PflOff.size)
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : SymExec.SymFrame (fun _ => False) s t) (h : PortImOk s p slot) :
    PortImOk t p slot := by
  obtain ⟨hHdr, hLegs⟩ := portfolioReads vp ((hFr.to_memStackOr hHi).accMemUnchanged vp fun _ _ hF => hF)
  exact portImOk_of_reads hHdr hLegs h

theorem requireIm_portImOk {d m p fc cur : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (hSp : StackRoom s 320) (h : requirePortfolioIm p fc cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 ∧ PortImOk t p cur := by
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true hSp hFresh
  exact ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩

theorem legNonIncreasing_of_settle {d m p : Ptr} (pf : PFrame d m p)
    {i cur rr : UInt64} {s t : SvmState} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr t) :
    LegNonIncreasing s t p := by
  have hEq := settleAndRefreshLeg_equity pf hi hSp h
  have hPr := settleAndRefreshLeg_pres pf hi cur hAct hSp h
  intro j hj hA1 _
  by_cases hji : j = i
  · subst hji
    exact ⟨hPr.2.2.2.1 ▸ hA1, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1 ▸ UInt64.le_refl _⟩
  · rw [hPr.2.2.2.2.1 j hj hji] at hA1 ⊢
    exact ⟨hA1, rfl, UInt64.le_refl _⟩

theorem legNonIncreasing_of_debit {d m p : Ptr} (pf : PFrame d m p)
    {i rawSub cur : UInt64} {s t : SvmState} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hLe : rawSub ≤ (Leg.read s (legPtrAt p i)).rawBasis) (hSp : StackRoom s 40)
    (h : debitLegRaw m p i rawSub cur s = .ok () t) :
    LegNonIncreasing s t p := by
  have hEq := debitLegRaw_equity pf hi (hSp.mono (by omega)) h
  have hFld := debitLegRaw_fields pf hi (hSp.mono (by omega)) h
  have hPr := debitLegRaw_pres pf hi rawSub cur hAct (hSp.mono (by omega)) h
  intro j hj hA1 hS1
  by_cases hji : j = i
  · subst hji
    have hRnz : (Leg.read t (legPtrAt p j)).rawBasis ≠ 0 := fun h0 => hS1 (hFld.2.2.2.1 h0)
    have hRawLe : (Leg.read t (legPtrAt p j)).rawBasis ≤ (Leg.read s (legPtrAt p j)).rawBasis := by
      rw [hEq.2.2.1]
      exact UInt64.le_iff_toNat_le.mpr (by
        rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hLe)]
        omega)
    exact ⟨hPr.2.2.2.1 ▸ hA1, hFld.2.2.2.2 hRnz, hRawLe⟩
  · rw [hPr.2.2.2.2.1 j hj hji] at hA1 ⊢
    exact ⟨hA1, rfl, UInt64.le_refl _⟩

theorem legNonIncreasing_of_free {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} {s t : SvmState} (hi : i.toNat < 8)
    (h : freeLegIfEmpty p i s = .ok () t) :
    LegNonIncreasing s t p := by
  obtain ⟨_, hClr, hKeep, hOth, _, _, _⟩ := freeLegIfEmpty_spec pf i hi s t h
  intro j hj hA1 _
  by_cases hji : j = i
  · subst hji
    by_cases hC : (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p j)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p j)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p j)).lockedMm = 0
    · exact absurd (by simp [hClr hC, zeroLeg]) hA1
    · rw [hKeep hC] at hA1 ⊢
      exact ⟨hA1, rfl, UInt64.le_refl _⟩
  · rw [hOth j hj hji] at hA1 ⊢
    exact ⟨hA1, rfl, UInt64.le_refl _⟩

theorem bilat_nonInc {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} {s t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt fS slotS)).active ≠ 0) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m fL fS slotL slotS qty redL redS cur reqPos s = .ok () t) :
    LegNonIncreasing s t fL ∧ LegNonIncreasing s t fS ∧ StackStep s t 112 ∧ t.slot = s.slot := by
  have hLe : redL ≤ (Leg.read s (legPtrAt fL slotL)).rawBasis ∧
      redS ≤ (Leg.read s (legPtrAt fS slotS)).rawBasis := by
    unfold bilateralReduceCore at h
    svm_symexec h 11
    exact ⟨hreq_1.1, hreq_1.2⟩
  obtain ⟨u, oiL', oiS', rL', rS', adlL', adlS', fr, _, _, rest⟩ :=
    TypedKernelInvPfl.reduction_prefix (hSp.mono (by decide)) h
  have hPreMem := fr.toSymFrame.to_memStackOr hSp.2
  have hLLu := (portfolioReads qf.pfL.vp (hPreMem.accMemUnchanged qf.pfL.vp fun _ _ b => b)).2
  have hLSu := (portfolioReads qf.pfS.vp (hPreMem.accMemUnchanged qf.pfS.vp fun _ _ b => b)).2
  have hRmu : StackRoom u 80 := fr.stack.room_after hSp
  unfold reductionTail at rest
  obtain ⟨_, s1, h1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s2, h2, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s3, h3, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s4, h4, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s5, h5, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s6, h6, rest⟩ := (bind_ok_iff ..).mp rest
  have hMkt6 : (do
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS') u = .ok () s6 :=
    (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3,
      (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨(), s5, h5, h6⟩⟩⟩⟩⟩
  obtain ⟨_, _, _, _, _, _, hSp6, hLL6, hLS6⟩ := mkt6_equity qf hMkt6
  have hSl6 : s6.slot = u.slot := by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong,
      Market.set_rawBasisShort, Market.set_adlLong, Market.set_adlShort,
      storeU64, rawStoreU64, SvmStep.ok.injEq, true_and] at h1 h2 h3 h4 h5 h6
    subst s1 s2 s3 s4 s5 s6
    rfl
  obtain ⟨_, s7, hDebL, hDebS⟩ := (bind_ok_iff ..).mp rest
  have hRm6 : StackRoom s6 80 := StackRoom.of_sp_eq hRmu hSp6
  have hActL6 : (Leg.read s6 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL6 slotL hiL, hLLu slotL hiL]
    exact hActL
  have hLeL6 : redL ≤ (Leg.read s6 (legPtrAt fL slotL)).rawBasis := by
    rw [hLL6 slotL hiL, hLLu slotL hiL]
    exact hLe.1
  have hNiL7 := legNonIncreasing_of_debit qf.pfL hiL hActL6 hLeL6 (hRm6.mono (by omega)) hDebL
  have hPrL7 := debitLegRaw_pres qf.pfL hiL redL cur hActL6 (hRm6.mono (by omega)) hDebL
  have hMemL7 : MemStackOr s6 s7 (MktPflWall m fL) := hPrL7.2.2.2.2.2.1.to_memStackOr hRm6.2
  have hLS7 := (portfolioReads qf.pfS.vp (hMemL7.accMemUnchanged qf.pfS.vp fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx))).2
  have hRm7 : StackRoom s7 40 := hPrL7.2.2.2.2.2.2.1.room_after hRm6
  have hActS7 : (Leg.read s7 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS7 slotS hiS, hLS6 slotS hiS, hLSu slotS hiS]
    exact hActS
  have hLeS7 : redS ≤ (Leg.read s7 (legPtrAt fS slotS)).rawBasis := by
    rw [hLS7 slotS hiS, hLS6 slotS hiS, hLSu slotS hiS]
    exact hLe.2
  have hNiS8 := legNonIncreasing_of_debit qf.pfS hiS hActS7 hLeS7 hRm7 hDebS
  have hPrS8 := debitLegRaw_pres qf.pfS hiS redS cur hActS7 hRm7 hDebS
  have hMemS8 : MemStackOr s7 t (MktPflWall m fS) := hPrS8.2.2.2.2.2.1.to_memStackOr hRm7.2
  have hLL8 := (portfolioReads qf.pfL.vp (hMemS8.accMemUnchanged qf.pfL.vp fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfL.mp hx)
      (not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx))).2
  exact ⟨((LegNonIncreasing.of_legs_eq hLLu).trans (LegNonIncreasing.of_legs_eq hLL6)).trans
      (hNiL7.trans (LegNonIncreasing.of_legs_eq hLL8)),
    (((LegNonIncreasing.of_legs_eq hLSu).trans (LegNonIncreasing.of_legs_eq hLS6)).trans
      (LegNonIncreasing.of_legs_eq hLS7)).trans hNiS8,
    (fr.stack.trans ((StackStep.of_sp_eq 0 hSp6).trans
      (hPrL7.2.2.2.2.2.2.1.trans hPrS8.2.2.2.2.2.2.1))).mono (by omega),
    hPrS8.2.2.2.2.2.2.2.trans (hPrL7.2.2.2.2.2.2.2.trans (hSl6.trans fr.slotEq))⟩

theorem sideCap_le {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) : r ≤ rL := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals
    subst r
    simpa only [beq_iff_eq] using hreq_2.1.2

theorem applyExecSpread_slotEq {m p1 p2 qty px : UInt64} {cl : Bool} {s t : SvmState}
    (hSp : StackRoom s 16) (h : applyExecSpread m p1 p2 qty px cl s = .ok () t) : t.slot = s.slot := by
  have hLo := hSp.1
  have hHi := hSp.2
  unfold applyExecSpread at h
  svm_symexec +split h
  all_goals first
    | exact congrArg SvmState.slot hpost
    | exact (congrArg SvmState.slot hpost).trans hframe.slotEq
    | exact (congrArg SvmState.slot hpost).trans (hframe_1.slotEq.trans hframe.slotEq)
    | exact hframe.slotEq
    | exact hframe_1.slotEq.trans hframe.slotEq

theorem portImOk_of_freeLegIfEmpty_other {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotSell slot : UInt64} {s t : SvmState} (hiL : slotSell.toNat < 8)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : freeLegIfEmpty fL slotSell s = .ok () t) (hIm : PortImOk s fS slot) :
    PortImOk t fS slot := by
  have hPr := freeLegIfEmpty_pres qf.pfL hiL hFr
  have hUnch := pfl_unchanged_of_memBelowSpOr qf hHi
    (hPr.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ hx => Or.inr (Or.inr hx))
  exact hUnch.2.2.2 slot hIm

theorem findLeg_fr {β : Type} {p md : UInt64} {f : UInt64 → SolanaM β} {rv : β} {u u' : SvmState}
    (hm : (findLegLoop p md 0 >>= f) u = .ok rv u') :
    ∃ v, FirstRes (LegMatch u p md) 0 v ∧ f v u = .ok rv u' :=
  let ⟨v, _, h1, h2⟩ := (bind_ok_iff ..).mp hm
  let ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩

theorem legCloseCapU64_fr {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_fr]
  all_goals first
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _)
    | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)

theorem sub_store_mode_qty {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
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

end Percolator.Verify.TypedMode4BothImCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImCore."
