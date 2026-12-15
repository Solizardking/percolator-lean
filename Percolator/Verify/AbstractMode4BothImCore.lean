import Percolator.Verify.TypedOpenStepTradeMode23Helpers
import Percolator.Verify.TypedOpenStepTradeNetHelpers
import Percolator.Verify.TypedPoolBucketTradeRules

/-! Core `tradeCore` IM, `LegNonIncreasing`, `CoreQ`/`NiQ` rules, and `tradeCore_mode0_im`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractMode4BothImCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels Specs
open TypedKernelInvPfl TypedTradeWire3 TypedOpenEquityKernels TypedOpenSettleEquity TypedOpenStepSpread
open TypedOpenStepTradeFields TypedOpenStepTradeCore TypedOpenStepTradeM01 TypedOpenStepTradeCoreEq
open TypedOpenStepTradeMode0Helpers TypedOpenStepTradeMode23Helpers TypedOpenStepTradeNetHelpers
open Percolator.Verify.TypedPoolBucketTradeRules (postAdl_rule oracle_rule step_clock)

/-- Every open (`active ≠ 0`, `side ≠ SIDE_FLAT`) leg in `post` on `p` was open on the same side
    in `pre` with `rawBasis` at most `pre`'s. -/
def LegNonIncreasing (pre post : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    (Leg.read post (legPtrAt p j)).active ≠ 0 → (Leg.read post (legPtrAt p j)).side ≠ SIDE_FLAT →
      (Leg.read pre (legPtrAt p j)).active ≠ 0 ∧
      (Leg.read post (legPtrAt p j)).side = (Leg.read pre (legPtrAt p j)).side ∧
      (Leg.read post (legPtrAt p j)).rawBasis ≤ (Leg.read pre (legPtrAt p j)).rawBasis

theorem LegNonIncreasing.refl (s : SvmState) (p : Ptr) : LegNonIncreasing s s p :=
  fun _ _ hA _ => ⟨hA, rfl, UInt64.le_refl _⟩
theorem LegNonIncreasing.trans {s u t : SvmState} {p : Ptr}
    (h1 : LegNonIncreasing s u p) (h2 : LegNonIncreasing u t p) : LegNonIncreasing s t p := fun j hj hA2 hS2 =>
  let ⟨hA1, hS12, hL12⟩ := h2 j hj hA2 hS2
  let ⟨hA0, hS01, hL01⟩ := h1 j hj hA1 (hS12 ▸ hS2)
  ⟨hA0, hS12.trans hS01, UInt64.le_trans hL12 hL01⟩
theorem LegNonIncreasing.of_legs_eq {s t : SvmState} {p : Ptr} (h : LegsEq s t p) : LegNonIncreasing s t p :=
  fun j hj hA _ => ⟨(h j hj) ▸ hA, congrArg Leg.side (h j hj), (h j hj) ▸ UInt64.le_refl _⟩
theorem LegNonIncreasing.not_of_flip_or_grow {pre post : SvmState} {p : Ptr} {j : UInt64} (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt p j)).active ≠ 0 ∧ (Leg.read post (legPtrAt p j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt p j)).active = 0 ∨
      (Leg.read post (legPtrAt p j)).side ≠ (Leg.read pre (legPtrAt p j)).side ∨
      (Leg.read pre (legPtrAt p j)).rawBasis < (Leg.read post (legPtrAt p j)).rawBasis)
    (hNi : LegNonIncreasing pre post p) : False :=
  let ⟨hA0, hSd, hLe⟩ := hNi j hj hOpen.1 hOpen.2
  hChg.elim hA0 fun h => h.elim (· hSd) fun hLt =>
    Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hLe) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem portImOk_of_reads {p slot : Ptr} {s t : SvmState} (hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (h : PortImOk s p slot) : PortImOk t p slot := ⟨hHdr ▸ h.1, fun j hj => hLegs j hj ▸ h.2 j hj⟩
theorem portImOk_of_symFrame {p slot : Ptr} (vp : SpanValid p PflOff.size) {s t : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hFr : SymExec.SymFrame (fun _ => False) s t)
    (h : PortImOk s p slot) : PortImOk t p slot :=
  let ⟨hHdr, hLegs⟩ := portfolioReads vp ((hFr.to_memStackOr hHi).accMemUnchanged vp fun _ _ hF => hF)
  portImOk_of_reads hHdr hLegs h
theorem requireIm_portImOk {d m p fc cur : Ptr} (pf : PFrame d m p) {s t : SvmState} (hSp : StackRoom s 320)
    (h : requirePortfolioIm p fc cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 ∧ PortImOk t p cur :=
  let ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  let ⟨st, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true hSp hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩

private theorem legNi_at {s t : SvmState} {p i : Ptr}
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hAt : (Leg.read t (legPtrAt p i)).active ≠ 0 → (Leg.read t (legPtrAt p i)).side ≠ SIDE_FLAT →
      (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
      (Leg.read t (legPtrAt p i)).rawBasis ≤ (Leg.read s (legPtrAt p i)).rawBasis) : LegNonIncreasing s t p :=
  fun j hj hA hS => if e : j = i then e ▸ hAt (e ▸ hA) (e ▸ hS)
    else ⟨hOth j hj e ▸ hA, congrArg Leg.side (hOth j hj e), hOth j hj e ▸ UInt64.le_refl _⟩
theorem legNonIncreasing_of_settle {d m p : Ptr} (pf : PFrame d m p) {i cur rr : UInt64} {s t : SvmState}
    (hi : i.toNat < 8) (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr t) : LegNonIncreasing s t p :=
  let hEq := settleAndRefreshLeg_equity pf hi hSp h
  let hPr := settleAndRefreshLeg_pres pf hi cur hAct hSp h
  legNi_at hPr.2.2.2.2.1 fun hA _ => ⟨hPr.2.2.2.1 ▸ hA, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1 ▸ UInt64.le_refl _⟩
theorem legNonIncreasing_of_debit {d m p : Ptr} (pf : PFrame d m p) {i rawSub cur : UInt64} {s t : SvmState}
    (hi : i.toNat < 8) (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hLe : rawSub ≤ (Leg.read s (legPtrAt p i)).rawBasis) (hSp : StackRoom s 40)
    (h : debitLegRaw m p i rawSub cur s = .ok () t) : LegNonIncreasing s t p :=
  let hEq := debitLegRaw_equity pf hi (hSp.mono (by decide)) h
  let hFld := debitLegRaw_fields pf hi (hSp.mono (by decide)) h
  let hPr := debitLegRaw_pres pf hi rawSub cur hAct hSp h
  legNi_at hPr.2.2.2.2.1 fun hA hS =>
    ⟨hPr.2.2.2.1 ▸ hA, hFld.2.2.2.2 fun h0 => hS (hFld.2.2.2.1 h0), hEq.2.2.1 ▸ UInt64.le_iff_toNat_le.mpr
      (by rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hLe)]
          exact Nat.sub_le _ _)⟩
theorem legNonIncreasing_of_free {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} {s t : SvmState}
    (hi : i.toNat < 8) (h : freeLegIfEmpty p i s = .ok () t) : LegNonIncreasing s t p :=
  let ⟨_, hClr, hKeep, hOth, _, _, _⟩ := freeLegIfEmpty_spec pf i hi s t h
  legNi_at hOth fun hA _ => if hC : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧
      (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧
      (Leg.read s (legPtrAt p i)).posPnl = 0 ∧ (Leg.read s (legPtrAt p i)).lockedMm = 0
    then absurd (by simp [hClr hC, zeroLeg]) hA
    else ⟨hKeep hC ▸ hA, by rw [hKeep hC], hKeep hC ▸ UInt64.le_refl _⟩
theorem portImOk_of_freeLegIfEmpty_other {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotSell slot : UInt64} {s t : SvmState} (hiL : slotSell.toNat < 8)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hFr : freeLegIfEmpty fL slotSell s = .ok () t)
    (hIm : PortImOk s fS slot) : PortImOk t fS slot :=
  (pfl_unchanged_of_memBelowSpOr qf hHi ((freeLegIfEmpty_pres qf.pfL hiL hFr).2.2.2.2.2.1.weaken
    (Nat.le_refl _) fun _ hx => Or.inr (Or.inr hx))).2.2.2 slot hIm

theorem sideCap_le {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) : r ≤ rL := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals subst r
  all_goals simpa only [beq_iff_eq] using hreq_2.1.2
theorem applyExecSpread_slotEq {m p1 p2 qty px : UInt64} {cl : Bool} {s t : SvmState}
    (hSp : StackRoom s 16) (h : applyExecSpread m p1 p2 qty px cl s = .ok () t) : t.slot = s.slot := by
  have ⟨hLo, hHi⟩ := hSp
  unfold applyExecSpread at h
  svm_symexec +split h
  all_goals first
    | exact congrArg SvmState.slot hpost | exact (congrArg SvmState.slot hpost).trans hframe.slotEq
    | exact (congrArg SvmState.slot hpost).trans (hframe_1.slotEq.trans hframe.slotEq)
    | exact hframe.slotEq | exact hframe_1.slotEq.trans hframe.slotEq
theorem findLeg_fr {β : Type} {p md : UInt64} {f : UInt64 → SolanaM β} {rv : β} {u u' : SvmState}
    (hm : (findLegLoop p md 0 >>= f) u = .ok rv u') : ∃ v, FirstRes (LegMatch u p md) 0 v ∧ f v u = .ok rv u' :=
  let ⟨v, _, h1, h2⟩ := (bind_ok_iff ..).mp hm
  ⟨v, (findLegLoop_spec _ _ _ _ _ _ h1).2, (findLegLoop_spec _ _ _ _ _ _ h1).1 ▸ h2⟩
theorem legCloseCapU64_fr {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_fr]
  all_goals first | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _) | exact ⟨hframe, hstack⟩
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
  have hQ := MemBelowBoundOr.quad_unchanged qf hHi0
    (show SymExec.MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) by svm_frame_close)
  exact ⟨s₂, s', run, hc, by svm_frame_close, UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1),
    hframe.slotEq, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1⟩
structure CoreQ where (d m : Ptr) (p : Bool → Ptr)
abbrev CoreQ.QF (Q : CoreQ) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
abbrev CoreQ.W (Q : CoreQ) (x : Ptr) : Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false) x
abbrev CoreQ.pfb {Q : CoreQ} (qf : Q.QF) (b : Bool) : PFrame Q.d Q.m (Q.p b) := b.casesOn qf.pfS qf.pfL
def NiQ (Q : CoreQ) (both : Bool) (s t : SvmState) : Prop :=
  LegNonIncreasing s t (Q.p true) ∧ (both = true → LegNonIncreasing s t (Q.p false)) ∧
    t.stackSp.toNat ≤ s.stackSp.toNat ∧ t.slot = s.slot
theorem NiQ.refl (Q : CoreQ) (both : Bool) (s : SvmState) : NiQ Q both s s :=
  ⟨LegNonIncreasing.refl _ _, fun _ => LegNonIncreasing.refl _ _, Nat.le_refl _, rfl⟩
theorem NiQ.trans {Q : CoreQ} {both : Bool} {s u t : SvmState} (h1 : NiQ Q both s u) (h2 : NiQ Q both u t) :
    NiQ Q both s t :=
  ⟨h1.1.trans h2.1, fun hb => (h1.2.1 hb).trans (h2.2.1 hb), Nat.le_trans h2.2.2.1 h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
theorem NiQ.weaken {Q : CoreQ} {s t : SvmState} (h : NiQ Q true s t) : NiQ Q false s t :=
  ⟨h.1, fun hb => Bool.noConfusion hb, h.2.2⟩
theorem NiQ.of_symFrame_r {Q : CoreQ} {both : Bool} {s t : SvmState} (hF : SymExec.SymFrame (fun _ => False) s t)
    (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : NiQ Q both s t :=
  let ⟨_, _, _, _, _, _, hLL, hLS, _, _⟩ := pure_of_symFrame qf hHi hF
  ⟨LegNonIncreasing.of_legs_eq hLL, fun _ => LegNonIncreasing.of_legs_eq hLS, hF.spLe, hF.slotEq⟩
theorem NiQ.of_legs {Q : CoreQ} {both : Bool} {s t : SvmState} (hL : LegsEq s t (Q.p true))
    (hS : both = true → LegsEq s t (Q.p false)) (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) (hSl : t.slot = s.slot) :
    NiQ Q both s t := ⟨LegNonIncreasing.of_legs_eq hL, fun hb => LegNonIncreasing.of_legs_eq (hS hb), hSp, hSl⟩
theorem qw_dex {Q : CoreQ} {x : Ptr} (h : inSpan Q.d Dex.size x) : Q.W x := Or.inl h
theorem qw_mkt {Q : CoreQ} {x : Ptr} (h : inSpan Q.m Market.size x) : Q.W x := Or.inr (Or.inl h)
theorem qw_pfl {Q : CoreQ} {b : Bool} {x : Ptr} (h : inSpan (Q.p b) PflOff.size x) : Q.W x :=
  match b with | true => Or.inr (Or.inr (Or.inl h)) | false => Or.inr (Or.inr (Or.inr h))
theorem qSf {Q : CoreQ} {W : Ptr → Prop} {k : Nat} {s t : SvmState} (f : AccountFrameAuto.StepFrame W k s t)
    (hW : ∀ x, W x → Q.W x) : SymExec.SymFrame Q.W s t ∧ StackStep s t k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp (f.weaken hW)
theorem ni_other {Q : CoreQ} (qf : Q.QF) (b : Bool) {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hM : MemBelowSpOr s t (TriWall Q.d Q.m (Q.p b))) : LegsEq s t (Q.p !b) := match b with
  | true => (pfl_unchanged_of_memBelowSpOr qf hHi hM).2.1 | false => (pfl_unchanged_of_memBelowSpOr qf.swap hHi hM).2.1
theorem ni_step {Q : CoreQ} (qf : Q.QF) (b : Bool) {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hM : MemBelowSpOr s t (TriWall Q.d Q.m (Q.p b))) (hNi : LegNonIncreasing s t (Q.p b))
    (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) (hSl : t.slot = s.slot) : NiQ Q true s t := match b with
  | true => ⟨hNi, fun _ => LegNonIncreasing.of_legs_eq (ni_other qf true hHi hM), hSp, hSl⟩
  | false => ⟨LegNonIncreasing.of_legs_eq (ni_other qf false hHi hM), fun _ => hNi, hSp, hSl⟩
theorem dm_ni {Q : CoreQ} {W : Ptr → Prop} {k : Nat} {s t : SvmState} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (f : AccountFrameAuto.StepFrame W k s t)
    (hW : ∀ x, W x → inSpan Q.d Dex.size x ∨ inSpan Q.m Market.size x) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t k ∧ NiQ Q true s t :=
  ⟨(qSf f fun _ hx => (hW _ hx).elim qw_dex qw_mkt).1, f.stack,
    NiQ.of_legs (ni_other qf false hHi (f.weaken fun _ hx => (hW _ hx).elim Or.inl (Or.inr ∘ Or.inl)).mem)
      (fun _ => ni_other qf true hHi (f.weaken fun _ hx => (hW _ hx).elim Or.inl (Or.inr ∘ Or.inl)).mem)
      f.stack.2 f.slotEq⟩
theorem m_alloc {Q : CoreQ} {b : Bool} {key mid i : Ptr} {s t : SvmState} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ i.toNat < 8 ∧
      (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0 ∧ (b = false → NiQ Q false s t ∧ LegsEq s t (Q.p true)) :=
  let hP := findOrAllocLegSlot_pres (CoreQ.pfb qf b) key mid h
  ⟨⟨hP.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ => qw_pfl, hP.2.2.2.2.2.2.1 ▸ Nat.le_refl _, hP.2.2.2.2.2.2.2⟩,
    StackStep.of_sp_eq 0 hP.2.2.2.2.2.2.1, hP.1, hP.2.1, fun hb => by
      subst hb
      have hL := ni_other qf false hHi (hP.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr)
      exact ⟨NiQ.of_legs hL (fun h => Bool.noConfusion h) (hP.2.2.2.2.2.2.1 ▸ Nat.le_refl _) hP.2.2.2.2.2.2.2, hL⟩⟩
theorem m_settle {Q : CoreQ} {b : Bool} {i cur rr : UInt64} {s t : SvmState} (qf : Q.QF)
    (hi : i.toNat < 8) (hlo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 56 ∧ ((Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0 →
      NiQ Q true s t ∧ (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0 ∧ LegsEq s t (Q.p !b)) ∧
      (b = false → LegsEq s t (Q.p true) ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧ t.slot = s.slot) :=
  let hF := settleAndRefreshLeg_frame (CoreQ.pfb qf b) hi ⟨hlo, hHi⟩ h
  let hSf := qSf hF fun _ hx => hx.elim qw_dex fun hm => hm.elim qw_mkt qw_pfl
  ⟨hSf.1, hSf.2, fun hAct =>
    let hPr := settleAndRefreshLeg_pres (CoreQ.pfb qf b) hi cur hAct ⟨hlo, hHi⟩ h
    ⟨ni_step qf b hHi hPr.2.2.2.2.2.1 (legNonIncreasing_of_settle (CoreQ.pfb qf b) hi hAct ⟨hlo, hHi⟩ h)
      hF.stack.2 hF.slotEq, hPr.2.2.2.1 ▸ hAct, ni_other qf b hHi hPr.2.2.2.2.2.1⟩,
    fun hb => by
      subst hb
      exact ⟨ni_other qf false hHi hF.mem, hF.stack.2, hF.slotEq⟩⟩
theorem m_setCap {Q : CoreQ} {b : Bool} {c : UInt64} {s t : SvmState} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ NiQ Q true s t :=
  let hF := (AccountFrameAuto.StepFrame.of_storeU64 h).to_region (CoreQ.pfb qf b).vp (by decide)
  ⟨(qSf hF fun _ hx => qw_pfl (hx.elim id False.elim)).1, hF.stack,
    ni_step qf b hHi (hF.weaken fun _ hx => Or.inr (Or.inr (hx.elim id False.elim))).mem
      (LegNonIncreasing.of_legs_eq (set_capital_legs_eq (CoreQ.pfb qf b).vp h)) hF.stack.2 hF.slotEq⟩
private theorem m_addCap {Q : CoreQ} {b : Bool} {c r : UInt64} {s t : SvmState} (qf : Q.QF)
    (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r t) : SymExec.SymFrame Q.W s t ∧ StackStep s t 0 :=
  qSf ((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region (CoreQ.pfb qf b).vp (by decide))
    fun _ hx => qw_pfl (hx.elim id False.elim)
theorem m_spread {Q : CoreQ} {b : Bool} {qty px : UInt64} {cl : Bool} {s t : SvmState} (qf : Q.QF)
    (hlo : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px cl s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 16 ∧ NiQ Q true s t := by
  have hFr : SymExec.SymFrame Q.W s t ∧ StackStep s t 16 := by
    have hLo : 16 ≤ s.stackSp.toNat := by omega
    unfold applyExecSpread at h
    svm_symexec +split h using [m_setCap, m_addCap]
    all_goals first
      | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _)
      | exact ⟨hframe.weaken fun _ hx => hx.elim id id, hstack.mono (by omega)⟩
      | exact ⟨hframe.weaken fun _ => False.elim, hstack.mono (by omega)⟩
  have hL : LegsEq s t (Q.p true) ∧ LegsEq s t (Q.p false) := by
    cases b
    · exact (applyExecSpread_clean qf.swap ⟨hlo, hHi⟩ h).symm
    · exact applyExecSpread_clean qf ⟨hlo, hHi⟩ h
  exact ⟨hFr.1, hFr.2, NiQ.of_legs hL.1 (fun _ => hL.2) hFr.2.2 hFr.1.slotEq⟩
private theorem m_mulDivCeil {a b c r : UInt64} {s t : SvmState} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : mulDiv64Ceil a b c s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  unfold mulDiv64Ceil at h
  svm_symexec +split h
  all_goals first | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.of_eq hpost _ _) | exact ⟨hframe, hstack⟩
theorem m_credit {Q : CoreQ} {b : Bool} {i raw cur : UInt64} {side : UInt8} {s t : SvmState}
    (qf : Q.QF) (hi : i.toNat < 8) (hlo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 40 ∧ (b = false → NiQ Q false s t) :=
  let hF := rawLeg_frame (side := some side) (CoreQ.pfb qf b) hi ⟨hlo, hHi⟩ h
  ⟨(qSf hF fun _ hx => hx.elim qw_mkt qw_pfl).1, (qSf hF fun _ hx => hx.elim qw_mkt qw_pfl).2, fun hb => by
    subst hb
    exact NiQ.of_legs (ni_other qf false hHi (hF.weaken fun _ => Or.inr).mem) (fun h => Bool.noConfusion h)
      hF.stack.2 hF.slotEq⟩
theorem m_prem {Q : CoreQ} {qty px mark oi : UInt64} {s t : SvmState} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : updatePremiumEwma Q.m qty px mark oi s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ NiQ Q true s t := by
  have _ := qf.pfL.vm
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals first
    | exact dm_ni qf hHi (.of_eq hpost _ _) fun _ => Or.inr
    | (svm_step_compose => hW
       exact dm_ni qf hHi hW (by svm_wall_sub))
theorem m_fee {Q : CoreQ} {fee : UInt64} {s t : SvmState} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : creditTradeFee Q.d Q.m fee s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ NiQ Q true s t := by
  have _ := qf.pfL.vd
  have _ := qf.pfL.vm
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  svm_step_compose => hW
  exact dm_ni qf hHi hW (by svm_wall_sub)
theorem m_reqIm {Q : CoreQ} {b : Bool} {fc cur : Ptr} {s t : SvmState} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 ∧ PortImOk t (Q.p b) cur ∧
      NiQ Q true s t ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  let ⟨f, st, im⟩ := requireIm_portImOk (CoreQ.pfb qf b) ⟨hlo, hHi⟩ h
  ⟨f, st, im, NiQ.of_symFrame_r f qf hHi, hHi⟩
theorem tradeCore_mode0_im {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS) {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore d m fL fS args s = .ok () t) :
    PortImOk t fL s.slot ∧ PortImOk t fS s.slot ∧ StackStep s t 1056 := by
  let Q : CoreQ := ⟨d, m, fun b => cond b fL fS⟩
  change tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t at h
  have ⟨hLo, hHi⟩ := hSp
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_rule h
  svm_symexec +split h using [m_alloc, m_settle, m_setCap, m_spread, m_mulDivCeil,
    postAdl_rule, deriveAdl_frame, legCloseCap_frame, marginReq_frame, m_fee, m_prem, m_credit, m_reqIm]
  all_goals exact ⟨portImOk_of_symFrame qf.pfL.vp (by with_reducible assumption) (by with_reducible assumption)
    hrequirePortfolioIm_1, hrequirePortfolioIm_1_1, hstack.mono (by omega)⟩
end Percolator.Verify.AbstractMode4BothImCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMode4BothImCore."
