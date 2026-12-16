import Percolator.Verify.AbstractTradeWire3Settle
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
private theorem rawLeg_pres {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) (room : StackRoom s 40)
    (run : AbstractKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read t m) ∧ PflPres s t p ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s t (MktPflWall m p) ∧ StackStep s t 40 ∧ t.slot = s.slot := by
  obtain ⟨_, _, _, c, move⟩ := AbstractKernelInvPfl.rawLeg_effect pf hi room run
  have frame := AbstractKernelInvPfl.rawLeg_frame pf hi room run
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct c move
  exact ⟨c.rd, c.rm ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, pfl, active, other, frame.mem, frame.stack, frame.slotEq⟩
theorem creditLegRaw_pres {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (targetSide : UInt8) (rawAdd curSlot : UInt64) {s s' : SvmState}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () s') : Dex.read s' d = Dex.read s d ∧ MktPres
    (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧ (Leg.read s' (legPtrAt p slotIdx)).active =
    (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧ MemBelowSpOr s
    s' (MktPflWall m p) ∧ StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := some targetSide) pf hi hAct hSp h
theorem debitLegRaw_pres {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawSub curSlot : UInt64) {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (hSp : StackRoom s 40) (h : debitLegRaw m p slotIdx rawSub curSlot s = .ok () s') : Dex.read s' d = Dex.read s d ∧
    MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧ (Leg.read s' (legPtrAt p slotIdx)).active =
    (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧ MemBelowSpOr s
    s' (MktPflWall m p) ∧ StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := none) pf hi hAct hSp h
/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/
theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {bound : Nat} {s s' : SvmState}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' (fun _ => False)) : Dex.read s' d = Dex.read s d
    ∧ Market.read s' m = Market.read s m ∧ PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧ PortfolioHeader.read
    s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧ PflPres s s' pL ∧ PflPres s
    s' pS := by
  have hm := MemBelowBoundOr.to_memStackOr hHi h
  have clean {base width : Ptr} (hv : SpanValid base width) : AccMemUnchanged s s' base width :=
    hm.accMemUnchanged hv (fun _ _ => id)
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (clean qf.pfL.vd)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (clean qf.pfL.vm)
  obtain ⟨hHL, hLL⟩ := portfolioReads qf.pfL.vp (clean qf.pfL.vp)
  obtain ⟨hHS, hLS⟩ := portfolioReads qf.pfS.vp (clean qf.pfS.vp)
  exact ⟨hD, hM, hHL, hHS, hLL, hLS, PflPres.of_reads hHL hLL, PflPres.of_reads hHS hLS⟩
/-- Every active leg of `p` stays active from `s` to `s'`. -/
def LegsActKeep (p : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s' (legPtrAt p j)).active ≠ 0
theorem LegsActKeep.of_eq {p : Ptr} {s s' : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hA => by rwa [h j hj]
private theorem LegsActKeep.of_slot {p : Ptr} {s s' : SvmState} {i : UInt64} (hA : (Leg.read s' (legPtrAt p i)).active ≠
    0 ∨ (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hO : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hAct => by
  by_cases hji : j = i
  · subst hji
    exact hA.elim id fun hEq => hEq ▸ hAct
  · rwa [hO j hj hji]
/-- The accounts of a trade core run. The portfolios are indexed by `Bool` so that step rules can
name the portfolio they leave untouched. -/
structure TQuad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
/-- The four accounts of `Q` are pairwise disjoint. -/
abbrev TQuad.QF (Q : TQuad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
/-- The memory footprint of `Q`. -/
abbrev TQuad.W (Q : TQuad) : Ptr → Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false)
/-- Account-level effect of a run on a `TQuad`, with a descending stack pointer. -/
structure QR (Q : TQuad) (s s' : SvmState) : Prop where
  dex : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)
  mkt : MktPres (Market.read s Q.m) (Market.read s' Q.m)
  pl : PflPres s s' (Q.p true)
  ps : PflPres s s' (Q.p false)
  descends : s'.stackSp.toNat ≤ s.stackSp.toNat
  badDebt : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
    (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid
/-- Every active leg of both portfolios stays active. -/
def AK (Q : TQuad) (s s' : SvmState) : Prop := ∀ b, LegsActKeep (Q.p b) s s'
section QuadRel
variable {Q : TQuad} {s s' t : SvmState} {k : Nat} {b : Bool} {i cur : UInt64}
theorem QuadFrame.pfb (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
theorem QR.refl (Q : TQuad) (s : SvmState) : QR Q s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _, Nat.le_refl _, rfl, rfl⟩
theorem QR.trans (q1 : QR Q s t) (q2 : QR Q t s') : QR Q s s' :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps,
    Nat.le_trans q2.descends q1.descends, q2.badDebt.1.trans q1.badDebt.1, q2.badDebt.2.trans q1.badDebt.2⟩
theorem AK.refl (Q : TQuad) (s : SvmState) : AK Q s s := fun _ _ _ h => h
theorem AK.trans (q1 : AK Q s t) (q2 : AK Q t s') : AK Q s s' :=
  fun b j hj h => q2 b j hj (q1 b j hj h)
/-- A stack-only step after a run from `s0` (itself reached from `e`) leaves the run's effect unchanged. -/
theorem QR.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : QR Q s0 s' :=
  have ⟨hD, hM, _, _, _, _, hPL, hPS⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  q.trans ⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, hF.spLe, hM ▸ ⟨rfl, rfl⟩⟩
theorem AK.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (a : AK Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : AK Q s0 s' :=
  have ⟨_, _, _, _, hLL, hLS, _, _⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  a.trans fun b => b.casesOn (.of_eq hLS) (.of_eq hLL)
theorem AK.act {b : Bool} {i : UInt64} (h : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hi : i.toNat < 8)
    (a : AK Q s s') : (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  a b i hi h
/-- Lift a step confined to `d`, `m` and portfolio `b` to the quad. The other portfolio is untouched. -/
theorem QR.lift (qf : Q.QF) (b : Bool) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)) (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m))
    (hP : PflPres s s' (Q.p b)) (hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧ (Market.read s'
    Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid) (hMem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b)))
    (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) : SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧
    (LegsActKeep (Q.p b) s s' → AK Q s s') ∧ ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot := by
  cases b
  · have ⟨_, hL, hPL, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ h => QuadWall_symm (QuadWall.inSpan_to_quadL h), hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hPL, hP, hSt.2, hBD⟩, fun hA c => c.casesOn hA (.of_eq hL), hIm⟩
  · have ⟨_, hS, hPS, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ => QuadWall.inSpan_to_quadL, hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hP, hPS, hSt.2, hBD⟩, fun hA c => c.casesOn (.of_eq hS) hA, hIm⟩
/-- Lift a step writing only portfolio `b`'s account. -/
theorem QR.liftP (qf : Q.QF) (b : Bool) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) (stack : StackStep s s' 0) (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ (LegsActKeep (Q.p b) s s' → AK Q s s') ∧ ∀ slot, PortImOk
    s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have pf := qf.pfb b
  have hD := Dex.read_eq_of_mem_agree pf.vd (hMem.read_eq_of_disj pf.vd pf.vd.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have hM := Market.read_eq_of_mem_agree pf.vm (hMem.read_eq_of_disj pf.vm pf.vm.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm)
  QR.lift qf b hHi (hD ▸ DexPres.refl _) (hM ▸ MktPres.refl _) hP (hM ▸ ⟨rfl, rfl⟩)
    (hMem.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)) stack hSl
private theorem flow_lift (qf : Q.QF) (b : Bool) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (credit : PortfolioCreditDelta Q.d (Q.p b) s s') (mem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b))) :
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have other : PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
    cases b
    · exact (pfl_unchanged_of_memBelowSpOr qf.swap hHi mem).1
    · exact (pfl_unchanged_of_memBelowSpOr qf hHi mem).1
  unfold PortfolioCreditDelta at credit
  unfold TradeCreditFlow
  cases b
  all_goals
    simp only [Bool.not_false, Bool.not_true] at other
    rw [other]
    omega
private theorem credit_of_header (pf : PFrame Q.d Q.m (Q.p b)) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : PortfolioHeader.read s' (Q.p b) = PortfolioHeader.read s (Q.p b))
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) : PortfolioCreditDelta Q.d (Q.p b) s s' := by
  have dex := Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  unfold PortfolioCreditDelta
  rw [header, dex]
theorem flow_stack (qf : Q.QF) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  obtain ⟨hd, _, hl, hr, _⟩ := MemBelowBoundOr.quad_unchanged qf hi f.mem
  unfold TradeCreditFlow
  rw [hd, hl, hr]
  omega
/-! #### `svm_symexec` rules for the kernels called by `tradeCore` -/
theorem postAdl_qrule {q oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
theorem marginReq_qrule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
theorem sideCap_qrule {oi rM rL q r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
theorem requireIm_qrule {fc : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 ∧ PortImOk s' (Q.p b) cur :=
  have ⟨hFresh, hTot⟩ := AbstractTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, hAll⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩
theorem oracle_qrule {β : Type} {mk : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
/-- The optional oracle check before a join point is pure: skip it. -/
theorem oracleIte {β : Type} {c : Prop} [Decidable c] {mk : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_qrule h | exact h
theorem settle_flow {rr : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 56 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr s')
    : (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 56 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true)
    (Q.p false) s s' 0 :=
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge Q.d Q.m (Q.p b) i false
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, market⟩, noLoss⟩ :=
      settleAndRefreshLeg_core (qf.pfb b) hi cur false s s' rr rfl rfl rfl rfl ⟨lo, high⟩ loss winner run
    obtain ⟨sf, hsf, hb, hc⟩ := market.badDebt
    have hz : sf = 0 := hsf (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
    rw [ctx.rm, hb, hc, hz, minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
    exact ⟨rfl, rfl⟩
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := settleAndRefreshLeg_pres (qf.pfb b) hi cur active ⟨lo, high⟩ run
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b high hD hM hP hBD hMem hSt hSl
  ⟨⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩,
    flow_lift qf b high (settleAndRefreshLeg_credit (qf.pfb b) hi ⟨lo, high⟩ run)
      (settleAndRefreshLeg_frame (qf.pfb b) hi ⟨lo, high⟩ run).mem⟩
private theorem rawLeg_flow {side : Option UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : AbstractKernelInvPfl.rawLegOp Q.m (Q.p b) i raw cur side s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    obtain ⟨_, _, _, c, _⟩ := AbstractKernelInvPfl.rawLeg_effect (qf.pfb b) hi ⟨lo, high⟩ run
    rw [c.rm]
    exact ⟨rfl, rfl⟩
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := rawLeg_pres (qf.pfb b) hi active ⟨lo, high⟩ run
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b high (hD ▸ DexPres.refl _) hM hP hBD
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩, flow_lift qf b high (rawLeg_credit (qf.pfb b) hi ⟨lo, high⟩ run)
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr)⟩
theorem credit_flow {side : UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' 0 :=
  rawLeg_flow (side := some side) qf hi active lo high run
theorem debit_flow {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false)
    s s' 0 :=
  rawLeg_flow (side := none) qf hi active lo high run
theorem alloc_flow {key : Ptr} {mid : UInt64} (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') : (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s'
    ∧ AK Q s s' ∧ i.toNat < 8 ∧ (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0) ∧ TradeCreditFlow Q.d (Q.p true)
    (Q.p false) s s' 0 :=
  have ⟨hi, hA, hdr, hO, hP, hMem, hSp, hSl⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid run
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b high hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨⟨f, st, q, ak (.of_slot (.inl hA) hO), hi, hA⟩, flow_lift qf b high
    (credit_of_header (qf.pfb b) high hdr hMem) (hMem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr)⟩
theorem free_flow (qf : Q.QF) (hi : i.toNat < 8) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freeLegIfEmpty (Q.p b) i s = .ok () s') : (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ ∀ slot,
    PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot) ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have ⟨_, _, hdr, _, hP, hMem, hSp, hSl⟩ := freeLegIfEmpty_pres (qf.pfb b) hi run
  have ⟨f, st, q, _, hIm⟩ := QR.liftP qf b high hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨⟨f, st, q, hIm⟩, flow_lift qf b high
    (credit_of_header (qf.pfb b) high hdr hMem) (hMem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr)⟩
end QuadRel
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
