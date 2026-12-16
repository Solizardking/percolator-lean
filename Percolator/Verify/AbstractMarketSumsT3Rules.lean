import Percolator.Verify.AbstractMarketSumsT1
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedCoreLiveOpsDischarge
namespace Percolator.Verify.AbstractMarketSumsT3Rules
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open AbstractMarketSumsTransport AbstractMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
variable {d m p q : Ptr} {s s' t : SvmState}
structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
theorem Quad.QF.pfb {Q : Quad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
variable {Q : Quad} {b : Bool}
export TypedCoreLiveOpsDischarge.FinancialTrade (oracle_rule oracle_ite postAdl_rule marginReq_rule sideCap_rule)
theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f
/-- Stack-only steps leave both the DEX and the market credit untouched. -/
theorem md_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : MktDelta s s' d m := stack_mktDelta pf (f.to_memStackOr hHi)
/-- A write confined to portfolio memory leaves both credits untouched. -/
theorem md_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : MktDelta s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))
/-- `MktDelta` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := MktDelta s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
theorem Md.of_pair {k : Nat} {d m : Ptr} (h : StackStep s s' k ∧ MktDelta s s' d m) :
    StackStep s s' k ∧ Md s s' d m := ⟨h.1, h.2, h.1.2⟩
@[local svm_symexec_rule]
theorem step_clock {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ Md s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have st : StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, ⟨md_pfl (qf.pfb b) hHi mem, st.2⟩, hi⟩
theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb b) i hi s s' h
  exact ⟨PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb b) hi h).2.2.2.2.2.2.1, .of_reads hd hm⟩
theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    StackStep s s' 56 ∧ Md s s' d m :=
  Md.of_pair ⟨(settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack, settleAndRefreshLeg_mktDelta pf hi ⟨lo, hHi⟩ h⟩
theorem md_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    MktDelta s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))
theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, .of_reads rfl rfl⟩)
      | (refine ⟨hstack, ?_⟩
         obtain ⟨vd, vm, -, dm, -⟩ := pf
         have hd : Dex.read s' Q.d = Dex.read s Q.d := by svm_struct_update
         rw [MktDelta, hd, show Market.read s' Q.m = _ from by svm_struct_update]
         simp only [mc])
theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩
theorem sf_md (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : StackStep s s' k ∧ MktDelta s s' d m :=
  ⟨f.stack, md_wall pf hHi hW f.toSymFrame⟩
theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_md (qf.pfb b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb b) x) (pfl_wall (qf.pfb !b) x)) (by svm_step_compose)
theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, ?_⟩
  have hr : s₂.readU64 (Q.d + Dex.totalRewardsOff) = s.readU64 (Q.d + Dex.totalRewardsOff) := by svm_pres_close
  have ha : s₁.readU64 (Q.m + Market.rewardAccruedOff) = s.readU64 (Q.m + Market.rewardAccruedOff) := by
    svm_pres_close
  rw [hr] at hadd_1 hs₃
  rw [ha] at hadd hs₂
  rw [MktDelta, show Dex.read s' Q.d = _ from by svm_struct_update,
    show Market.read s' Q.m = _ from by svm_struct_update]
  have e1 : s.readU64 (Q.d + Dex.totalRewardsOff) = (Dex.read s Q.d).totalRewards := rfl
  have e2 : s.readU64 (Q.m + Market.rewardAccruedOff) = (Market.read s Q.m).rewardAccrued := rfl
  rw [e1] at hadd_1
  rw [e2] at hadd
  simp only [dexMarketCredit, mc, e1, e2, u64_add_toNat hadd_1, u64_add_toNat hadd]
  omega
theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 :=
  have ⟨hFresh, _⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, _⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1⟩
theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩
theorem credit_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    simp only [MktDelta, c.rd, c.rm, mc]⟩
theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    simp only [MktDelta, c.rd, c.rm, mc]⟩
theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, StackStep s t 0 ∧ Md s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, ?_, h⟩
  refine ⟨?_, hstack.2⟩
  rw [MktDelta, show Dex.read s₆ Q.d = _ from by svm_struct_update,
    show Market.read s₆ Q.m = _ from by svm_struct_update]
  simp only [mc, dexMarketCredit]
theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m :=
  Md.of_pair ⟨(setCap_sf qf h).2, md_wall (qf.pfb b) hHi (pfl_wall (qf.pfb b)) (setCap_sf qf h).1⟩
theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨u, _, _, _, _, _, _, fr, _, _, tail⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : StackRoom s 32) h
  obtain ⟨t1, st1, md1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold StackStep at f1 st1
  obtain ⟨sd1, md2⟩ := debit_rule qf hi (by omega) (by omega) d1
  unfold StackStep at sd1
  obtain ⟨sd2, md3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  have m0 : MktDelta s u Q.d Q.m := stack_mktDelta qf.pfL (fr.to_memStackOr hHi)
  unfold StackStep at sd2
  refine ⟨?_, ((m0.trans md1.1).trans md2.1).trans md3.1⟩
  unfold StackStep
  omega
end Percolator.Verify.AbstractMarketSumsT3Rules
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsT3Rules."
