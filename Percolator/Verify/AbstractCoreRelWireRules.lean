import Percolator.Verify.AbstractCoreRelWireLaw
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.AbstractCoreSpecDefs
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: symbolic-execution rules for the trade kernels

Every primitive the trade kernels are built from, as a rule of the form
`StackStep s s' k ∧ LawMd s s' d m`, where `LawMd` says the step keeps the delta of every lawful
measure and never raises the stack pointer. Rules that touch only stack or portfolio memory need no
law. The others consult one field each (`settle`, `premium`, `tradeFee`, `book`).
-/

namespace Percolator.Verify.AbstractCoreRelWireRules

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
open AbstractCoreRelWireBase AbstractCoreRelWireLaw

variable {L : Meas} {d m p q : Ptr} {s s' t : SvmState}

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
    (f : SymExec.SymFrame (fun _ => False) s s') : Delta L s s' d m := stack_delta pf (f.to_memStackOr hHi)

/-- A write confined to portfolio memory leaves both credits untouched. -/
theorem md_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : Delta L s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))

/-- `Delta L` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (L : Meas) (s s' : SvmState) (d m : Ptr) : Prop := Delta L s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

/-- A kernel step that keeps the delta of every lawful measure. The explicit binders let rules be
used by `svm_symexec`, which cannot infer an implicit measure. -/
def LawMd (s s' : SvmState) (d m : Ptr) : Prop := ∀ (L : Meas), SumLaw L → Md L s s' d m

/-- A step that moves neither record keeps every delta. -/
theorem LawMd.of_reads {k : Nat} (st : StackStep s s' k) (hd : Dex.read s' d = Dex.read s d)
    (hm : Market.read s' m = Market.read s m) : StackStep s s' k ∧ LawMd s s' d m :=
  ⟨st, fun _ _ => ⟨.of_reads hd hm, st.2⟩⟩

theorem LawMd.of_delta {k : Nat} (st : StackStep s s' k) (h : ∀ L, SumLaw L → Delta L s s' d m) :
    StackStep s s' k ∧ LawMd s s' d m := ⟨st, fun L law => ⟨h L law, st.2⟩⟩

export Percolator.Verify.AbstractCoreSpecDefs (step_clock)
attribute [local svm_symexec_rule] step_clock

theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ LawMd s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have st : StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, fun _ _ => ⟨md_pfl (qf.pfb b) hHi mem, st.2⟩, hi⟩

theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    StackStep s s' 0 ∧ LawMd s s' Q.d Q.m := by
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb b) i hi s s' h
  exact LawMd.of_reads (PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb b) hi h).2.2.2.2.2.2.1) hd hm

theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    StackStep s s' 56 ∧ LawMd s s' d m :=
  LawMd.of_delta (settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack fun _ law => law.settle pf hi ⟨lo, hHi⟩ h

theorem md_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    Delta L s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))

theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ LawMd s s' Q.d Q.m := by
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact LawMd.of_reads (StackStep.refl _ _) rfl rfl)
      | (obtain ⟨vd, vm, -, dm, -⟩ := pf
         have hd : Dex.read s' Q.d = Dex.read s Q.d := by svm_struct_update
         refine LawMd.of_delta hstack fun L law => ?_
         rw [Delta, hd, show Market.read s' Q.m = _ from by svm_struct_update]
         exact congrArg (L.dv _ + ·) (law.premium _ _).symm)

theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩

theorem sf_md (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : StackStep s s' k ∧ LawMd s s' d m :=
  ⟨f.stack, fun _ _ => ⟨md_wall pf hHi hW f.toSymFrame, f.stack.2⟩⟩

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
    StackStep s s' 16 ∧ LawMd s s' Q.d Q.m := by
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_md (qf.pfb b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb b) x) (pfl_wall (qf.pfb !b) x)) (by svm_step_compose)

theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ LawMd s s' Q.d Q.m := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine LawMd.of_delta hstack fun L law => ?_
  have hr : s₂.readU64 (Q.d + Dex.totalRewardsOff) = s.readU64 (Q.d + Dex.totalRewardsOff) := by svm_pres_close
  have ha : s₁.readU64 (Q.m + Market.rewardAccruedOff) = s.readU64 (Q.m + Market.rewardAccruedOff) := by
    svm_pres_close
  rw [hr] at hadd_1 hs₃
  rw [ha] at hadd hs₂
  rw [Delta, show Dex.read s' Q.d = _ from by svm_struct_update,
    show Market.read s' Q.m = _ from by svm_struct_update]
  exact law.tradeFee (Dex.read s Q.d) (Market.read s Q.m) c hsub hadd_1 hadd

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
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : StackStep s s' 40 ∧ LawMd s s' Q.d Q.m :=
  LawMd.of_delta (TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack
    fun _ law => raw_delta law (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h

theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : StackStep s s' 40 ∧ LawMd s s' Q.d Q.m :=
  LawMd.of_delta (TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack
    fun _ law => raw_delta law (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h

theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, StackStep s t 0 ∧ LawMd s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, fun L law => ⟨?_, hstack.2⟩, h⟩
  rw [Delta, show Dex.read s₆ Q.d = _ from by svm_struct_update,
    show Market.read s₆ Q.m = _ from by svm_struct_update]
  exact congrArg (L.dv _ + ·) (law.book _ _ _ _ _ _ _ (Market.read s Q.m).activeLegs).symm

theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : StackStep s s' 0 ∧ LawMd s s' Q.d Q.m :=
  ⟨(setCap_sf qf h).2, fun _ _ =>
    ⟨md_wall (qf.pfb b) hHi (pfl_wall (qf.pfb b)) (setCap_sf qf h).1, (setCap_sf qf h).2.2⟩⟩

theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ LawMd s s' Q.d Q.m := by
  obtain ⟨u, _, _, _, _, _, _, fr, _, _, tail⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : StackRoom s 32) h
  obtain ⟨t1, st1, md1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold StackStep at f1 st1
  obtain ⟨sd1, md2⟩ := debit_rule qf hi (by omega) (by omega) d1
  unfold StackStep at sd1
  obtain ⟨sd2, md3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  unfold StackStep at sd2
  refine ⟨?_, fun L law => ⟨(((stack_delta qf.pfL (fr.to_memStackOr hHi)).trans (md1 L law).1).trans
    (md2 L law).1).trans (md3 L law).1, ?_⟩⟩
  · unfold StackStep
    omega
  · omega

end Percolator.Verify.AbstractCoreRelWireRules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireRules."
