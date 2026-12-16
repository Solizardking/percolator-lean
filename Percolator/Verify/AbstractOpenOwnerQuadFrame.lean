/-
  Percolator.Verify.AbstractOpenOwnerQuadFrame — Quad-frame owner and band-field
  preservation primitives (`OwnersKept`, `OwnerQuad`, `owner*Q`) for bilateral trade.
-/
import Percolator.Verify.AbstractOpenOwnerBandFrame
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerQuadFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractCoreLiveRules AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore
open AbstractOpenOwnerBandFrame

def OwnersKept (l r : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t l).owner = (PortfolioHeader.read s l).owner ∧
  (PortfolioHeader.read t r).owner = (PortfolioHeader.read s r).owner

theorem OwnersKept.refl (l r : Ptr) (s : SvmState) : OwnersKept l r s s := ⟨rfl, rfl⟩

theorem OwnersKept.trans {l r : Ptr} {s t u : SvmState}
    (first : OwnersKept l r s t) (second : OwnersKept l r t u) : OwnersKept l r s u :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

theorem OwnersKept.swap {l r : Ptr} {s t : SvmState}
    (kept : OwnersKept l r s t) : OwnersKept r l s t := ⟨kept.2, kept.1⟩

theorem ownersKept_of_frame {d m l r : Ptr} {s t : SvmState} {W : Ptr → Prop}
    (qf : QuadFrame d m l r) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (frame : SymExec.SymFrame W s t)
    (avoid : ∀ p, p = l ∨ p = r → ∀ x, inSpan (p + PortfolioHeader.ownerOff) 32 x → ¬ W x) :
    OwnersKept l r s t := by
  have kept (p : Ptr) (valid : SpanValid p PflOff.size) (choice : p = l ∨ p = r) :
      (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner := by
    change readPubkey t (p + PortfolioHeader.ownerOff) = readPubkey s (p + PortfolioHeader.ownerOff)
    have field := (valid.mono (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat)).field_noWrap
      (off := PortfolioHeader.ownerOff) (w := 32) (by decide)
    exact frame.readPubkey_preserved (by omega) field.2.1 (avoid p choice)
  exact ⟨kept l qf.pfL.vp (.inl rfl), kept r qf.pfS.vp (.inr rfl)⟩

theorem ownersKept_lift {d m l r : Ptr} {s t : SvmState} {k : Nat}
    (qf : QuadFrame d m l r) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (own : (PortfolioHeader.read t l).owner = (PortfolioHeader.read s l).owner)
    (frame : AccountFrameAuto.StepFrame (TriWall d m l) k s t) :
    SymExec.SymFrame (QuadWall d m l r) s t ∧ StackStep s t k ∧ OwnersKept l r s t := by
  have other := (pfl_unchanged_of_memBelowSpOr qf high frame.mem).1
  exact ⟨frame.toSymFrame.weaken (fun _ hit => hit.elim Or.inl
    (fun hit => hit.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))),
    frame.stack, own, congrArg PortfolioHeader.owner other⟩

theorem ownerFindLeg {s t : SvmState} {α : Type} {p mid : Ptr}
    {f : UInt64 → SolanaM α} {a : α}
    (run : (findLegLoop p mid 0 >>= f) s = .ok a t) :
    ∃ i, FirstRes (LegMatch s p mid) 0 i ∧ f i s = .ok a t := by
  obtain ⟨i, u, find, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, found⟩ := findLegLoop_spec p mid 0 i s u find
  exact ⟨i, found, rest⟩

abbrev ownerOracleIte := @AbstractCoreLiveRules.oracle_ite

structure OwnerQuad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr

abbrev OwnerQuad.Frame (Q : OwnerQuad) := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
abbrev OwnerQuad.Wall (Q : OwnerQuad) := QuadWall Q.d Q.m (Q.p true) (Q.p false)

theorem OwnerQuad.oriented {Q : OwnerQuad} (qf : Q.Frame) (b : Bool) :
    QuadFrame Q.d Q.m (Q.p b) (Q.p !b) := by
  cases b
  · exact qf.swap
  · exact qf

theorem ownerOrient {Q : OwnerQuad} {b : Bool} {s t : SvmState} {k : Nat}
    (step : SymExec.SymFrame (QuadWall Q.d Q.m (Q.p b) (Q.p !b)) s t ∧
      StackStep s t k ∧ OwnersKept (Q.p b) (Q.p !b) s t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t k ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  cases b
  · refine ⟨step.1.weaken ?_, step.2.1, step.2.2.swap⟩
    unfold OwnerQuad.Wall QuadWall
    simp only [Bool.not_false]
    rintro x (hit | hit | hit | hit)
    · exact Or.inl hit
    · exact Or.inr (Or.inl hit)
    · exact Or.inr (Or.inr (Or.inr hit))
    · exact Or.inr (Or.inr (Or.inl hit))
  · exact step

theorem ownerAllocQ {Q : OwnerQuad} {b : Bool} {key mid i : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot (Q.p b) key mid s = .ok i t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m ∧ i.toNat < 8 := by
  have o := OwnerQuad.oriented qf b
  obtain ⟨bound, _, header, _, _, mem, stackEq, slot⟩ := findOrAllocLegSlot_pres o.pfL key mid run
  have lifted := ownerOrient (Q := Q) (b := b) (ownersKept_lift o high
    (congrArg PortfolioHeader.owner header)
    ⟨mem.weaken (Nat.le_refl _) (fun _ => Or.inr ∘ Or.inr),
      PeelFrameAuto.StackStep.of_sp_eq 0 stackEq, slot⟩)
  have market := Market.read_eq_of_mem_agree o.pfL.vm
    (mem.read_eq_of_disj o.pfL.vm o.pfL.vm.1 high fun _ hx hp => not_inSpan_of_spansDisjoint o.pfL.mp hp hx)
  exact ⟨lifted.1, lifted.2.1, lifted.2.2,
    congrArg (fun M : Market => (M.markPrice, M.imBps, M.mmBps)) market, bound⟩

theorem ownerSettleQ {Q : OwnerQuad} {b : Bool} {i cur result : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 56 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok result t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 56 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m := by
  have o := OwnerQuad.oriented qf b
  have kept := ownerOrient (ownersKept_lift o high (openSettlementSettleOwner o.pfL hi run ⟨low, high⟩).1
    (settleAndRefreshLeg_frame o.pfL hi ⟨low, high⟩ run))
  exact ⟨kept.1, kept.2.1, kept.2.2,
    bandFields_of_ownerKeep o.pfL ((bandOwnerSettle o.pfL hi).run (fun _ => ⟨low, high⟩) run).2⟩

theorem ownerRawQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {side : Option UInt8}
    {s t : SvmState} (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : rawLegOp Q.m (Q.p b) i raw cur side s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m := by
  have o := OwnerQuad.oriented qf b
  obtain ⟨_, _, _, ctx, _⟩ := rawLeg_effect (side := side) o.pfL hi ⟨low, high⟩ run
  have kept := ownerOrient (ownersKept_lift o high (openRawLegOwner o.pfL hi ⟨low, high⟩ run).1
    ((rawLeg_frame o.pfL hi ⟨low, high⟩ run).weaken (W₂ := TriWall Q.d Q.m (Q.p b)) fun _ => Or.inr))
  exact ⟨kept.1, kept.2.1, kept.2.2,
    by simpa only [BandFields] using congrArg (fun M : Market => (M.markPrice, M.imBps, M.mmBps)) ctx.rm⟩

theorem ownerDebitQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m :=
  ownerRawQ (side := none) qf hi low high run

theorem ownerCreditQ {Q : OwnerQuad} {b : Bool} {i raw cur : Ptr} {side : UInt8} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 40 ∧
      OwnersKept (Q.p true) (Q.p false) s t ∧ BandFields t Q.m = BandFields s Q.m :=
  ownerRawQ (side := some side) qf hi low high run

theorem ownerFreeQ {Q : OwnerQuad} {b : Bool} {i : Ptr} {s t : SvmState}
    (qf : Q.Frame) (hi : i.toNat < 8) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freeLegIfEmpty (Q.p b) i s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have o := OwnerQuad.oriented qf b
  obtain ⟨_, _, header, _, _, mem, stackEq, slot⟩ := freeLegIfEmpty_pres o.pfL hi run
  exact ownerOrient (ownersKept_lift o high (congrArg PortfolioHeader.owner header)
    ⟨mem.weaken (Nat.le_refl _) (fun _ => Or.inr ∘ Or.inr),
      PeelFrameAuto.StackStep.of_sp_eq 0 stackEq, slot⟩)

theorem ownerRuleOf {W : Ptr → Prop} {k : Nat} {s t : SvmState}
    (frame : AccountFrameAuto.StepFrame W k s t) :
    SymExec.SymFrame W s t ∧ StackStep s t k := ⟨frame.toSymFrame, frame.stack⟩

theorem ownerClock {α : Type} {f : UInt64 → SolanaM α} {a : α} {s t : SvmState}
    (room : StackRoom s 41) (run : (Core.Kernels.getClockSlot >>= f) s = .ok a t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ f s.slot u = .ok a t := by
  obtain ⟨slot, u, clock, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  exact ⟨u, ⟨mem, stack.2, slotEq⟩, stack, rest⟩

theorem ownerRequireImQ {Q : OwnerQuad} {b : Bool} {ctx cur : Ptr} {s t : SvmState}
    (qf : Q.Frame) (low : 320 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : requirePortfolioIm (Q.p b) ctx cur s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 320 := by
  have fresh := (AbstractTradeAndLiqSpecs.requirePortfolioIm_header run).1
  obtain ⟨step, _⟩ := checkAllLegsFreshLoop_stepB (OwnerQuad.oriented qf b).pfL ctx cur 0 true ⟨low, high⟩ fresh
  exact ⟨⟨step.2.1, step.1.2, step.2.2⟩, step.1⟩

theorem ownerDexMarket {Q : OwnerQuad} {s t : SvmState} {k : Nat}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (frame : SymExec.SymFrame (DexMktWall Q.d Q.m) s t) (stack : StackStep s t k) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t k ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  refine ⟨frame.weaken (fun _ hit => hit.elim Or.inl (Or.inr ∘ Or.inl)), stack,
    ownersKept_of_frame qf high frame fun p choice x hx => ?_⟩
  have avoids {p' : Ptr} (pf : PFrame Q.d Q.m p') (hx' : inSpan (p' + PortfolioHeader.ownerOff) 32 x) :
      ¬ DexMktWall Q.d Q.m x := by
    have whole := pf.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx'
    exact fun hit => hit.elim (not_inSpan_of_spansDisjoint pf.dp whole) (not_inSpan_of_spansDisjoint pf.mp whole)
  exact choice.elim (fun e => avoids qf.pfL (e ▸ hx)) (fun e => avoids qf.pfS (e ▸ hx))

theorem ownerFeeQ {Q : OwnerQuad} {c : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditTradeFee Q.d Q.m c s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  unfold creditTradeFee at run
  svm_symexec run
  have ⟨frame, stack⟩ : SymExec.SymFrame (DexMktWall Q.d Q.m) s t ∧ StackStep s t 0 := by
    apply ownerRuleOf
    unfold DexMktWall
    svm_step_compose
  exact ownerDexMarket qf high frame stack

theorem ownerSetCapQ {Q : OwnerQuad} {b : Bool} {c : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) c s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have pf := (OwnerQuad.oriented qf b).pfL
  have header := (PortfolioHeader.read_after_set_capital _ _ _ _ (pf.vp.mono (by decide)) run).1
  exact ownerOrient (ownersKept_lift (OwnerQuad.oriented qf b) high (by simp only [header])
    (((AccountFrameAuto.StepFrame.of_storeU64 run).to_region pf.vp (by decide)).weaken (by
      unfold TriWall
      svm_wall_sub)))

theorem ownerAddCapQ {Q : OwnerQuad} {b : Bool} {c result : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (PortfolioHeader.add_capital (Q.p b) c) s = .ok result t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have pf := (OwnerQuad.oriented qf b).pfL
  obtain ⟨header, _, _, _, _⟩ :=
    PortfolioHeader.read_after_add_capital _ _ _ _ _ (pf.vp.mono (by decide)) run
  exact ownerOrient (ownersKept_lift (OwnerQuad.oriented qf b) high
    (by simpa only using congrArg PortfolioHeader.owner header)
    (((AccountFrameAuto.StepFrame.of_addU64AtErr run).to_region pf.vp (by decide)).weaken (by
      unfold TriWall
      svm_wall_sub)))

theorem ownerPremiumQ {Q : OwnerQuad} {qty price mark oi : Ptr} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : updatePremiumEwma Q.m qty price mark oi s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 0 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have ⟨frame, stack⟩ : SymExec.SymFrame (SymExec.WSpan (Q.m + Market.premiumEwmaOff) 8) s t ∧
      StackStep s t 0 := by
    unfold updatePremiumEwma at run
    svm_symexec +split run
    all_goals first | exact ownerRuleOf (.of_eq hpost _ _) | exact ownerRuleOf (by svm_step_compose)
  have vm := qf.pfL.vm
  exact ownerDexMarket qf high (frame.weaken (by
    unfold DexMktWall
    svm_wall_sub)) stack

theorem ownerMarketWriteQ {Q : OwnerQuad} {oiL oiS rawL rawS adlL adlS : Ptr}
    {α : Type} {f : SolanaM α} {a : α} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rawL
      Market.set_rawBasisShort Q.m rawS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      f) s = .ok a t) :
    ∃ u, SymExec.SymFrame Q.Wall s u ∧ StackStep s u 0 ∧
      OwnersKept (Q.p true) (Q.p false) s u ∧ BandFields u Q.m = BandFields s Q.m ∧ f u = .ok a t := by
  have vm := qf.pfL.vm
  svm_symexec run 6
  obtain ⟨frame, stack, own⟩ := ownerDexMarket qf high
    ((hframe.weaken (by svm_wall_sub)).weaken fun _ => Or.inr) hstack
  refine ⟨_, frame, stack, own, ?_, run⟩
  apply bandFields_frame qf.pfL high hframe
  intro x hx hw
  rcases hx with hx | hx | hx
  all_goals svm_frame_arith

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerQuadFrame."
end Percolator.Verify.AbstractOpenOwnerQuadFrame
