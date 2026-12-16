import Percolator.Verify.AbstractOpenStepHandoff

/-!
# Sub-trades of the netted core (mode 4)

`tradeNettedCore` runs up to three `tradeCore` sub-trades on a stack-allocated argument block. Each
sub-trade inherits `tradeCore_fill_both` and keeps the block's exec price.
-/

namespace Percolator.Verify.AbstractOpenStepNet
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractOpenStepDefs Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractOpenStepHandoff

private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f

private theorem findLeg_rule {s s' : SvmState} {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩

theorem legCloseCapU64_frame {m p mid : Ptr} {side : UInt8} {r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCapU64 m p mid side s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem readU64_eq_of_memBelowSpOr {d m fL fS sub : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m fL fS)) :
    (TradeArgs.read t sub).execPrice = (TradeArgs.read s sub).execPrice := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOff : (sub + TradeArgs.execPriceOff).toNat = sub.toNat + 24 := by
    have h24 : TradeArgs.execPriceOff.toNat = 24 := rfl
    rw [UInt64.toNat_add, h24, Nat.mod_eq_of_lt (by omega)]
  have hHi := qf.pfL.vd.1
  have hHm := qf.pfL.vm.1
  have hHl := qf.pfL.vp.1
  have hHs := qf.pfS.vp.1
  exact readU64_eq_of_mem_agree (by omega) fun x hx => hMem x fun hbad => by
    unfold inSpanNat at hx
    rcases hbad with hlt | hd | hd | hd | hd
    · omega
    all_goals exact absurd hd.1 (by omega)

theorem tradeCore_preserves_subPx {d m fL fS sub : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 3368)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m fL fS sub s = .ok () t) :
    (TradeArgs.read t sub).execPrice = (TradeArgs.read s sub).execPrice :=
  readU64_eq_of_memBelowSpOr qf hSubLo hSubHi (tradeDispatch_spec (mode := 0) true qf hSp h).1.frame.mem

private theorem netted_sub_lift {d m f1 f2 sub : Ptr} (qf : QuadFrame d m f1 f2)
    {px q : UInt64} {cl : Bool} {s s0 s' : SvmState}
    (hSp : StackRoom s 3368) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hstack : StackStep s s0 0) (hMem : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s0 (fun _ => False))
    (hPx0 : s0.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff))
    (hPx : (TradeArgs.read s sub).execPrice = px) (hQ : s0.readU64 (sub + TradeArgs.qtyOff) = q)
    (hcl : (if s0.readU8 (sub + TradeArgs.modeOff) = 1 then s0.readU8 (sub + TradeArgs.allowWideCloseOff) == 0
      else true) = true ∨ (if s0.readU8 (sub + TradeArgs.modeOff) = 1 then
        s0.readU8 (sub + TradeArgs.allowWideCloseOff) == 0 else true) = cl)
    (hc : tradeCore d m f1 f2 sub s0 = .ok () s') :
    (InactiveLegsZeroPnl s f1 →
      TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
        (PortfolioSnap.ofState s f1) (PortfolioSnap.ofState s' f1) ∧ InactiveLegsZeroPnl s' f1) ∧
    (InactiveLegsZeroPnl s f2 →
      TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
        (PortfolioSnap.ofState s f2) (PortfolioSnap.ofState s' f2) ∧ InactiveLegsZeroPnl s' f2) ∧
    MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
    MemStackOr s s' (QuadWall d m f1 f2) ∧ StackStep s s' 1056 ∧
    (TradeArgs.read s' sub).execPrice = px := by
  have hSubMem := hMem.to_memStackOr (Nat.le_refl _)
  have hSpEq : s0.stackSp = s.stackSp := UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega)
  have hRm : StackRoom s0 3368 := StackRoom.of_sp_eq hSp hSpEq
  have hPx' : (TradeArgs.read s0 sub).execPrice = px := hPx0.trans hPx
  obtain ⟨_, _, _, _, hMk, hL1, hL2, hSnap1, hSnap2⟩ := pure_step_quad qf hSubMem
  obtain ⟨hF1, hF2, hM', hW', hStk'⟩ := tradeCore_fill_both (cl0 := cl) qf (hRm.mono (by decide)) hcl hc
  rw [hPx', show (TradeArgs.read s0 sub).qty = q from hQ, hMk, hSnap1] at hF1
  rw [hPx', show (TradeArgs.read s0 sub).qty = q from hQ, hMk, hSnap2] at hF2
  exact ⟨fun hc => hF1 (hc.of_legs_eq hL1), fun hc => hF2 (hc.of_legs_eq hL2),
    hMk ▸ hM', (hSubMem.weaken fun _ b => b.elim).trans_same hW', ⟨hSpEq ▸ hStk'.1, hSpEq ▸ hStk'.2⟩,
    (tradeCore_preserves_subPx qf hRm (hSpEq ▸ hSubLo) hSubHi hc).trans hPx'⟩

theorem netted_sub_eq {d m f1 f2 sub : Ptr} (qf : QuadFrame d m f1 f2)
    {md : UInt8} {q px : UInt64} {cl : Bool} {k : Unit → SolanaM Unit} {s t : SvmState}
    (hMd : md = 0 ∨ md = 2 ∨ md = 3)
    (hSp : StackRoom s 3368) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPx : (TradeArgs.read s sub).execPrice = px)
    (h : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m f1 f2 sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧
      (InactiveLegsZeroPnl s f1 →
        TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
          (PortfolioSnap.ofState s f1) (PortfolioSnap.ofState s' f1) ∧
        InactiveLegsZeroPnl s' f1) ∧
      (InactiveLegsZeroPnl s f2 →
        TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
          (PortfolioSnap.ofState s f2) (PortfolioSnap.ofState s' f2) ∧
        InactiveLegsZeroPnl s' f2) ∧
      MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
      MemStackOr s s' (QuadWall d m f1 f2) ∧ StackStep s s' 1056 ∧
      (TradeArgs.read s' sub).execPrice = px := by
  svm_symexec h 2
  obtain ⟨_, s', hc, hK⟩ := (bind_ok_iff ..).mp h
  have hMd2 : s₂.readU8 (sub + TradeArgs.modeOff) = md := by
    svm_frame_close
  have hne : s₂.readU8 (sub + TradeArgs.modeOff) ≠ 1 := fun e => by
    rcases hMd with rfl | rfl | rfl
    all_goals exact absurd (hMd2.symm.trans e) (by decide)
  exact ⟨s', hK, netted_sub_lift qf hSp hSubLo hSubHi hstack (by svm_frame_close) (by svm_frame_close) hPx
    (by svm_frame_close) (Or.inl (ite_eq_right hne)) hc⟩

theorem netted_sub_m1 {d m fB fS sub : Ptr} (qf : QuadFrame d m fB fS)
    {aw : UInt8} {q px : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState}
    (hSp : StackRoom s 3368) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPx : (TradeArgs.read s sub).execPrice = px)
    (h : (TradeArgs.set_mode sub 1 >>= fun _ => TradeArgs.set_allowWideClose sub aw >>= fun _ =>
      TradeArgs.set_qty sub q >>= fun _ => tradeCore d m fS fB sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧
      (InactiveLegsZeroPnl s fB →
        TradeFillEquityRule (Market.read s m) px (aw == 0) 1 q.toNat
          (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState s' fB) ∧ InactiveLegsZeroPnl s' fB) ∧
      (InactiveLegsZeroPnl s fS →
        TradeFillEquityRule (Market.read s m) px (aw == 0) 1 q.toNat
          (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState s' fS) ∧ InactiveLegsZeroPnl s' fS) ∧
      MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
      MemStackOr s s' (QuadWall d m fB fS) ∧ StackStep s s' 1056 ∧
      (TradeArgs.read s' sub).execPrice = px := by
  svm_symexec h 3
  obtain ⟨_, s', hc, hK⟩ := (bind_ok_iff ..).mp h
  have hAw3 : s₃.readU8 (sub + TradeArgs.allowWideCloseOff) = aw := by
    svm_frame_close
  have hMd3 : s₃.readU8 (sub + TradeArgs.modeOff) = 1 := by
    svm_frame_close
  obtain ⟨hFS, hFB, hMc, hWcs, hRest⟩ := netted_sub_lift (cl := (aw == 0)) qf.swap hSp hSubLo hSubHi hstack
    (by svm_frame_close) (by svm_frame_close) hPx (by svm_frame_close)
    (Or.inr ((ite_eq_left hMd3).trans (congrArg (fun w => w == 0) hAw3))) hc
  exact ⟨s', hK, hFB, hFS, hMc, quadWall_swap hWcs, hRest⟩

end Percolator.Verify.AbstractOpenStepNet

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepNet."