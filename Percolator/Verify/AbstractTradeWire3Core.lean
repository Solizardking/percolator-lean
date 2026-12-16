import Percolator.Verify.AbstractTradeWire3Flow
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
section QuadRules2
variable {Q : TQuad} {s s' t x : SvmState} {b : Bool} {c : UInt64}
private theorem fee_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditTradeFee Q.d Q.m c s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' c.toNat := by
  obtain ⟨vd, vm, vl, dm, dl, ml⟩ := qf.pfL
  have vr := qf.pfS.vp
  have dr := qf.pfS.dp
  have mr := qf.pfS.mp
  unfold creditTradeFee at run
  svm_symexec run 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have drewards : (Dex.read s₂ Q.d).totalRewards = (Dex.read s Q.d).totalRewards := by svm_pres_close
  have enough : c.toNat ≤ (Dex.read s Q.d).totalCapital.toNat := hsub
  have noWrap : (Dex.read s Q.d).totalRewards.toNat + c.toNat < 2 ^ 64 := by rwa [← drewards]
  have read : Dex.read s' Q.d = { Dex.read s Q.d with
      totalCapital := (Dex.read s Q.d).totalCapital - c, totalRewards := (Dex.read s₂ Q.d).totalRewards + c } := by
    svm_struct_update
  have hd : DexPres (Dex.read s Q.d) (Dex.read s' Q.d) := by
    rw [read, drewards]
    refine ⟨rfl, rfl, rfl, rfl, fun inv => ?_⟩
    unfold DexBucketsConserved at inv ⊢
    dsimp only
    rw [u64_sub_toNat enough, u64_add_toNat noWrap]
    omega
  have hm : MktPres (Market.read s Q.m) (Market.read s' Q.m) := by
    rw [show Market.read s' Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    rw [show Market.read s' Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl⟩
  have left : PortfolioHeader.read s' (Q.p true) = PortfolioHeader.read s (Q.p true) := by svm_struct_update
  have right : PortfolioHeader.read s' (Q.p false) = PortfolioHeader.read s (Q.p false) := by svm_struct_update
  refine ⟨QR.liftDM qf high hd hm hBD frame, ?_⟩
  unfold TradeCreditFlow
  rw [read, left, right]
  dsimp only
  rw [toNat_sub_eq enough]
  omega
private theorem feePair_flow {α : Type} {fee : UInt64} {k : SolanaM α} {r : α}
    (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let left ← PortfolioHeader.get_capital (Q.p true)
      let right ← PortfolioHeader.get_capital (Q.p false)
      SolanaM.require (left >= fee && right >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital (Q.p true) (left - fee)
      PortfolioHeader.set_capital (Q.p false) (right - fee)
      creditTradeFee Q.d Q.m (← checkedAdd64 fee fee)
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧ AK Q s t ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s t 0 ∧ k t = .ok r s' := by
  svm_symexec h 7 using [setCap_flow, fee_flow]
  refine ⟨_, hframe.weaken ?_, hstack, by quad_chain, by quad_chain, ?_, h⟩
  · exact fun _ h => by simpa only [or_self, or_false, false_or] using h
  · flow_close
private theorem mktWrite_qrule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧
      AK Q s t ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false) s t 0 ∧ k t = .ok r s' := by
  obtain ⟨hvD, hv, -, hd, -⟩ := qf.pfL
  svm_symexec h 6
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have hDex : Dex.read s₆ Q.d = Dex.read s Q.d := by svm_struct_update
  have hMP : MktPres (Market.read s Q.m) (Market.read s₆ Q.m) := by
    rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun inv => ⟨hL, hS, inv.2.2⟩⟩
  have hBD : (Market.read s₆ Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s₆ Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl⟩
  have ⟨f, st, q, ak⟩ := QR.liftDM qf hHi (hDex ▸ DexPres.refl _) hMP hBD frame
  have credit := market_flow qf hHi (MemBelowBoundOr.weaken (Nat.le_refl _)
    (by svm_wall_sub) writes.mem)
  exact ⟨s₆, f, st, q, ak, credit, h⟩
private theorem StepFrame.quad {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') (q : QR Q s s')
    (a : AK Q s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  ⟨f.toSymFrame, f.stack, q, a⟩
private theorem spread_qrule {qty px : UInt64} {clamp : Bool} (qf : Q.QF) (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 16 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  cases b
  all_goals
    unfold applyExecSpread at h
    svm_symexec +split h using [setCap_flow, addCap_flow]
  all_goals
    try subst hpost
    refine ⟨StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain), ?_⟩
    flow_close
/-- An `IM` check stays valid across a stack-only step that follows a framed run from `s`. -/
theorem PortImOk.glue {p slot : Ptr} (pf : PFrame Q.d Q.m p) (h : PortImOk t p slot)
    (hF : SymExec.SymFrame (fun _ => False) t s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (q : QR Q s t) : PortImOk s' p slot :=
  have ⟨hHdr, hLegs⟩ := portfolioReads pf.vp (MemBelowSpOr.read_eq_of_disj pf.vp pf.vp.1
    (Nat.le_trans q.descends hHi) (fun _ _ hF => hF) hF.mem)
  PortImOk.of_reads hHdr hLegs h
private theorem AK.found {b : Bool} {mid r : UInt64} (hRes : FirstRes (LegMatch s (Q.p b) mid) 0 r) (hLt : r < MAX_LEGS)
    (a : AK Q s x) : (Leg.read x (legPtrAt (Q.p b) r)).active ≠ 0 :=
  a b r (UInt64.lt_iff_toNat_lt.mp hLt) (hRes.active hLt)
private theorem PortImOk.free {t : SvmState} {slot : Ptr}
    (hfree : ∀ slot, PortImOk t (Q.p false) slot → PortImOk s' (Q.p false) slot)
    (h : PortImOk t (Q.p false) slot) : PortImOk s' (Q.p false) slot :=
  hfree slot h
/-- Package an accumulated quad-wall frame, the chained effect and a postcondition. -/
private theorem QR.out {W : Ptr → Prop} {k K : Nat} {X : Prop} (f : SymExec.SymFrame W s s') (st : StackStep s s' k)
    (q : QR Q s s') (hx : X) (hk : k ≤ K := by omega)
    (hW : ∀ x, W x → Q.W x := by exact fun _ h => by simpa only [or_self, or_false, false_or] using h) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' K ∧ QR Q s s' ∧ X :=
  ⟨⟨MemBelowBoundOr.weaken (Nat.le_refl _) hW f.mem, f.spLe, f.slotEq⟩, KernelSpecs.stackStep_mono st hk, q, hx⟩
private theorem bilat_qrule {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} (qf : Q.QF) (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (hActL : (Leg.read s (legPtrAt (Q.p true) slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt (Q.p false) slotS)).active ≠ 0) (hlo : 112 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur reqPos s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 112 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have room : StackRoom s 112 := ⟨hlo, hHi⟩
  obtain ⟨u, _, _, _, _, _, _, fr, long, short, rest⟩ := AbstractKernelInvPfl.reduction_prefix (room.mono (by decide)) h
  have before := fr.toSymFrame
  have available := fr.stack.room_after (need := 80) room
  unfold AbstractKernelInvPfl.reductionTail at rest
  svm_symexec rest using [mktWrite_qrule, debit_flow]
  all_goals
    try subst hpost
    first
      | refine ⟨StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain), ?_⟩
        flow_close
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
end QuadRules2
/-- `tradeCore`'s quad frame, effect, credit conservation, and IM postconditions. -/
private def TCSpec (Q : TQuad) (args : Ptr) (s s' : SvmState) : Prop :=
  SymExec.SymFrame Q.W s s' ∧ StackStep s s' 1056 ∧ QR Q s s' ∧
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' (Q.p true) s.slot ∧ PortImOk s' (Q.p false) s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' (Q.p false) s.slot)
section QuadCore
variable {Q : TQuad} {s s' : SvmState} {args : Ptr}
private theorem mode_ne {a b : UInt8} {P : Prop} (h : s.readU8 (args + TradeArgs.modeOff) = a)
    (hab : a ≠ b) : s.readU8 (args + TradeArgs.modeOff) = b → P :=
  fun hb => absurd (h.symm.trans hb) hab
open Lean Elab Tactic in
local elab "tradeCore_m23_tac" qf:ident hSp:ident hm:ident h:ident : tactic => do
  let (hpost, hframe, hstack) := (mkIdent `hpost, mkIdent `hframe, mkIdent `hstack)
  evalTactic (← `(tactic| (
    have hHi := ($hSp).2
    unfold tradeCore at $h:ident
    svm_symexec $h:ident using [step_kernelClock]
    replace $h:ident := oracleIte $h
    svm_symexec +split $h:ident using [findLeg_qrule, alloc_flow, settle_flow, sideCap_qrule, closeCap_frame,
      debit_flow, spread_qrule, marginReq_qrule, debitCapital_flow, fee_flow, premium_flow, credit_flow,
      requireIm_qrule, free_flow]
    all_goals
      try subst $hpost:ident
      first
        | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
        | exact AK.found (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
        | refine QR.out $hframe $hstack (by quad_chain) ⟨by flow_close, mode_ne $hm (by decide), fun _ => ?_⟩
          first
            | exact PortImOk.free (by with_reducible assumption) (by with_reducible assumption)
            | exact PortImOk.free (by with_reducible assumption) (PortImOk.glue ($qf).pfS
                (by with_reducible assumption) (by with_reducible assumption) hHi (by quad_chain))
        | rfl
        | svm_struct_update
        | svm_u64_arith)))
private theorem tradeCore_m2 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 2)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  tradeCore_m23_tac qf hSp hm h
private theorem tradeCore_m3 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  tradeCore_m23_tac qf hSp hm h
private theorem tradeCore_m0 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, oracle_qrule, alloc_flow, settle_flow, spread_qrule, postAdl_qrule,
    deriveAdl_frame, closeCap_frame, marginReq_qrule, feePair_flow, premium_flow, mktWrite_qrule,
    credit_flow, requireIm_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | refine QR.out hframe hstack (by quad_chain) ⟨by flow_close, fun _ => ⟨?_, by with_reducible assumption⟩,
          fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
        exact PortImOk.glue qf.pfL (by with_reducible assumption) (by with_reducible assumption) hHi
          (by quad_chain)
private theorem tradeCore_m1 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, findLeg_qrule, settle_flow, sideCap_qrule, bilat_qrule, spread_qrule,
    requireIm_qrule, free_flow]
  all_goals
    try subst hpost
    first
      | exact AK.found (by with_reducible assumption) hreq_2.1 (by quad_chain)
      | exact AK.found (by with_reducible assumption) hreq_2.2 (by quad_chain)
      | exact QR.out hframe hstack (by quad_chain)
          ⟨by flow_close, mode_ne hm (by decide),
            fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
private theorem tradeCore_quad (qf : Q.QF) (hSp : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  by_cases hm0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0 qf hSp hm0 h
  by_cases hm1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1 qf hSp hm1 h
  by_cases hm2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact tradeCore_m2 qf hSp hm2 h
  by_cases hm3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m3 qf hSp hm3 h
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec h using [step_kernelClock]
  cases h
end QuadCore
/-- A trade preserves the four accounts and the caller's live stack. -/
structure TradeStep (d m l r : Ptr) (s t : SvmState) (k : Nat) : Prop where
  effect : QR ⟨d, m, fun b => cond b l r⟩ s t
  frame : AccountFrameAuto.StepFrame (QuadWall d m l r) k s t
  credit : TradeCreditFlow d l r s t 0
section
variable {d m l r : Ptr} {s t u : SvmState} {k n : Nat}
theorem TradeStep.trans (a : TradeStep d m l r s t k) (b : TradeStep d m l r t u n) :
    TradeStep d m l r s u (k + n) :=
  ⟨a.effect.trans b.effect, a.frame.trans_same b.frame, by
    simpa only [Int.add_zero] using a.credit.trans b.credit⟩
theorem TradeStep.relax (a : TradeStep d m l r s t k) (h : k ≤ n) : TradeStep d m l r s t n :=
  { a with frame := a.frame.relax h }
theorem TradeStep.swap (a : TradeStep d m l r s t k) : TradeStep d m r l s t k :=
  ⟨⟨a.effect.dex, a.effect.mkt, a.effect.ps, a.effect.pl, a.effect.descends, a.effect.badDebt⟩,
    a.frame.weaken fun _ => QuadWall_symm, by
      have credit := a.credit
      unfold TradeCreditFlow at credit ⊢
      omega⟩
theorem TradeStep.badDebt (a : TradeStep d m l r s t k) : (Market.read t m).buffer = (Market.read s m).buffer ∧
    (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid :=
  a.effect.badDebt
theorem TradeStep.ofStack (qf : QuadFrame d m l r) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s t (fun _ => False)) (stack : StackStep s t k) (slot : t.slot = s.slot) :
    TradeStep d m l r s t k :=
  have ⟨hd, hm, hHdrL, hHdrR, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hi mem
  ⟨⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, stack.2, hm ▸ ⟨rfl, rfl⟩⟩,
    ⟨mem.weaken (Nat.le_refl _) fun _ => False.elim, stack, slot⟩, by
      unfold TradeCreditFlow
      rw [hd, hHdrL, hHdrR]
      omega⟩
end
theorem tradeCore_spec {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hSp : StackRoom s 1056) (h : tradeCore d m pL pS args s = .ok () s') : TradeStep d m pL pS s s' 1056 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) → PortImOk s' pS s.slot) :=
  have ⟨f, st, q, cr, h0, h23⟩ := tradeCore_quad (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hSp h
  ⟨⟨q, .of_symexec f st, cr⟩, h0, h23⟩
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
