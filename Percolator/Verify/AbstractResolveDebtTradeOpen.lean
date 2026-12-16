import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeOpenTail
import Percolator.Verify.AbstractResolveDebtLegSlot
import LeanSVM.Verify.Hygiene
/-!
# Mode-0 `tradeCore` debt step from the one-time factorization (Issue #171)

`mode0_debt` re-derives the legacy `AbstractResolveDebtTradeOpen.mode0_debt` (identical statement)
from `tradeCore_open_run` and `open_tail_debt`: the compiled `tradeCore` is not unfolded here. Each
link of the chain is discharged by a per-kernel debt rule applied to that link's run equation.
-/
namespace Percolator.Verify.AbstractResolveDebtTradeOpen
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA AbstractResolveDebtTradeCoreB0
open AbstractExactCoreSpecTradeOpenStep AbstractResolveDebtTradeClose AbstractResolveDebtTradeOpenTail

/-- `tradeCore` mode 0 (open) is a `TradeDebtStep`, derived from `tradeCore_open_run` without
    unfolding `tradeCore`. Statement identical to the legacy `mode0_debt`. -/
theorem mode0_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨w, r⟩ := tradeCore_open_run qf room hm hKeyPtr rfl rfl rfl h
  have hHi := room.2
  have hiL := r.hiL
  have hiS := r.hiS
  have hSt0 : (Market.read s m).status = STATUS_ACTIVE := r.status
  have memOr := r.clock.2.1
  have hHi1 : w.s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := r.room1.2
  have hKeyS1 : readPubkey w.s1 mktKey = mk :=
    (ctx.read_pres (memOr.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hKeyA1 : readPubkey w.sA mktKey = mk := (readPubkey_after_alloc qf ctx hHi1 r.allocL).trans hKeyS1
  have dOr : TradeDebtStep pid c mk m pL pS s w.s1 := (stack_debt qf memOr r.clock.1.2).1
  obtain ⟨stA1, dA1, -, hActL1, hMkL1⟩ := alloc_debt_step qf hHi1 ctx.disjL ctx.nw hKeyS1 ctx.live r.allocL
  obtain ⟨stA2, dA2', -, hActS2, hMkS2⟩ :=
    alloc_debt_step qf.swap r.roomA.2 ctx.disjS ctx.nw hKeyA1 ctx.live r.allocS
  have dA2 := dA2'.swap
  have hL_A2 : Leg.read w.sB (legPtrAt pL w.slotL) = Leg.read w.sA (legPtrAt pL w.slotL) :=
    legs_eq_of_memStackOr_avoid qf.pfL
      ((findOrAllocLegSlot_pres qf.pfS mktKey _ r.allocS).2.2.2.2.2.1.to_memStackOr r.roomA.2)
      (fun x hs hl => not_inSpan_of_spansDisjoint qf.disjLS hs hl) w.slotL hiL
  have hM_A2 : Market.read w.sB m = Market.read s m :=
    (((AbstractResolveDebtLegSlot.findOrAllocLegSlot_debt qf.pfS ctx.disjS ctx.nw r.allocS).2.1).trans
      (AbstractResolveDebtLegSlot.findOrAllocLegSlot_debt qf.pfL ctx.disjL ctx.nw r.allocL).2.1).trans
      (mkt_eq_of_memStackOr_avoid qf.pfL memOr fun _ hf => hf.elim)
  have roomB : StackRoom w.sB 56 := r.roomB.mono (by decide)
  have roomC : StackRoom w.sC 56 := r.roomC.mono (by decide)
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiL roomB (hL_A2 ▸ hActL1) (hL_A2 ▸ hMkL1) r.settleL
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS roomC
      (hS_S1 w.slotS hiS ▸ hActS2) (hS_S1 w.slotS hiS ▸ hMkS2) r.settleS
  have dS2 := dS2'.swap
  have hSideL_h := settle_step_side_helper qf hiL roomB (hL_A2 ▸ hActL1) r.settleL
  have hSideS_h := settle_step_side_helper qf.swap hiS roomC (hS_S1 w.slotS hiS ▸ hActS2) r.settleS
  have hStS2 : (Market.read w.sD m).status = STATUS_ACTIVE :=
    hSideS_h.1.trans (hSideL_h.1.trans (hM_A2 ▸ hSt0))
  have stSpr := (AbstractPoolBucketTradeRules.spread_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf
    (r.roomD.mono (by decide)).1 r.roomD.2 r.spread).1
  have hPresSpr := spread_pres qf (r.roomD.mono (by decide)) r.spread
  have dPre : TradeDebtStep pid c mk m pL pS s w.sE :=
    ((dOr.trans (dA1.trans dA2)).trans (dS1.trans dS2)).trans
      (TradeDebtStep.of_pres hPresSpr.1 hPresSpr.2.1 hPresSpr.2.2 stSpr.2)
  have spT : t.stackSp.toNat ≤ w.sE.stackSp.toNat :=
    Nat.le_trans r.write.stack.2 (Nat.le_trans (feeBlock_pres qf r.roomF.2 r.fee).1.2 r.calcStep.1.2)
  refine ⟨r.stack, tradeDebtStep_chain dPre spT fun ext u0 hStInit => ?_⟩
  have rOr := dOr.step ext u0 hStInit
  have rA1 := dA1.step ext _ rOr.2.2.2.1
  have rA2 := dA2.step ext _ rA1.2.2.2.1
  have rLP1 := hLP1 ext _ rA2.2.2.2.1
  have rS1 := dS1.step ext _ rA2.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hLSp : Leg.read w.sE (legPtrAt pL w.slotL) = Leg.read w.sC (legPtrAt pL w.slotL) :=
    (hPresSpr.2.1 w.slotL hiL).trans (hL_S2 w.slotL hiL)
  have hSSp : Leg.read w.sE (legPtrAt pS w.slotS) = Leg.read w.sD (legPtrAt pS w.slotS) :=
    hPresSpr.2.2 w.slotS hiS
  have hActL_Sp : (Leg.read w.sE (legPtrAt pL w.slotL)).active ≠ 0 := by
    rw [hLSp, rLP1.1.1, hL_A2]
    exact hActL1
  have hMkL_Sp : (Leg.read w.sE (legPtrAt pL w.slotL)).market = mk := by
    rw [hLSp, rLP1.1.2.1, hL_A2]
    exact hMkL1
  have hSideL_Sp : (Leg.read w.sE (legPtrAt pL w.slotL)).side = SIDE_FLAT ∨
      (Leg.read w.sE (legPtrAt pL w.slotL)).side = SIDE_LONG := by
    rw [hLSp, rLP1.1.2.2.2.1]
    exact r.sideL
  have hActS_Sp : (Leg.read w.sE (legPtrAt pS w.slotS)).active ≠ 0 := by
    rw [hSSp, rLP2.1.1, hS_S1 w.slotS hiS]
    exact hActS2
  have hMkS_Sp : (Leg.read w.sE (legPtrAt pS w.slotS)).market = mk := by
    rw [hSSp, rLP2.1.2.1, hS_S1 w.slotS hiS]
    exact hMkS2
  have hSideS_Sp : (Leg.read w.sE (legPtrAt pS w.slotS)).side = SIDE_FLAT ∨
      (Leg.read w.sE (legPtrAt pS w.slotS)).side = SIDE_SHORT := by
    rw [hSSp, rLP2.1.2.2.2.1, hS_S1 w.slotS hiS]
    exact r.sideS
  refine open_tail_debt qf r (hPresSpr.1.2.2.2.2.1.trans hStS2) hActL_Sp hMkL_Sp hSideL_Sp hActS_Sp hMkS_Sp
    hSideS_Sp fun ext' u' hStSp => ⟨fun hSL => ?_, fun hSS => ?_⟩
  · have hne : (Leg.read w.sC (legPtrAt pL w.slotL)).side ≠ SIDE_FLAT := by
      rw [← hLSp, hSL]
      decide
    have hpos : 0 < (Leg.read w.sC (legPtrAt pL w.slotL)).rawBasis.toNat := by
      have w0 := hStSp.2.1 w.slotL hiL
      have hrb : (Leg.read w.sE (legPtrAt pL w.slotL)).rawBasis ≠ 0 := fun e => by
        have := w0.2.1.mpr e
        rw [hSL] at this
        cases this
      rw [hLSp] at hrb
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP1.2 hne hpos
    rw [← hLSp, hSL] at hK
    have hKL : (Market.read w.sE m).kLong = (Market.read w.sC m).kLong :=
      hPresSpr.1.1.2.2.2.1.trans rS2.1
    simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte, hKL] using hK
  · have hne : (Leg.read w.sD (legPtrAt pS w.slotS)).side ≠ SIDE_FLAT := by
      rw [← hSSp, hSS]
      decide
    have hpos : 0 < (Leg.read w.sD (legPtrAt pS w.slotS)).rawBasis.toNat := by
      have w0 := hStSp.2.2 w.slotS hiS
      have hrb : (Leg.read w.sE (legPtrAt pS w.slotS)).rawBasis ≠ 0 := fun e => by
        have := w0.2.1.mpr e
        rw [hSS] at this
        cases this
      rw [hSSp] at hrb
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP2.2 hne hpos
    rw [← hSSp, hSS] at hK
    have hKS : (Market.read w.sE m).kShort = (Market.read w.sD m).kShort :=
      hPresSpr.1.1.2.2.2.2.1
    simpa only [Percolator.Core.Kernels.Specs.kSideOf, show (SIDE_SHORT == SIDE_LONG) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hKS] using hK

end Percolator.Verify.AbstractResolveDebtTradeOpen

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeOpen."
