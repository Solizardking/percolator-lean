import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecTradeOpenStep
import Percolator.Verify.AbstractResolveDebtTradeClose
import LeanSVM.Verify.Hygiene
/-!
# Debt step of the mode-0 `tradeCore` tail from the one-time factorization (Issue #171)

`open_tail_debt` derives the debt step of everything after `applyExecSpread` in mode 0 from the
links of `TradeOpenRun` (pinned computation, `FeeBlock`, `WriteRun`): no compiled code is unfolded
here. It plays the role of the legacy `mode0_tail_step`, which re-steps the monadic tail.
-/
namespace Percolator.Verify.AbstractResolveDebtTradeOpenTail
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
open AbstractExactCoreSpecTradeOpenStep AbstractExactCoreSpecTradeOpenCalc AbstractExactCoreSpecTradeOpenFee
open AbstractExactCoreSpecSpread AbstractResolveDebtTradeClose

/-- The raw-basis increment of a positive open is positive. -/
theorem rawAddNat_pos {qty oi r : UInt64} (hq : 0 < qty.toNat) : 0 < rawAddNat qty oi r := by
  solve
  | assumption
  | rfl
  | trivial
  | simp_all
  | omega
  | grind
  | unfold rawAddNat
    first | omega | grind
    all_goals solve | assumption | rfl | simp_all | omega | grind

/-- The fee block keeps every debt-relevant market field and every leg, and does not move the stack. -/
theorem feeBlock_pres {d m pL pS : Ptr} {qty px markP oiRef fee : UInt64} {s sG : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : FeeBlock d m pL pS qty px markP oiRef fee s sG) :
    StackStep s sG 0 ∧ MktLegsPres m pL pS s sG := by
  rcases h with ⟨_, rfl⟩ | ⟨_, s1, s2, hd, sp1, _, _, _, hFee, hPrem⟩
  · exact ⟨StackStep.refl _ _, MktLegsPres.refl _ _ _ _⟩
  · have p1 : MktLegsPres m pL pS s s1 := ⟨hd.rm ▸ mktDebtFieldsEq_refl _, hd.legsL, hd.legsS⟩
    have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := sp1 ▸ hHi
    obtain ⟨st3, p3⟩ := mktLegsPres_of_fee qf hHi1 hFee
    obtain ⟨st4, p4⟩ := mktLegsPres_of_premium qf (Nat.le_trans st3.2 hHi1) hPrem
    exact ⟨KernelSpecs.stackStep_mono (((PeelFrameAuto.StackStep.of_sp_eq 0 sp1).trans st3).trans st4)
      (by decide), (p1.trans p3).trans p4⟩

/-- Debt step of the mode-0 tail from the state after the spread (`w.sE`) to the end, given the
    leg facts there. Same hypotheses and conclusion as the legacy `mode0_tail_step`, with the monadic
    tail replaced by the factorization `r`. -/
theorem open_tail_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS mktKey : Ptr}
    {qty px fc : UInt64} {s t : SvmState} {w : OpenWit}
    (qf : QuadFrame d m pL pS) (r : TradeOpenRun d m pL pS mktKey qty px fc s t w)
    (hActM : (Market.read w.sE m).status = STATUS_ACTIVE)
    (hActL : (Leg.read w.sE (legPtrAt pL w.slotL)).active ≠ 0)
    (hMkL : (Leg.read w.sE (legPtrAt pL w.slotL)).market = mk)
    (hSideL : (Leg.read w.sE (legPtrAt pL w.slotL)).side = SIDE_FLAT ∨
      (Leg.read w.sE (legPtrAt pL w.slotL)).side = SIDE_LONG)
    (hActS : (Leg.read w.sE (legPtrAt pS w.slotS)).active ≠ 0)
    (hMkS : (Leg.read w.sE (legPtrAt pS w.slotS)).market = mk)
    (hSideS : (Leg.read w.sE (legPtrAt pS w.slotS)).side = SIDE_FLAT ∨
      (Leg.read w.sE (legPtrAt pS w.slotS)).side = SIDE_SHORT)
    (hSet : ∀ ext u, TradeDebtState pid c mk m pL pS ext u w.sE →
      ((Leg.read w.sE (legPtrAt pL w.slotL)).side = SIDE_LONG →
        (Leg.read w.sE (legPtrAt pL w.slotL)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read w.sE m) SIDE_LONG) ∧
      ((Leg.read w.sE (legPtrAt pS w.slotS)).side = SIDE_SHORT →
        (Leg.read w.sE (legPtrAt pS w.slotS)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read w.sE m) SIDE_SHORT)) :
    TradeDebtStep pid c mk m pL pS w.sE t := by
  have hq : 0 < qty.toNat := UInt64.lt_iff_toNat_lt.mp r.qtyPos
  have g := r.guards
  have hiL := r.hiL
  have hiS := r.hiS
  obtain ⟨-, pCalc⟩ := stack_debt (pid := pid) (c := c) (mk := mk) qf r.calcStep.2.1 r.calcStep.1.2
  obtain ⟨stFee, pFee⟩ := feeBlock_pres qf r.roomF.2 r.fee
  have hPresMid : MktLegsPres m pL pS w.sE w.sG := pCalc.trans pFee
  have wr := r.write
  have dMid := TradeDebtStep.of_pres (pid := pid) (c := c) (mk := mk) hPresMid.1 hPresMid.2.1 hPresMid.2.2
    (Nat.le_trans stFee.2 r.calcStep.1.2)
  obtain ⟨-, dIm1⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf (wr.roomJ.mono (by decide)) wr.imL
  obtain ⟨-, dIm2'⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap wr.roomK wr.imS
  refine tradeDebtStep_chain dMid wr.stack.2 fun ext u0 hSt0 => ?_
  have hSet0 := hSet ext u0 hSt0
  have hCommit := mode0_commit_debt (pid := pid) (c := c) (mk := mk) qf hiL hiS (r.roomG.mono (by decide))
    (hPresMid.1.2.2.2.2.1.trans hActM)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.1]
      rfl)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.1]
      rfl)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.2.1]
      exact Percolator.Core.Kernels.Specs.u64_add_toNat g.rawL)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.2.2]
      exact Percolator.Core.Kernels.Specs.u64_add_toNat g.rawS)
    (UInt64.le_iff_toNat_le.mp g.oiLeL) (UInt64.le_iff_toNat_le.mp g.oiLeS)
    (by
      rw [g.addLv]
      exact rawAddNat_pos hq)
    (by
      rw [g.addSv]
      exact rawAddNat_pos hq)
    (hPresMid.2.1 w.slotL hiL ▸ hActL) (hPresMid.2.1 w.slotL hiL ▸ hMkL) (hPresMid.2.1 w.slotL hiL ▸ hSideL)
    (fun hSL => by
      rw [hPresMid.2.1 w.slotL hiL] at hSL ⊢
      have hK := hSet0.1 hSL
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte,
        hPresMid.1.1.2.2.2.1] using hK)
    (hPresMid.2.2 w.slotS hiS ▸ hActS) (hPresMid.2.2 w.slotS hiS ▸ hMkS) (hPresMid.2.2 w.slotS hiS ▸ hSideS)
    (fun hSS => by
      rw [hPresMid.2.2 w.slotS hiS] at hSS ⊢
      have hK := hSet0.2 hSS
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, show (SIDE_SHORT == SIDE_LONG) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hPresMid.1.1.2.2.2.2.1] using hK)
    wr.mkt wr.spH wr.legsL wr.legsS wr.creditL wr.creditS
  exact hCommit.2.trans (dIm1.trans dIm2'.swap)

end Percolator.Verify.AbstractResolveDebtTradeOpenTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeOpenTail."
