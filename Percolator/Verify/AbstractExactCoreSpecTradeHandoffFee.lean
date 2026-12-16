import Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep
import LeanSVM.Verify.Hygiene
/-!
# Exact post-state of the hand-off fee block (Issue #171, keystone)

`updatePremiumEwma_exact` is the exact functional spec of the premium EWMA update, and
`handoffFee_post` composes it with the committed `creditTradeFee_exact` and the capital debit of
`HandoffFee` into the exact typed post-state of the whole buyer fee block of `tradeCore` mode 2 / 3.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandoffFee
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs AbstractExactCoreSpecSpread AbstractExactCoreSpecDuo
open AbstractExactCoreSpecTradeHandoffSteps AbstractExactCoreSpecTradeHandoffStep

/-- Premium EWMA stored by `updatePremiumEwma` (unchanged on its early returns). -/
def premVal (M : Market) (qty px markP oiRef : UInt64) : UInt64 :=
  if (px == 0 || markP == 0 || oiRef == 0) = true then M.premiumEwma
  else if (M.fundingCfg == 0) = true then M.premiumEwma
  else fillPremium (px >= markP) M.premiumEwma (M.maxMoveBps * 100)
    ((if px >= markP then px - markP else markP - px) * POS_SCALE / markP) (qty * POS_SCALE / oiRef)

/-- `updatePremiumEwma` rewrites exactly the market's `premiumEwma` field to `premVal`. -/
theorem updatePremiumEwma_exact {d m p lp : Ptr} (f : Frame d m p lp) (qty px markP oiRef : UInt64)
    {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : updatePremiumEwma m qty px markP oiRef s = .ok () t) :
    Ctx s0 t d m p lp D { M with premiumEwma := premVal M qty px markP oiRef } H L := by
  unfold updatePremiumEwma at h
  unfold premVal
  by_cases h0 : (px == 0 || markP == 0 || oiRef == 0) = true
  · simp only [h0, ↓reduceIte] at h ⊢
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact c
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  ctx_peel_step h
  by_cases h1 : (M.fundingCfg == 0) = true
  · simp only [h1, ↓reduceIte] at h ⊢
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact c
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  ctx_peel_step h
  ctx_peel_step h
  obtain ⟨r, w⟩ := Market.read_after_set_premiumEwma _ _ _ _ f.vm h
  rw [c.rm] at r
  exact c.wM f (by decide) (by decide) r w

/-- Exact typed post-state of the buyer fee block when a fee is charged: the dex and market after
    `creditTradeFee` and `updatePremiumEwma`, the buyer's capital debit, every leg and the seller's
    header unchanged, with the no-wrap guards of the block. -/
theorem handoffFee_post {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {qty px markP oiSide fee : UInt64}
    {s u : SvmState} (hf : HandoffFee d m pL pS qty px markP oiSide fee s u) (hp : fee > 0) :
    Dex.read u d = feeDex (Dex.read s d) fee ∧
    Market.read u m = { feeMkt (Market.read s m) fee with
      premiumEwma := premVal (feeMkt (Market.read s m) fee) qty px markP oiSide } ∧
    PortfolioHeader.read u pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read u pS =
      { PortfolioHeader.read s pS with capital := (PortfolioHeader.read s pS).capital - fee } ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    fee.toNat ≤ (PortfolioHeader.read s pS).capital.toNat ∧ fee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧
    (Market.read s m).rewardAccrued.toNat + fee.toNat < 2 ^ 64 ∧
    (Dex.read s d).totalRewards.toNat + fee.toNat < 2 ^ 64 := by
  obtain ⟨g, sC, sF, step, -, hFee, hPrem⟩ := hf.2 hp
  have z8 : (0 : UInt64).toNat < 8 := by decide
  have f := qf.pfL.leg z8
  have c : Ctx sC sC d m pL (legPtrAt pL 0) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read sC (legPtrAt pL 0)) := ⟨step.rd, step.rm, step.rhL, rfl, MemStackOr.refl _ _⟩
  obtain ⟨c1, g1, g2, g3⟩ := creditTradeFee_exact f fee c hFee
  have c2 := updatePremiumEwma_exact f qty px markP oiSide c1 hPrem
  obtain ⟨hS, lS⟩ := other_pfl_frame qf z8 c2
  refine ⟨c2.rd, c2.rm, c2.rh, hS.trans step.rhS, fun j hj => Eq.trans ?_ (step.legsL j hj),
    fun j hj => (lS j hj).trans (step.legsS j hj), g, g1, g2, g3⟩
  by_cases e : j = 0
  · subst e
    exact c2.rl
  · exact Ctx.other_leg qf.pfL z8 hj (Ne.symm e) c2
end Percolator.Verify.AbstractExactCoreSpecTradeHandoffFee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandoffFee."
