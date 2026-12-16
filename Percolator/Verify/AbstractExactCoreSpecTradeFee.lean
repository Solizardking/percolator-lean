import Percolator.Verify.AbstractExactCoreSpecTradePrims

/-!
# Exact record-level specs for the `Trade` fee block

`creditTradeFee` and `updatePremiumEwma` at `Ctx` level, and the two fee blocks of `tradeCore` (both
sides in mode 0, buyer only in modes 2 / 3) as exact `TradeState` rules against the compiled code.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeFee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractKernelInvPfl (subU64At_sp)
open Percolator.Verify.AbstractOp23LpGrowModel (hoUpdateEwmaM)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradePrims

/-- Exact trade fee word `computeMarginReq qty markPrice tradeFeeBps`. -/
def feeVal (M : Market) (qty : UInt64) : UInt64 :=
  UInt64.ofNat (marginReqNat qty.toNat M.markPrice.toNat M.tradeFeeBps.toNat)

/-- `creditTradeFee` of `tot` followed by `updatePremiumEwma` against reference open interest `oiRef`. -/
def feeCredited (T : TradeState) (tot qty px oiRef : UInt64) : TradeState :=
  { T with dex := { T.dex with totalCapital := T.dex.totalCapital - tot
                               totalRewards := T.dex.totalRewards + tot }
           mkt := hoUpdateEwmaM { T.mkt with rewardAccrued := T.mkt.rewardAccrued + tot } qty px
             T.mkt.markPrice oiRef }

/-- Mode 0 fee block: both sides pay `fee`, the market accrues `fee + fee`. -/
def feeBoth (T : TradeState) (fee qty px oiRef : UInt64) : TradeState :=
  if fee > 0 then
    feeCredited { T with hdrL := { T.hdrL with capital := T.hdrL.capital - fee }
                         hdrS := { T.hdrS with capital := T.hdrS.capital - fee } } (fee + fee) qty px oiRef
  else T

/-- Mode 2 / 3 fee block: only the buyer (short-slot portfolio) pays `fee`. -/
def feeBuyer (T : TradeState) (fee qty px oiRef : UInt64) : TradeState :=
  if fee > 0 then
    feeCredited { T with hdrS := { T.hdrS with capital := T.hdrS.capital - fee } } fee qty px oiRef
  else T

/-- The checked arithmetic a successful `creditTradeFee` establishes. -/
structure FeeOk (D : Dex) (M : Market) (tot : UInt64) : Prop where
  cap : tot.toNat ≤ D.totalCapital.toNat
  rewM : M.rewardAccrued.toNat + tot.toNat < 2 ^ 64
  rewD : D.totalRewards.toNat + tot.toNat < 2 ^ 64

variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

theorem creditTradeFee_ctx (f : Frame d m p lp) (c : Ctx s0 s d m p lp D M H L) {tot : UInt64}
    (h : creditTradeFee d m tot s = .ok () t) :
    Ctx s0 t d m p lp
      { D with totalCapital := D.totalCapital - tot, totalRewards := D.totalRewards + tot }
      { M with rewardAccrued := M.rewardAccrued + tot } H L ∧ t.stackSp = s.stackSp ∧ FeeOk D M tot := by
  unfold creditTradeFee at h
  ctx_peel_step h
  have g1 := ro
  ctx_peel_step h
  have g2 := ro
  ctx_peel_step h
  have g3 := ro
  fin
  exact ⟨c, by
    simp only [Dex.sub_totalCapital, Market.add_rewardAccrued, Dex.add_totalRewards] at *
    grind only [→ kAddU64AtErr_sp, → subU64At_sp], ⟨g1, g2, g3⟩⟩

theorem premium_ctx (f : Frame d m p lp) (c : Ctx s0 s d m p lp D M H L) {qty px markP oiRef : UInt64}
    (h : updatePremiumEwma m qty px markP oiRef s = .ok () t) :
    Ctx s0 t d m p lp D (hoUpdateEwmaM M qty px markP oiRef) H L ∧ t.stackSp = s.stackSp := by
  obtain ⟨t', run, hsp, c'⟩ := AbstractOp23LpGrowPrims.updatePremiumEwma_exists f c qty px markP oiRef
  injection run.symm.trans h with _ e
  subst e
  exact ⟨c', hsp⟩

/-- Exact rule for the mode 2 / 3 fee block of `tradeCore` (buyer pays, market accrues `fee`). -/
theorem feeBuyer_rule {α : Type} {k : SolanaM α} {a : α} {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {s t : SvmState} {T : TradeState}
    (r : Reads s d m pL pS iL iS T) {fee qty px oiRef markP : UInt64}
    (hmk : markP = T.mkt.markPrice)
    (h : (if fee > 0 then (do
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiRef
        k) else k) s = .ok a t) :
    ∃ u, Reads u d m pL pS iL iS (feeBuyer T fee qty px oiRef) ∧ u.stackSp = s.stackSp ∧
      OtherLegs s u pL iL ∧ OtherLegs s u pS iS ∧
      (fee > 0 → fee ≤ T.hdrS.capital ∧ FeeOk T.dex T.mkt fee) ∧ k u = .ok a t := by
  have f := qf.pfS.leg hiS
  subst hmk
  split at h
  next hpos =>
    replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
    rw [r.hdrS] at h
    obtain ⟨gcap, h⟩ := SvmPeel.bind_require_ok h
    bdn _ s1 hk1
    obtain ⟨c1, sp1⟩ := setCapital_ctx f r.ctxS hk1
    bdn _ s2 hk2
    obtain ⟨c2, sp2, ok⟩ := creditTradeFee_ctx f c1 hk2
    bdn _ s3 hk3
    obtain ⟨c3, sp3⟩ := premium_ctx f c2 hk3
    obtain ⟨r3, oL, oS⟩ := r.stepS qf hiL hiS c3
    refine ⟨s3, ?_, sp3.trans (sp2.trans sp1), oL, oS, fun _ => ⟨of_decide_eq_true gcap, ok⟩, h⟩
    simp only [feeBuyer, hpos, ↓reduceIte]
    exact r3
  next hz =>
    refine ⟨s, ?_, rfl, OtherLegs.refl _ _ _, OtherLegs.refl _ _ _, fun hp => absurd hp hz, h⟩
    simp only [feeBuyer, hz, ↓reduceIte]
    exact r

/-- Exact rule for the mode 0 fee block of `tradeCore` (both pay, market accrues `fee + fee`). -/
theorem feeBoth_rule {α : Type} {k : SolanaM α} {a : α} {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {s t : SvmState} {T : TradeState}
    (r : Reads s d m pL pS iL iS T) {fee qty px oiRef markP : UInt64}
    (hmk : markP = T.mkt.markPrice)
    (h : (if fee > 0 then (do
        let cL ← PortfolioHeader.get_capital pL
        let cS ← PortfolioHeader.get_capital pS
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        PortfolioHeader.set_capital pL (cL - fee)
        PortfolioHeader.set_capital pS (cS - fee)
        let tot ← checkedAdd64 fee fee
        creditTradeFee d m tot
        updatePremiumEwma m qty px markP oiRef
        k) else k) s = .ok a t) :
    ∃ u, Reads u d m pL pS iL iS (feeBoth T fee qty px oiRef) ∧ u.stackSp = s.stackSp ∧
      OtherLegs s u pL iL ∧ OtherLegs s u pS iS ∧
      (fee > 0 → fee ≤ T.hdrL.capital ∧ fee ≤ T.hdrS.capital ∧ fee.toNat + fee.toNat < 2 ^ 64 ∧
        FeeOk T.dex T.mkt (fee + fee)) ∧ k u = .ok a t := by
  have f := qf.pfS.leg hiS
  subst hmk
  split at h
  next hpos =>
    replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
    rw [r.hdrL] at h
    replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
    rw [r.hdrS] at h
    obtain ⟨gcap, h⟩ := SvmPeel.bind_require_ok h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at gcap
    bdn _ s0 hk0
    obtain ⟨c0, sp0⟩ := setCapital_ctx (qf.pfL.leg hiL) r.ctxL hk0
    obtain ⟨r0, oL0, oS0⟩ := r.stepL qf hiL hiS c0
    bdn _ s1 hk1
    obtain ⟨c1, sp1⟩ := setCapital_ctx f r0.ctxS hk1
    obtain ⟨hn, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    bdn _ s2 hk2
    obtain ⟨c2, sp2, ok⟩ := creditTradeFee_ctx f c1 hk2
    bdn _ s3 hk3
    obtain ⟨c3, sp3⟩ := premium_ctx f c2 hk3
    obtain ⟨r3, oL, oS⟩ := r0.stepS qf hiL hiS c3
    refine ⟨s3, ?_, (sp3.trans (sp2.trans sp1)).trans sp0, oL0.trans oL, oS0.trans oS,
      fun _ => ⟨gcap.1, gcap.2, hn, ok⟩, h⟩
    simp only [feeBoth, hpos, ↓reduceIte]
    exact r3
  next hz =>
    refine ⟨s, ?_, rfl, OtherLegs.refl _ _ _, OtherLegs.refl _ _ _, fun hp => absurd hp hz, h⟩
    simp only [feeBoth, hz, ↓reduceIte]
    exact r

end Percolator.Verify.AbstractExactCoreSpecTradeFee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeFee."
