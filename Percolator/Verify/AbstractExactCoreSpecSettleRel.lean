import Percolator.Verify.AbstractExactCoreSpecSettleTail
import Percolator.Verify.AbstractExactCoreSpecSettlePnl
import LeanSVM.Verify.Hygiene
/-!
# Exact functional spec of `settleAndRefreshLeg` (Issue #171, keystone)

Backward refinement from a successful run only: the `Dex`, `Market`, `PortfolioHeader`, and `Leg` records
after the compiled kernel `settleAndRefreshLeg` are exactly the pure model `settleM` of the records before
it, the return value is `settleRet`, and the run exports the Nat-level `Flow` balance (the no-wrap facts
of every checked add and sub on the insurance, buffer, residual, capital, and locked-margin buckets), the
stack step, and the three-bucket market-credit conservation equation.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleRel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel
open Percolator.Verify.AbstractExactCoreSpecSettleAlgebra Percolator.Verify.AbstractExactCoreSpecLiqLeg
open Percolator.Verify.AbstractExactCoreSpecSettleTail Percolator.Verify.AbstractExactCoreSpecSettlePnl

variable {d m p : Ptr} {i : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- **Exact spec.** A successful `settleAndRefreshLeg` leaves exactly the records `settleM`, returns
    `settleRet`, balances every bucket at the Nat level, and spends at most 56 bytes of stack. A nonzero
    return (bad debt) only happens for a bankruptcy-allowing caller. -/
theorem settleAndRefreshLeg_exact (pf : PFrame d m p) (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {rr : UInt64} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    rr = settleRet M H L ∧ Post d m p i s0 s t ⟨D, M, H, L⟩ (settleM D M H L cur) 56 ∧
    (rr ≠ 0 → ab = true) ∧
    (settleM D M H L cur).mkt.totalPosPnl.toNat + L.posPnl.toNat =
      M.totalPosPnl.toNat + (settleM D M H L cur).leg.posPnl.toNat := by
  have f := pf.leg hi
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : live L = true
  · have hc' : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := hc
    simp only [hc', ↓reduceIte] at h
    ctx_peel h
    rw [read_kSide c.rm] at h
    by_cases hg : kSideOf M L.side > L.entryK
    · simp only [hg, ↓reduceIte] at h
      bdn gain mid hm
      obtain ⟨hq, step⟩ := mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm
      obtain rfl := u64_eq_ofNat hq
      obtain ⟨hr, po, hgn, hgo⟩ := gain_exact pf hi cur _ _ (c.stackOnly f step.2.1)
        (MathSpecs.StackStep.room_after (room.mono (by decide : 48 + 8 ≤ 56)) step.1) h
      have eR : settleRet M H L = 0 := by
        simp only [settleRet, hc, hg, not_true_eq_false, false_and, and_false, ↓reduceIte]
      have eM : settleM D M H L cur = tailR cur ⟨D, { M with totalPosPnl := M.totalPosPnl + gainOf M L }, H,
          { L with entryK := kSideOf M L.side }⟩ (L.posPnl + gainOf M L) := by
        simp only [settleM, kR, kPnl, hc, hg, ↓reduceIte]
      rw [eR, eM]
      exact ⟨hr, ⟨po.ctx, po.flow, (step.1.trans po.stack).mono (by omega)⟩, fun hne => absurd hr hne,
        tail_pnl cur _ _ _ _ hgo (gain_pnl M L.posPnl _ hgn (satAddGain_pos _ _ _))⟩
    · by_cases hl : L.entryK > kSideOf M L.side
      · simp only [hg, hl, ↓reduceIte] at h
        bdn loss mid hm
        obtain ⟨hq, step⟩ := mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm
        obtain rfl := u64_eq_ofNat hq
        obtain ⟨hr, po, hpb, hab, hgo⟩ := loss_exact pf hi cur _ L.posPnl _ ab (c.stackOnly f step.2.1)
          (MathSpecs.StackStep.room_after (room.mono (by decide : 48 + 8 ≤ 56)) step.1) h
        have eR : settleRet M H L = fwSf H L L.posPnl (lossRaw L (kSideOf M L.side)) := by
          simp only [settleRet, hc, hg, hl, not_false_eq_true, and_self, ↓reduceIte]
        have eM : settleM D M H L cur = tailR cur (lossR ⟨D, M, H, L⟩ L.posPnl (lossRaw L (kSideOf M L.side))
            (kSideOf M L.side)) (L.posPnl - minU (lossRaw L (kSideOf M L.side)) L.posPnl) := by
          simp only [settleM, kR, kPnl, hc, hg, hl, ↓reduceIte]
        rw [eR, eM]
        exact ⟨hr, ⟨po.ctx, po.flow, (step.1.trans po.stack).mono (by omega)⟩, hab,
          tail_pnl cur _ _ _ _ hgo ((lossR_pnl _ _ _ _).symm ▸ loss_pnl M L.posPnl _ hpb)⟩
      · simp only [hg, hl, ↓reduceIte] at h
        obtain ⟨hr, po, hgo⟩ := fin_exact pf hi cur _ L.posPnl 0 c (room.mono (by decide)) h
        have eR : settleRet M H L = 0 := by
          simp only [settleRet, hc, hg, hl, not_false_eq_true, and_false, ↓reduceIte]
        have eM : settleM D M H L cur = tailR cur ⟨D, M, H, { L with entryK := kSideOf M L.side }⟩ L.posPnl := by
          simp only [settleM, kR, kPnl, hc, hg, hl, ↓reduceIte]
        rw [eR, eM]
        exact ⟨hr, ⟨po.ctx, po.flow, po.stack.mono (by omega)⟩, fun hne => absurd hr hne,
          tail_pnl cur _ _ _ _ hgo rfl⟩
  · have hc' : ¬ (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hr, po, hgo⟩ := tail_exact pf hi cur L.posPnl 0 c (room.mono (by decide)) h
    have eR : settleRet M H L = 0 := by simp only [settleRet, hc, Bool.false_eq_true, false_and, ↓reduceIte]
    have eM : settleM D M H L cur = tailR cur ⟨D, M, H, L⟩ L.posPnl := by
      simp only [settleM, kR, kPnl, hc, Bool.false_eq_true, ↓reduceIte]
    rw [eR, eM]
    exact ⟨hr, ⟨po.ctx, po.flow, po.stack.mono (by omega)⟩, fun hne => absurd hr hne, tail_pnl cur _ _ _ _ hgo rfl⟩

/-- The exact spec read from the pre-state records, with every other leg slot framed. -/
theorem settleAndRefreshLeg_slot (pf : PFrame d m p) (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {rr : UInt64} (room : StackRoom s 56) (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    rr = settleRet (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) ∧
    SlotPost d m p i s t
      (settleM (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) cur).dex
      (settleM (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) cur).mkt
      (settleM (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) cur).hdr
      (settleM (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) cur).leg ∧
    StackStep s t 56 ∧ (rr ≠ 0 → ab = true) := by
  obtain ⟨hr, po, hab, -⟩ := settleAndRefreshLeg_exact pf hi cur ab Ctx.init room h
  exact ⟨hr, SlotPost.ofCtx pf hi po.ctx, po.stack, hab⟩

/-- **Market-credit conservation of the model.** For the post records `settleM` of any successful run,
    `dmc D' + mc M = dmc D + mc M'` with `dmc = totalInsurance + totalBuffer + totalRewards` and
    `mc = insurance + buffer + rewardAccrued`, at the Nat level. -/
theorem settleAndRefreshLeg_credit (pf : PFrame d m p) (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {rr : UInt64} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (settleM D M H L cur).dex.totalInsurance.toNat + (settleM D M H L cur).dex.totalBuffer.toNat +
        (settleM D M H L cur).dex.totalRewards.toNat +
      (M.insurance.toNat + M.buffer.toNat + M.rewardAccrued.toNat) =
    D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat +
      ((settleM D M H L cur).mkt.insurance.toNat + (settleM D M H L cur).mkt.buffer.toNat +
        (settleM D M H L cur).mkt.rewardAccrued.toNat) :=
  Flow.credit (settleAndRefreshLeg_exact pf hi cur ab c room h).2.1.flow

/-- Market-credit conservation of a successful run, read at the pre and post states. -/
theorem settleAndRefreshLeg_credit_states (pf : PFrame d m p) (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {rr : UInt64} (room : StackRoom s 56) (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (Dex.read t d).totalInsurance.toNat + (Dex.read t d).totalBuffer.toNat + (Dex.read t d).totalRewards.toNat +
      ((Market.read s m).insurance.toNat + (Market.read s m).buffer.toNat +
        (Market.read s m).rewardAccrued.toNat) =
    (Dex.read s d).totalInsurance.toNat + (Dex.read s d).totalBuffer.toNat + (Dex.read s d).totalRewards.toNat +
      ((Market.read t m).insurance.toNat + (Market.read t m).buffer.toNat +
        (Market.read t m).rewardAccrued.toNat) := by
  obtain ⟨-, po, -, -⟩ := settleAndRefreshLeg_exact pf hi cur ab Ctx.init room h
  rw [po.ctx.rd, po.ctx.rm]
  exact Flow.credit po.flow

end Percolator.Verify.AbstractExactCoreSpecSettleRel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleRel."
