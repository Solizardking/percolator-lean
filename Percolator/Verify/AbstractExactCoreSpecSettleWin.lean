import Percolator.Verify.AbstractExactCoreSpecSettleLoss
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the winner phase of `settleAndRefreshLeg` (Issue #171, keystone)

`realizeFrontedPnl` and `realizeWinnerPnl` pinned to the pure model (`frontD` / `frontM` / `frontH` under
the `winGo` decision), together with the Nat-level `Flow` balance of the phase and its stack step.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleWin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel
open Percolator.Verify.AbstractExactCoreSpecSettleAlgebra

variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- `realizeFrontedPnl` either declines and changes nothing, or realizes exactly `frontD` / `frontM` /
    `frontH`. -/
theorem fronted_exact (f : Frame d m p lp) (pp ai : UInt64) {ret : UInt64} (c : Ctx s0 s d m p lp D M H L)
    (h : realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl ai s = .ok ret t) :
    (¬ (M.realizedPool + ai ≥ M.totalPosPnl ∧ pp ≤ M.totalPosPnl) ∧ ret = pp ∧ t = s) ∨
    ((M.realizedPool + ai ≥ M.totalPosPnl ∧ pp ≤ M.totalPosPnl) ∧ ret = 0 ∧
      Ctx s0 t d m p lp (frontD D M pp) (frontM M pp) (frontH H pp) L ∧
      Flow ⟨D, M, H, L⟩ ⟨frontD D M pp, frontM M pp, frontH H pp, L⟩) := by
  unfold realizeFrontedPnl at h
  ctx_peel h
  by_cases hc : (decide (M.realizedPool + ai ≥ M.totalPosPnl) && decide (pp ≤ M.totalPosPnl)) = true
  all_goals simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc, ?_⟩
    have hRn := minU_toNat pp M.realizedPool
    simp only [frontD, frontM, frontH]
    unfold minU at hRn ⊢
    generalize (if pp < M.realizedPool then pp else M.realizedPool) = fromR at h hRn ⊢
    have hsub := toNat_sub_eq (show fromR.toNat ≤ pp.toNat by omega)
    generalize pp - fromR = fromIns at h hsub ⊢
    by_cases h1 : fromR > 0
    all_goals
      by_cases h2 : fromIns > 0
      all_goals simp only [h1, h2, ↓reduceIte] at h
    all_goals
      ctx_peel h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      try obtain rfl := u64_eq_zero_of_not_pos h1
      try obtain rfl := u64_eq_zero_of_not_pos h2
      refine ⟨hr0, by simpa using c, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
      all_goals try dsimp only at *
      all_goals try simp (discharger := omega) only [toNat_sub_eq, toNat_add_eq, UInt64.sub_zero]
      all_goals try omega
  · left
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc, rfl, rfl⟩

/-- `realizeWinnerPnl` refines `winD` / `winM` / `winH` exactly, returning `winRet`. -/
theorem winner_exact (f : Frame d m p lp) (pp : UInt64) {ret : UInt64} (c : Ctx s0 s d m p lp D M H L)
    (room : StackRoom s 8) (h : realizeWinnerPnl d m p pp s = .ok ret t) :
    ret = winRet M pp ∧ Ctx s0 t d m p lp (winD D M pp) (winM M pp) (winH H M pp) L ∧
    Flow ⟨D, M, H, L⟩ ⟨winD D M pp, winM M pp, winH H M pp, L⟩ ∧ StackStep s t 8 ∧
    (winGo M pp = true → pp.toNat ≤ M.totalPosPnl.toNat) := by
  have stk := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp room h
  suffices x : ret = winRet M pp ∧ Ctx s0 t d m p lp (winD D M pp) (winM M pp) (winH H M pp) L ∧
      Flow ⟨D, M, H, L⟩ ⟨winD D M pp, winM M pp, winH H M pp, L⟩ ∧
      (winGo M pp = true → pp.toNat ≤ M.totalPosPnl.toNat) from
    ⟨x.1, x.2.1, x.2.2.1, stk, x.2.2.2⟩
  unfold winRet winD winM winH
  unfold realizeWinnerPnl at h
  by_cases hp : (pp == 0) = true
  all_goals simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    obtain rfl := eq_of_beq hp
    simp only [winGo_zero, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hr0, c, Flow.refl _, fun g => nomatch g⟩
  ctx_peel h
  by_cases hs : (M.status != STATUS_ACTIVE) = true
  all_goals simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [winGo_inactive M pp hs, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hr0, c, Flow.refl _, fun g => nomatch g⟩
  by_cases hd : (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true
  all_goals simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hle : pp.toNat ≤ M.realizedPool.toNat := by omega
    have hw : pp.toNat ≤ M.totalPosPnl.toNat := ro
    obtain ⟨e1, e2⟩ := front_direct D M pp hle
    simp only [winGo_direct M pp hp hs hd, ↓reduceIte, e1, e2, frontH]
    refine ⟨hr0, c, ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩, fun _ => hw⟩
    all_goals
      dsimp only at *
      u64_arith
  ctx_peel h
  by_cases hf : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true
  all_goals simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    have close (s1 : SvmState) (c1 : Ctx s0 s1 d m p lp D M H L)
        (h1 : realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (availOf M) s1 = .ok ret t) :
        (ret = if winGo M pp = true then 0 else pp) ∧
        Ctx s0 t d m p lp (if winGo M pp = true then frontD D M pp else D)
          (if winGo M pp = true then frontM M pp else M) (if winGo M pp = true then frontH H pp else H) L ∧
        Flow ⟨D, M, H, L⟩ ⟨if winGo M pp = true then frontD D M pp else D,
          if winGo M pp = true then frontM M pp else M, if winGo M pp = true then frontH H pp else H, L⟩ ∧
        (winGo M pp = true → pp.toNat ≤ M.totalPosPnl.toNat) := by
      have iff := winGo_front M pp hp hs hd hf
      obtain ⟨hn, hr, rfl⟩ | ⟨hy, hr, c2, fl⟩ := fronted_exact f pp _ c1 h1
      · rw [Bool.eq_false_iff.mpr (mt iff.mp hn)]
        exact ⟨hr, c1, Flow.refl _, fun g => nomatch g⟩
      · rw [iff.mpr hy]
        exact ⟨hr, c2, fl, fun _ => UInt64.le_iff_toNat_le.mp hy.2⟩
    by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    all_goals bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
      exact close _ c (by simpa only [availOf, capInsOf, navOf, minU, hb, ↓reduceIte] using h)
    · obtain ⟨-, hq, step⟩ := mulDiv64_step room hk
      obtain rfl := u64_eq_ofNat hq
      exact close _ (c.stackOnly f step.2.1)
        (by simpa only [availOf, capInsOf, navOf, minU, hb, Bool.false_eq_true, ↓reduceIte] using h)
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [winGo_none M pp hd hf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hr0, c, Flow.refl _, fun g => nomatch g⟩

end Percolator.Verify.AbstractExactCoreSpecSettleWin

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleWin."
