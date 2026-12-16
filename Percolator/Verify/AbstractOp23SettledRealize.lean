import Percolator.Verify.AbstractOp23SettledCtx

/-!
General constructive forward existence for `Core.Kernels.realizeFrontedPnl` and
`Core.Kernels.realizeWinnerPnl` across all market statuses (`STATUS_ACTIVE` / `STATUS_WINDDOWN`),
direct pool payout, bounded insurance fronting (`maxFrontBps = BPS_DEN` or `< BPS_DEN`),
and deferred pending `posPnl`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledRealize

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.AbstractOp23SettledMath

local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAct rfl $run fun _ _ $h _ => ?_
  try dsimp only
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

/-- General constructive `realizeWinnerPnl` matching `realizeD`/`realizeM`/`realizeH`/`realizeRemPnl`. -/
theorem realizeWinnerPnl_general_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pp : UInt64) (room : StackRoom s 8)
    (hFit : RealizeFits D M H pp) :
    ∃ t, realizeWinnerPnl d m p pp s = .ok (realizeRemPnl M pp) t ∧ StackStep s t 8 ∧
      Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H M pp) L := by
  suffices h : ExecAuto.ExecOk (realizeWinnerPnl d m p pp) s (fun r t => r = realizeRemPnl M pp ∧
      Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H M pp) L) by
    obtain ⟨_, t, run, rfl, ct⟩ := h
    exact ⟨t, run, TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp room run, ct⟩
  have noop {t : SvmState} (ct : Ctx s0 t d m p lp D M H L) (hP : realizeFromPool M pp = false)
      (hF : realizeFromFront M pp = false) : pp = realizeRemPnl M pp ∧
      Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H M pp) L := by
    simp only [realizeRemPnl, realizeD, realizeM, realizeH, hP, hF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, ct⟩
  unfold realizeWinnerPnl
  by_cases h0 : pp = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h0)]
    exact ⟨_, _, rfl, h0 ▸ noop c (by simp [realizeFromPool, h0])
      (by simp [realizeFromFront, realizeEntersFront, h0])⟩
  rw [ite_eq_right (by simpa using h0)]
  refine .bind_of_eq (fieldRun Market.realizedPool c.rm) (.bind_of_eq (fieldRun Market.totalPosPnl c.rm)
    (.bind_of_eq (fieldRun Market.status c.rm) ?_))
  by_cases hSt : M.status = STATUS_ACTIVE
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr hSt)]
    exact ⟨_, _, rfl, noop c (by simp [realizeFromPool, hSt]) (by simp [realizeFromFront, realizeEntersFront, hSt])⟩
  rw [ite_eq_right (by simp [hSt])]
  by_cases hPool : (M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0) = true
  · have hFP : realizeFromPool M pp = true := by simpa [realizeFromPool, h0, hSt] using hPool
    obtain ⟨hR, hRes, hTp, hCap, hTCap⟩ := hFit.1 hFP
    rw [ite_eq_left hPool]
    live_act h (sp_sub (show _ ≤ (Market.read _ m).realizedPool.toNat from c.rm ▸ hR))
    live_act h (sp_sub (show _ ≤ (Dex.read _ d).totalResidual.toNat from c.rd ▸ hRes))
    live_act h (sp_add (show (PortfolioHeader.read _ p).capital.toNat + _ < _ from c.rh ▸ hCap))
    live_act h (sp_add (show (Dex.read _ d).totalCapital.toNat + _ < _ from c.rd ▸ hTCap))
    live_act h (sp_sub (show _ ≤ (Market.read _ m).totalPosPnl.toNat from c.rm ▸ hTp))
    refine ⟨0, _, rfl, by simp [realizeRemPnl, hFP], ?_⟩
    simpa [realizeD, realizeM, realizeH, hFP] using c
  have hPoolF : (M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0) = false := Bool.eq_false_iff.mpr hPool
  have hFP : realizeFromPool M pp = false := by simp [realizeFromPool, Bool.and_assoc, hPoolF]
  rw [ite_eq_right hPool]
  refine .bind_of_eq (fieldRun Market.maxFrontBps c.rm) ?_
  by_cases hFr : (M.maxFrontBps > 0 && M.totalPosPnl > 0) = true
  case neg =>
    rw [ite_eq_right hFr]
    exact ⟨_, _, rfl, noop c hFP (by
      simp [realizeFromFront, realizeEntersFront, Bool.and_assoc, Bool.eq_false_iff.mpr hFr])⟩
  have hEnt : realizeEntersFront M pp = true := by simpa [realizeEntersFront, h0, hSt, hPoolF] using hFr
  have hFF : realizeFromFront M pp =
      ((M.realizedPool + realizeAvailIns M) >= M.totalPosPnl && pp <= M.totalPosPnl) := by
    simp [realizeFromFront, hEnt]
  obtain ⟨hTot, hPay, hMulFit⟩ := hFit.2 hEnt
  rw [ite_eq_left hFr]
  refine .bind_of_eq (fieldRun Market.insurance c.rm) (.bind_of_eq (fieldRun Market.insFronted c.rm) ?_)
  obtain ⟨sCap, hCapRun, mCap⟩ : ∃ sCap,
      (if M.maxFrontBps.toUInt64 == BPS_DEN then pure (realizeNav M)
       else LeanSVM.Math.mulDiv64 (realizeNav M) M.maxFrontBps.toUInt64 BPS_DEN) s =
        .ok (realizeCapIns M) sCap ∧ MemStackOr s sCap (fun _ => False) := by
    unfold realizeCapIns
    by_cases hDen : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    · simp only [hDen, ↓reduceIte]
      exact ⟨s, rfl, MemStackOr.refl _ _⟩
    · simp only [hDen, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q, t, run, val, -, -, mem, -⟩ :=
        mulDiv64_succeeds_full (realizeNav M) M.maxFrontBps.toUInt64 BPS_DEN s (by decide) hMulFit room
      exact ⟨t, (UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat val)) ▸ run, memStackOr_false_of_stack mem⟩
  rw [show (if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
    else M.insurance + M.insFronted) = realizeNav M from rfl, ← TypedLiqPhases.ite_bind_solana]
  refine .bind_of_eq hCapRun ?_
  replace c := c.stackOnly f mCap
  change ExecAuto.ExecOk (realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (realizeAvailIns M)) sCap _
  unfold realizeFrontedPnl
  refine .bind_of_eq (checkedAdd64_succeeds M.realizedPool (realizeAvailIns M) sCap hTot) ?_
  by_cases hC : ((M.realizedPool + realizeAvailIns M) >= M.totalPosPnl && pp <= M.totalPosPnl) = true
  case neg =>
    rw [ite_eq_right hC]
    exact ⟨_, _, rfl, noop c hFP (hFF.trans (Bool.eq_false_iff.mpr hC))⟩
  obtain ⟨hRes, hIns, hTIns, hFront, hCap, hTCap⟩ := hPay (hFF.trans hC)
  have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true ..).mp hC).2)
  rw [ite_eq_left hC]
  dsimp only
  by_cases rpos : (if pp < M.realizedPool then pp else M.realizedPool) > 0
  case' pos =>
    rw [ite_eq_left rpos]
    live_act h (sp_sub (show _ ≤ (Market.read _ m).realizedPool.toNat from c.rm ▸ minU_le_right_toNat ..))
    live_act h (sp_sub (show _ ≤ (Dex.read _ d).totalResidual.toNat from c.rd ▸ hRes))
  case' neg => rw [ite_eq_right rpos]
  all_goals
    by_cases ipos : pp - (if pp < M.realizedPool then pp else M.realizedPool) > 0
    case' pos =>
      rw [ite_eq_left ipos]
      live_act h (sp_sub (show _ ≤ (Market.read _ m).insurance.toNat from c.rm ▸ hIns))
      live_act h (sp_sub (show _ ≤ (Dex.read _ d).totalInsurance.toNat from c.rd ▸ hTIns))
      live_act h (sp_add (show (Market.read _ m).insFronted.toNat + _ < _ from c.rm ▸ hFront))
      refine .bind_of_eq (fieldRun Market.cumFronted c.rm) ?_
      live_act h ⟨(), _, rfl, rfl⟩
    case' neg => rw [ite_eq_right ipos]
    all_goals
      live_act h (sp_add (show (PortfolioHeader.read _ p).capital.toNat + _ < _ from c.rh ▸ hCap))
      live_act h (sp_add (show (Dex.read _ d).totalCapital.toNat + _ < _ from c.rd ▸ hTCap))
      live_act h (sp_sub (show _ ≤ (Market.read _ m).totalPosPnl.toNat from c.rm ▸ hLe))
      refine ⟨0, _, rfl, by simp [realizeRemPnl, hFP, hFF, hC], ?_⟩
      try have rz := u64_eq_zero_of_not_pos rpos
      try have iz := u64_eq_zero_of_not_pos ipos
      clear noop hPay hFit
      simp_all only [realizeD, realizeM, realizeH, minU, UInt64.sub_zero, UInt64.add_zero, Bool.false_eq_true,
        ↓reduceIte]
      all_goals exact c

end Percolator.Verify.AbstractOp23SettledRealize

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledRealize."
