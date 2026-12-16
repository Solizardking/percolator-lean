import Percolator.Verify.AbstractExactCoreSpecLiqModel
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of `sweepResolvedDust` (Issue #171, keystone)

`sweepResolvedDust_exact` pins the compiled dust sweep that ends `handleResolveMarket` (`Op 16`)
and `handleClaimResolved` (`Op 17`) to `sweepQ`: the dust stage, the orphan-insurance stage, and
the orphan-buffer stage, each matched branch by branch against the compiled kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqSweep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel

/-- The dust stage never changes the authority keys of the market. -/
theorem sweepDust_auth (q : Dex × Market) :
    (sweepDust q).2.insuranceAuth = q.2.insuranceAuth ∧ (sweepDust q).2.rewardRecipient = q.2.rewardRecipient := by
  unfold sweepDust
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The orphan-insurance stage never changes the authority keys of the market. -/
theorem sweepIns_auth (q : Dex × Market) :
    (sweepIns q).2.insuranceAuth = q.2.insuranceAuth ∧ (sweepIns q).2.rewardRecipient = q.2.rewardRecipient := by
  unfold sweepIns
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

set_option hygiene false in
/-- Turn a decided key test into a proposition rewrite usable by `simp only`. -/
local macro "key_facts" : tactic => `(tactic| (
  first
  | have hi := eq_false hi
  | have hi := eq_true hi
  first
  | have hr := eq_false hr
  | have hr := eq_true hr))

/-- `sweepResolvedDust` refines `sweepQ` exactly. -/
theorem sweepResolvedDust_exact {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : sweepResolvedDust d m s = .ok () s') :
    Ctx s0 s' d m p lp (sweepQ (D, M)).1 (sweepQ (D, M)).2 H L := by
  unfold sweepResolvedDust at h
  ctx_peel_step h
  by_cases hZ : M.totalPosPnl = 0
  case neg =>
    simp only [beq_iff_eq, hZ, ↓reduceIte] at h
    fin
    simpa only [sweepQ, hZ, ↓reduceIte] using c
  have hZ' := eq_true hZ
  simp only [beq_iff_eq, hZ', ↓reduceIte] at h
  replace h := bind_pubkeyIsZero_ok h
  replace h := bind_pubkeyIsZero_ok h
  rw [show readPubkey s (Market.ptr_insuranceAuth m) = M.insuranceAuth from congrArg Market.insuranceAuth c.rm,
    show readPubkey s (Market.ptr_rewardRecipient m) = M.rewardRecipient from
      congrArg Market.rewardRecipient c.rm] at h
  ctx_peel_step h
  generalize tailEq : (Market.get_status m >>= _) = tail at h
  obtain ⟨st, c, h⟩ : ∃ st, Ctx s0 st d m p lp (sweepDust (D, M)).1 (sweepDust (D, M)).2 H L ∧
      tail st = .ok () s' := by
    by_cases hi : M.insuranceAuth = Pubkey.zero
    all_goals by_cases hr : M.rewardRecipient = Pubkey.zero
    all_goals by_cases hp : M.realizedPool > 0
    all_goals
      key_facts
      simp only [hi, hr, hp, sweepDust, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_true,
        and_false] at h ⊢
      ctx_peel h
      exact ⟨_, c, h⟩
  subst tailEq
  have eQ : sweepQ (D, M) = if (sweepDust (D, M)).2.status = STATUS_RESOLVED
      then sweepBuf (sweepIns (sweepDust (D, M))) else sweepDust (D, M) := by
    simp only [sweepQ, hZ', ↓reduceIte]
  have hA1 : (sweepDust (D, M)).2.insuranceAuth = M.insuranceAuth := (sweepDust_auth (D, M)).1
  have hA2 : (sweepDust (D, M)).2.rewardRecipient = M.rewardRecipient := (sweepDust_auth (D, M)).2
  rw [eQ]
  rw [← hA1, ← hA2] at h
  generalize sweepDust (D, M) = q1 at c h ⊢
  obtain ⟨D1, M1⟩ := q1
  ctx_peel_step h
  by_cases hS : M1.status = STATUS_RESOLVED
  case neg =>
    simp only [hS, ↓reduceIte] at h ⊢
    fin
    exact c
  have hS' := eq_true hS
  simp only [hS', ↓reduceIte] at h ⊢
  setM Market.read_after_set_insFronted
  generalize tailEq : (pubkeyIsZero (Market.ptr_bufferAuth m) >>= _) = tail at h
  obtain ⟨st, c, h⟩ : ∃ st, Ctx s0 st d m p lp (sweepIns (D1, M1)).1 (sweepIns (D1, M1)).2 H L ∧
      tail st = .ok () s' := by
    by_cases hi : M1.insuranceAuth = Pubkey.zero
    all_goals by_cases hr : M1.rewardRecipient = Pubkey.zero
    all_goals by_cases hp : M1.insurance > 0
    all_goals
      key_facts
      simp only [hi, hr, hp, sweepIns, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_true,
        and_false, Bool.and_true, Bool.and_false] at h ⊢
      try ctx_peel_step h
      try simp only [hp, ↓reduceIte] at h
      ctx_peel h
      exact ⟨_, c, h⟩
  subst tailEq
  have hB1 : (sweepIns (D1, M1)).2.insuranceAuth = M1.insuranceAuth := (sweepIns_auth (D1, M1)).1
  have hB2 : (sweepIns (D1, M1)).2.rewardRecipient = M1.rewardRecipient := (sweepIns_auth (D1, M1)).2
  rw [← hB1, ← hB2] at h
  replace h := bind_pubkeyIsZero_ok h
  rw [show readPubkey st (Market.ptr_bufferAuth m) = (sweepIns (D1, M1)).2.bufferAuth from
    congrArg Market.bufferAuth c.rm] at h
  generalize sweepIns (D1, M1) = q2 at c h ⊢
  obtain ⟨D2, M2⟩ := q2
  by_cases hi : M2.insuranceAuth = Pubkey.zero
  all_goals by_cases hr : M2.rewardRecipient = Pubkey.zero
  all_goals by_cases hb : M2.bufferAuth = Pubkey.zero
  all_goals by_cases hp : M2.buffer > 0
  all_goals
    key_facts
    first
    | have hb := eq_false hb
    | have hb := eq_true hb
    simp only [hi, hr, hb, hp, sweepBuf, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_true,
      and_false] at h ⊢
    try ctx_peel_step h
    try simp only [hp, ↓reduceIte] at h
    ctx_peel h
    fin
    exact c

end Percolator.Verify.AbstractExactCoreSpecLiqSweep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqSweep."
