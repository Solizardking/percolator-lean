import Percolator.Verify.AbstractInsDelayedMath
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.Hygiene

/-!
# Resolved-Market Insurance Pool Monotonicity & Payout Loss Arithmetic (Issue #163)

Proves post-resolve `InsPoolTrace` cash-per-share monotonicity (`F = 0`, `res = true`)
and exact pro-rata exit-cap vs. bad-debt payout loss bounds.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitMath

open LeanSVM LeanSVM.Verify
open Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsDelayedMath
open Percolator.Verify.TypedAdlSafety

/-- Any single `InsPoolStep` starting from a resolved zero-fronting state `(I1, 0, S1, true)`
    preserves `F = 0`, `res = true`, positive shares, and non-decreasing cash per share. -/
theorem insPoolStep_resolved_cash_ratio {cap I1 S1 I2 F2 S2 : Nat} {r2 : Bool}
    (hS1 : 0 < S1) (step : InsPoolStep cap (I1, 0, S1, true) (I2, F2, S2, r2)) :
    F2 = 0 ∧ r2 = true ∧ 0 < S2 ∧ I1 * S2 ≤ I2 * S1 := by
  cases step with
  | deposit _ _ _ amt _ hNav =>
    have hI : 0 < I1 := by omega
    refine ⟨rfl, rfl, Nat.lt_of_lt_of_le hS1 (Nat.le_add_right ..), ?_⟩
    rw [Nat.mul_add, Nat.add_mul, Nat.add_zero]
    have hDiv : I1 * (amt * S1 / I1) ≤ amt * S1 := Nat.mul_div_le (amt * S1) I1
    omega
  | donate =>
    refine ⟨rfl, rfl, hS1, ?_⟩
    rw [Nat.add_mul]
    omega
  | withdraw _ _ _ b p _ hLt hP =>
    refine ⟨rfl, rfl, by omega, ?_⟩
    have hPS : p * S1 ≤ b * I1 :=
      Nat.le_trans (Nat.mul_le_mul_right S1 hP) (Nat.div_mul_le_self (b * I1) S1)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm I1 b]
    omega
  | repay _ _ _ rep _ hLe =>
    have hZ : rep = 0 := by omega
    subst hZ
    exact ⟨rfl, rfl, hS1, Nat.le_refl _⟩
  | resolveSweep =>
    exact ⟨rfl, rfl, hS1, Nat.le_refl _⟩

/-- Multi-step post-resolve `InsPoolTrace` preserves `F = 0`, `res = true`, positive shares,
    and non-decreasing cash per share `I1 * S2 ≤ I2 * S1`. -/
theorem insPoolTrace_resolved_cash_ratio {cap I1 S1 I2 F2 S2 : Nat} {r2 : Bool}
    (hS1 : 0 < S1) (tr : InsPoolTrace cap (I1, 0, S1, true) (I2, F2, S2, r2)) :
    F2 = 0 ∧ r2 = true ∧ 0 < S2 ∧ I1 * S2 ≤ I2 * S1 := by
  suffices ∀ st, InsPoolTrace cap (I1, 0, S1, true) st →
      st.2.1 = 0 ∧ st.2.2.2 = true ∧ 0 < st.2.2.1 ∧ I1 * st.2.2.1 ≤ st.1 * S1 from
    this (I2, F2, S2, r2) tr
  intro st hTr
  induction hTr with
  | refl => exact ⟨rfl, rfl, hS1, Nat.le_refl _⟩
  | @snoc mid last _ hStep ih =>
    rcases mid with ⟨Im, Fm, Sm, rm⟩
    rcases last with ⟨Il, Fl, Sl, rl⟩
    obtain ⟨hFm, hRm, hSm, hRatM⟩ := ih
    subst hFm
    subst hRm
    obtain ⟨hFl, hRl, hSl, hRatStep⟩ := insPoolStep_resolved_cash_ratio hSm hStep
    exact ⟨hFl, hRl, hSl, ratio_trans hSm hRatM hRatStep⟩

theorem div_add_le_div_add_ceilDivN {a b d : Nat} (hd : 0 < d) :
    (a + b) / d ≤ a / d + ceilDivN b d := by
  have hb : b ≤ ceilDivN b d * d := by
    unfold ceilDivN
    have hDiv := Nat.div_add_mod (b + d - 1) d
    have hMod : (b + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    rw [Nat.mul_comm] at hDiv
    omega
  have ha : a ≤ a / d * d + (d - 1) := by
    have hDiv := Nat.div_add_mod a d
    have hMod : a % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt a hd)
    rw [Nat.mul_comm] at hDiv
    omega
  have hSum : a + b < (a / d + ceilDivN b d + 1) * d := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr hSum)

/-- Core resolved-market payout bound: connects `xCap = floor(req * (I0 + F0) / S0)`,
    pre-resolve ratio + resolve write-off `(I0 + F0) * S_pre ≤ (I_res + U) * S0`,
    post-resolve ratio `I_res * S1 ≤ I1 * S_pre`, and `proratedClaimPayout ≤ pay` directly to
    `floor(burn * xCap / req) - ceilDivN (burn * U) S_pre ≤ pay` (and full-burn / zero-debt). -/
theorem prorated_cap_le_resolved_payout_plus_loss
    {burn req xCap I0 F0 S0 I_res U S_pre I1 S1 pay : Nat}
    (hReq : 0 < req) (hS0 : 0 < S0) (hS_pre : 0 < S_pre) (hS1 : 0 < S1)
    (hCap : xCap = req * (I0 + F0) / S0)
    (hPreRatio : (I0 + F0) * S_pre ≤ (I_res + U) * S0)
    (hPostRatio : I_res * S1 ≤ I1 * S_pre)
    (hPayGe : proratedClaimPayout burn I1 S1 xCap req ≤ pay) :
    burn * xCap / req - ceilDivN (burn * U) S_pre ≤ pay ∧
    (burn = req → xCap - ceilDivN (burn * U) S_pre ≤ pay) ∧
    (U = 0 → burn * xCap / req ≤ pay ∧ (burn = req → xCap ≤ pay)) := by
  have hCapLeLive : burn * xCap / req ≤ burn * (I0 + F0) / S0 :=
    prorated_cap_le_live_of_ratio hReq hS0 hS0 (Nat.le_refl _) hCap
  have hPro0 : proratedClaimPayout burn (I0 + F0) S0 xCap req = burn * xCap / req := by
    unfold proratedClaimPayout claimPayout
    exact Nat.min_eq_right hCapLeLive
  have h1 : proratedClaimPayout burn (I0 + F0) S0 xCap req ≤
      proratedClaimPayout burn (I_res + U) S_pre xCap req :=
    proratedClaimPayout_mono_of_ratio hS0 hS_pre hPreRatio
  have h2 : proratedClaimPayout burn (I_res + U) S_pre xCap req ≤
      proratedClaimPayout burn I_res S_pre xCap req + ceilDivN (burn * U) S_pre := by
    have hDiv : burn * (I_res + U) / S_pre ≤ burn * I_res / S_pre + ceilDivN (burn * U) S_pre := by
      rw [Nat.mul_add]
      exact div_add_le_div_add_ceilDivN hS_pre
    unfold proratedClaimPayout claimPayout
    omega
  have h3 : proratedClaimPayout burn I_res S_pre xCap req ≤
      proratedClaimPayout burn I1 S1 xCap req :=
    proratedClaimPayout_mono_of_ratio hS_pre hS1 hPostRatio
  have hMain : burn * xCap / req ≤ pay + ceilDivN (burn * U) S_pre := by
    rw [← hPro0]
    omega
  refine ⟨by omega, fun hFull => ?_, fun hU0 => ?_⟩
  · have hCan : burn * xCap / req = xCap := by
      rw [hFull]
      exact Nat.mul_div_cancel_left xCap hReq
    omega
  · have hCeil0 : ceilDivN (burn * U) S_pre = 0 := by
      rw [hU0, Nat.mul_zero]
      exact Nat.div_eq_of_lt (by omega)
    refine ⟨by omega, fun hFull => ?_⟩
    have hCan : burn * xCap / req = xCap := by
      rw [hFull]
      exact Nat.mul_div_cancel_left xCap hReq
    omega

/-- Transport `ProtectedInsReceipt` across any step preserving receipt `owner` and `data`. -/
theorem protectedInsReceipt_of_owner_data_eq {c1 c2 : Chain} {modId pool rKey owner : Pubkey}
    {sh p u xCap ld : Nat} {a1 a2 : ChainAcct}
    (hProt : ProtectedInsReceipt c1 modId pool rKey owner sh p u xCap ld)
    (h1 : c1.accts rKey = some a1) (h2 : c2.accts rKey = some a2)
    (hOwn : a2.owner = a1.owner) (hData : a2.data = a1.data) :
    ProtectedInsReceipt c2 modId pool rKey owner sh p u xCap ld := by
  obtain ⟨a0, hA0, hO0, hSz, hMag, hPool, hOwnP, hSh, hP, hU, hC, hLD⟩ := hProt
  have hEq : a0 = a1 := Option.some.inj (hA0.symm.trans h1)
  subst a0
  refine ⟨a2, h2, hOwn.trans hO0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hData]
    exact hSz
  · rw [hData]
    exact hMag
  · rw [hData]
    exact hPool
  · rw [hData]
    exact hOwnP
  · unfold fieldNat at hSh ⊢
    rw [hData]
    exact hSh
  · unfold fieldNat at hP ⊢
    rw [hData]
    exact hP
  · unfold fieldNat at hU ⊢
    rw [hData]
    exact hU
  · unfold fieldNat at hC ⊢
    rw [hData]
    exact hC
  · unfold fieldNat at hLD ⊢
    rw [hData]
    exact hLD

#print axioms insPoolStep_resolved_cash_ratio
#print axioms insPoolTrace_resolved_cash_ratio
#print axioms div_add_le_div_add_ceilDivN
#print axioms prorated_cap_le_resolved_payout_plus_loss

end Percolator.Verify.TypedInsResolvedExitMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitMath."
