import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.TypedVaultQueueNiSteps
import Percolator.Verify.TypedVaultLpDelta
import LeanSVM.Verify.Hygiene

/-!
Loss-adjusted NAV-per-share ratio invariant and exact queued-withdrawal payout lower bound.

Tracks a rational `LossBudget` (`num / den`, initially `0 / 1`) that:
- NEVER increases on non-dilutive operations (other LPs' deposits/withdrawals, queue ops,
  `SetVaultMatcher`, Core deposits, external txs, slot ticks),
- increases ONLY by `loss / totalShares` on AMM trading / refresh / liquidation / takeover
  steps that actually realize a capital drop `loss = n1 - n2 > 0`.

Yields an EXACT (zero `+1` rounding slop) lower bound on LP A's `proratedClaimPayout`:
`proratedClaimPayout burn n0 s0 exitCap pending - ceilDiv (burn * L.num) L.den ≤`
`  proratedClaimPayout burn n1 s1 exitCap pending`.
-/

namespace Percolator.Verify.TypedVaultQueueLiveMath

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta

/-- Immutable vault config pins `percProg` and `vaultPortfolio` inside `cfg.vaultKey`. -/
def VaultConfigPinned (cfg : VaultLpConfig) (c : Chain) : Prop :=
  byteArrayReadPubkey (c.acctOrEmpty cfg.vaultKey).data PvOff.percProg.toNat = cfg.w.progId ∧
  byteArrayReadPubkey (c.acctOrEmpty cfg.vaultKey).data PvOff.vaultPortfolio.toNat = cfg.lpPflKey

/-- Combined live invariant across Vault state, open Vault LP portfolio, and pinned config. -/
def VaultLiveBound (cfg : VaultLpConfig) (c : Chain) : Prop :=
  VaultLive cfg.vaultProgId cfg.w.progId cfg.vaultKey cfg.lpPflKey c ∧
  OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey ∧
  VaultConfigPinned cfg c

theorem vaultLiveBound_to_vaultLiveAt {cfg : VaultLpConfig} {c : Chain}
    (h : VaultLiveBound cfg c) : VaultLiveAt cfg.vaultProgId cfg.vaultKey c :=
  ⟨h.1.1, h.1.2.2⟩

theorem vaultLive_of_open_and_liveAt {cfg : VaultLpConfig} {c : Chain}
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey) :
    VaultLive cfg.vaultProgId cfg.w.progId cfg.vaultKey cfg.lpPflKey c := by
  obtain ⟨a, ha, hRec, _⟩ := hOpen
  exact ⟨hLive.1, ⟨a, ha, hRec.1, hRec.2.1, hRec.2.2⟩, hLive.2⟩

/-- Rational cumulative per-share realised trading/takeover loss budget `num / den`. -/
structure LossBudget where
  num : Nat
  den : Nat
  denPos : 0 < den

/-- Zero loss budget (used before any loss-realizing AMM/takeover step). -/
def LossBudget.zero : LossBudget := ⟨0, 1, by decide⟩

/-- Accumulate a single same-supply AMM/takeover capital drop `loss` over `shares > 0`. -/
def LossBudget.addStep (L : LossBudget) (loss shares : Nat) (hSh : 0 < shares) : LossBudget :=
  if loss = 0 then L
  else ⟨L.num * shares + loss * L.den, L.den * shares, Nat.mul_pos L.denPos hSh⟩

/-- Ceiling division `⌈a / d⌉` for `d > 0`. -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

theorem ceilDiv_zero (d : Nat) (hd : 0 < d) : ceilDiv 0 d = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

theorem mul_le_ceilDiv_mul (a d : Nat) (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have hMod := Nat.mod_lt (a + d - 1) hd
  have hDiv := Nat.div_add_mod (a + d - 1) d
  rw [Nat.mul_comm] at hDiv
  omega

/-- Ratio lower-bound invariant: `n0 / s0 ≤ n1 / s1 + L.num / L.den`, cleared of denominators. -/
def LossBoundedRatio (n0 s0 n1 s1 : Nat) (L : LossBudget) : Prop :=
  n0 * s1 * L.den ≤ n1 * s0 * L.den + L.num * s0 * s1

theorem lossBoundedRatio_refl (n0 s0 : Nat) :
    LossBoundedRatio n0 s0 n0 s0 LossBudget.zero := by
  unfold LossBoundedRatio LossBudget.zero
  simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_refl _

/-- Non-dilutive steps (`n1 * s2 ≤ n2 * s1`, e.g., LP B deposit/withdraw, queue ops,
`SetVaultMatcher`, Core deposits, external txs, ticks) preserve `LossBoundedRatio` with
ZERO increase in `LossBudget`. -/
theorem lossBoundedRatio_nonDilutive {n0 s0 n1 s1 n2 s2 : Nat} {L : LossBudget}
    (h1Pos : 0 < s1) (hPrev : LossBoundedRatio n0 s0 n1 s1 L) (hStep : n1 * s2 ≤ n2 * s1) :
    LossBoundedRatio n0 s0 n2 s2 L := by
  unfold LossBoundedRatio at hPrev ⊢
  have hA : n0 * s1 * L.den * s2 ≤ (n1 * s0 * L.den + L.num * s0 * s1) * s2 :=
    Nat.mul_le_mul_right s2 hPrev
  have hB : n1 * s2 * (s0 * L.den) ≤ n2 * s1 * (s0 * L.den) :=
    Nat.mul_le_mul_right (s0 * L.den) hStep
  have hEq1 : n0 * s1 * L.den * s2 = n0 * s2 * L.den * s1 := by ac_rfl
  have hEq2 : (n1 * s0 * L.den + L.num * s0 * s1) * s2 =
      n1 * s2 * (s0 * L.den) + L.num * s0 * s2 * s1 := by
    rw [Nat.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have hEq3 : n2 * s1 * (s0 * L.den) + L.num * s0 * s2 * s1 =
      (n2 * s0 * L.den + L.num * s0 * s2) * s1 := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have hMul : n0 * s2 * L.den * s1 ≤ (n2 * s0 * L.den + L.num * s0 * s2) * s1 := by
    calc n0 * s2 * L.den * s1
        = n0 * s1 * L.den * s2 := hEq1.symm
      _ ≤ (n1 * s0 * L.den + L.num * s0 * s1) * s2 := hA
      _ = n1 * s2 * (s0 * L.den) + L.num * s0 * s2 * s1 := hEq2
      _ ≤ n2 * s1 * (s0 * L.den) + L.num * s0 * s2 * s1 := Nat.add_le_add_right hB _
      _ = (n2 * s0 * L.den + L.num * s0 * s2) * s1 := hEq3
  exact Nat.le_of_mul_le_mul_right hMul h1Pos

/-- Same-supply steps (`s2 = s1`, e.g., AMM fills, Core refreshes, liquidations, takeovers)
preserve `LossBoundedRatio` while adding ONLY `n1 - n2` (zero when `n1 ≤ n2`). -/
theorem lossBoundedRatio_sameShares {n0 s0 n1 s1 n2 s2 : Nat} {L : LossBudget}
    (h1Pos : 0 < s1) (hPrev : LossBoundedRatio n0 s0 n1 s1 L) (hSame : s2 = s1) :
    LossBoundedRatio n0 s0 n2 s2 (L.addStep (n1 - n2) s1 h1Pos) := by
  subst s2
  unfold LossBudget.addStep
  by_cases hZero : n1 - n2 = 0
  · simp only [hZero, ↓reduceIte]
    have hLe : n1 ≤ n2 := Nat.sub_eq_zero_iff_le.mp hZero
    exact lossBoundedRatio_nonDilutive h1Pos hPrev (Nat.mul_le_mul_right s1 hLe)
  · simp only [hZero, ↓reduceIte]
    unfold LossBoundedRatio at hPrev ⊢
    dsimp only
    have hGap : n1 ≤ n2 + (n1 - n2) := by omega
    have hMulPrev : n0 * s1 * L.den * s1 ≤ (n1 * s0 * L.den + L.num * s0 * s1) * s1 :=
      Nat.mul_le_mul_right s1 hPrev
    have hMulGap : n1 * (s0 * L.den * s1) ≤ (n2 + (n1 - n2)) * (s0 * L.den * s1) :=
      Nat.mul_le_mul_right (s0 * L.den * s1) hGap
    have hL : n0 * s1 * (L.den * s1) = n0 * s1 * L.den * s1 := by ac_rfl
    have hM : (n1 * s0 * L.den + L.num * s0 * s1) * s1 =
        n1 * (s0 * L.den * s1) + L.num * s1 * s0 * s1 := by
      rw [Nat.add_mul]
      congr 1
      · ac_rfl
      · ac_rfl
    have hR : (n2 + (n1 - n2)) * (s0 * L.den * s1) + L.num * s1 * s0 * s1 =
        n2 * s0 * (L.den * s1) + (L.num * s1 + (n1 - n2) * L.den) * s0 * s1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have e1 : n2 * (s0 * L.den * s1) = n2 * s0 * (L.den * s1) := by ac_rfl
      have e2 : (n1 - n2) * (s0 * L.den * s1) = (n1 - n2) * L.den * s0 * s1 := by ac_rfl
      rw [e1, e2]
      omega
    calc n0 * s1 * (L.den * s1)
        = n0 * s1 * L.den * s1 := hL
      _ ≤ (n1 * s0 * L.den + L.num * s0 * s1) * s1 := hMulPrev
      _ = n1 * (s0 * L.den * s1) + L.num * s1 * s0 * s1 := hM
      _ ≤ (n2 + (n1 - n2)) * (s0 * L.den * s1) + L.num * s1 * s0 * s1 := Nat.add_le_add_right hMulGap _
      _ = n2 * s0 * (L.den * s1) + (L.num * s1 + (n1 - n2) * L.den) * s0 * s1 := hR

/-- Exact (zero `+1` rounding error) queued-withdrawal payout lower bound under `LossBoundedRatio`:
LP A's live pro-rata payout is reduced by AT MOST `⌈burn * L.num / L.den⌉`. -/
theorem proratedClaimPayout_loss_bound {burn n0 s0 n1 s1 exitCap pending : Nat} {L : LossBudget}
    (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) :
    proratedClaimPayout burn n0 s0 exitCap pending - ceilDiv (burn * L.num) L.den ≤
      proratedClaimPayout burn n1 s1 exitCap pending := by
  have hLive : burn * n0 / s0 - ceilDiv (burn * L.num) L.den ≤ burn * n1 / s1 := by
    let q0 := burn * n0 / s0
    let q1 := burn * n1 / s1
    let r := ceilDiv (burn * L.num) L.den
    have hQ0 : q0 * s0 ≤ burn * n0 := Nat.div_mul_le_self (burn * n0) s0
    have hQ1 : burn * n1 < (q1 + 1) * s1 := by
      have hdm := Nat.div_add_mod (burn * n1) s1
      have hm := Nat.mod_lt (burn * n1) hS1
      change s1 * q1 + burn * n1 % s1 = burn * n1 at hdm
      rw [Nat.mul_comm] at hdm
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hR : burn * L.num ≤ r * L.den := mul_le_ceilDiv_mul (burn * L.num) L.den L.denPos
    have hDenPos : 0 < s0 * s1 * L.den := Nat.mul_pos (Nat.mul_pos hS0 hS1) L.denPos
    have hStep1 : q0 * (s0 * s1 * L.den) ≤ burn * (n0 * s1 * L.den) := by
      have := Nat.mul_le_mul_right (s1 * L.den) hQ0
      have e1 : q0 * s0 * (s1 * L.den) = q0 * (s0 * s1 * L.den) := by ac_rfl
      have e2 : burn * n0 * (s1 * L.den) = burn * (n0 * s1 * L.den) := by ac_rfl
      rwa [e1, e2] at this
    have hStep2 : burn * (n0 * s1 * L.den) ≤
        burn * n1 * (s0 * L.den) + burn * L.num * (s0 * s1) := by
      have := Nat.mul_le_mul_left burn hRatio
      have e1 : burn * (n1 * s0 * L.den + L.num * s0 * s1) =
          burn * n1 * (s0 * L.den) + burn * L.num * (s0 * s1) := by
        rw [Nat.mul_add]
        congr 1
        · ac_rfl
        · ac_rfl
      rwa [e1] at this
    have hStep3 : burn * n1 * (s0 * L.den) < (q1 + 1) * (s0 * s1 * L.den) := by
      have := Nat.mul_lt_mul_of_pos_right hQ1 (Nat.mul_pos hS0 L.denPos)
      have e1 : (q1 + 1) * s1 * (s0 * L.den) = (q1 + 1) * (s0 * s1 * L.den) := by ac_rfl
      rwa [e1] at this
    have hStep4 : burn * L.num * (s0 * s1) ≤ r * (s0 * s1 * L.den) := by
      have := Nat.mul_le_mul_right (s0 * s1) hR
      have e1 : r * L.den * (s0 * s1) = r * (s0 * s1 * L.den) := by ac_rfl
      rwa [e1] at this
    have hStrict : q0 * (s0 * s1 * L.den) < (q1 + r + 1) * (s0 * s1 * L.den) := by
      have eR : (q1 + 1) * (s0 * s1 * L.den) + r * (s0 * s1 * L.den) =
          (q1 + r + 1) * (s0 * s1 * L.den) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hLt : q0 < q1 + r + 1 := Nat.lt_of_mul_lt_mul_right hStrict
    exact Nat.sub_le_of_le_add (by omega)
  unfold proratedClaimPayout claimPayout
  have hM := Nat.min_le_left (burn * n0 / s0) (burn * exitCap / pending)
  have hM2 := Nat.min_le_right (burn * n0 / s0) (burn * exitCap / pending)
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.sub_le_sub_right hM _) hLive,
    Nat.le_trans (Nat.sub_le _ _) hM2⟩

/-- Zero-loss specialization: when `L.num = 0`, `proratedClaimPayout` is non-decreasing. -/
theorem proratedClaimPayout_zero_loss {burn n0 s0 n1 s1 exitCap pending : Nat} {L : LossBudget}
    (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) (hZero : L.num = 0) :
    proratedClaimPayout burn n0 s0 exitCap pending ≤
      proratedClaimPayout burn n1 s1 exitCap pending := by
  have hB := proratedClaimPayout_loss_bound (burn := burn) (exitCap := exitCap) (pending := pending)
    hS0 hS1 hRatio
  rw [hZero, Nat.mul_zero, ceilDiv_zero L.den L.denPos, Nat.sub_zero] at hB
  exact hB

/-- Full-claim specialization for LP A's snapshotted `exitCap = req * n0 / s0`:
LP A's payout on claiming all `req` queued shares is at least
`exitCap - ceilDiv (req * L.num) L.den`. -/
theorem request_cap_loss_bound {req n0 s0 n1 s1 : Nat} {L : LossBudget}
    (hReq : 0 < req) (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) :
    let exitCap := req * n0 / s0
    exitCap - ceilDiv (req * L.num) L.den ≤ proratedClaimPayout req n1 s1 exitCap req := by
  intro exitCap
  have hEq : proratedClaimPayout req n0 s0 exitCap req = exitCap := by
    unfold proratedClaimPayout claimPayout
    have hCap : req * exitCap / req = exitCap := Nat.mul_div_cancel_left exitCap hReq
    rw [hCap]
    exact Nat.min_self exitCap
  have hB := proratedClaimPayout_loss_bound (burn := req) (exitCap := exitCap) (pending := req)
    hS0 hS1 hRatio
  rwa [hEq] at hB

#print axioms lossBoundedRatio_nonDilutive
#print axioms lossBoundedRatio_sameShares
#print axioms proratedClaimPayout_loss_bound
#print axioms request_cap_loss_bound

end Percolator.Verify.TypedVaultQueueLiveMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveMath."
