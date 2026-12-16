import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.AbstractVaultQueueNiSteps
import Percolator.Verify.AbstractVaultLpDelta
import LeanSVM.Verify.SharePoolAuto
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

namespace Percolator.Verify.AbstractVaultQueueLiveMath

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.AbstractVaultQueueNiSteps
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultLpDelta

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

/-! The rational `LossBudget`, `LossBoundedRatio` and their algebra are the LeanSVM library ones. -/
export LeanSVM.Verify.SharePoolAuto (LossBudget LossBudget.zero LossBudget.addStep LossBoundedRatio
  lossBoundedRatio_refl lossBoundedRatio_nonDilutive lossBoundedRatio_sameShares)
export LeanSVM.Verify.MathSpecs (ceilDiv ceilDiv_zero)

/-- Exact (zero `+1` rounding error) queued-withdrawal payout lower bound under `LossBoundedRatio`:
LP A's live pro-rata payout is reduced by AT MOST `⌈burn * L.num / L.den⌉`. -/
theorem proratedClaimPayout_loss_bound {burn n0 s0 n1 s1 exitCap pending : Nat} {L : LossBudget}
    (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) :
    proratedClaimPayout burn n0 s0 exitCap pending - ceilDiv (burn * L.num) L.den ≤
      proratedClaimPayout burn n1 s1 exitCap pending :=
  LeanSVM.Verify.SharePoolAuto.proratedClaimPayout_loss_bound hS0 hS1 hRatio

/-- Zero-loss specialization: when `L.num = 0`, `proratedClaimPayout` is non-decreasing. -/
theorem proratedClaimPayout_zero_loss {burn n0 s0 n1 s1 exitCap pending : Nat} {L : LossBudget}
    (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) (hZero : L.num = 0) :
    proratedClaimPayout burn n0 s0 exitCap pending ≤
      proratedClaimPayout burn n1 s1 exitCap pending :=
  LeanSVM.Verify.SharePoolAuto.proratedClaimPayout_zero_loss hS0 hS1 hRatio hZero

/-- Full-claim specialization for LP A's snapshotted `exitCap = req * n0 / s0`:
LP A's payout on claiming all `req` queued shares is at least
`exitCap - ceilDiv (req * L.num) L.den`. -/
theorem request_cap_loss_bound {req n0 s0 n1 s1 : Nat} {L : LossBudget}
    (hReq : 0 < req) (hS0 : 0 < s0) (hS1 : 0 < s1) (hRatio : LossBoundedRatio n0 s0 n1 s1 L) :
    let exitCap := req * n0 / s0
    exitCap - ceilDiv (req * L.num) L.den ≤ proratedClaimPayout req n1 s1 exitCap req :=
  LeanSVM.Verify.SharePoolAuto.request_cap_loss_bound hReq hS0 hS1 hRatio

end Percolator.Verify.AbstractVaultQueueLiveMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveMath."
