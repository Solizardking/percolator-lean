import Percolator.Verify.AbstractExactCoreSpecSettleRelModel
import LeanSVM.Verify.Hygiene
/-!
# Pure algebra of the `settleAndRefreshLeg` model (Issue #171, keystone)

Record and Nat-arithmetic facts about the model of `AbstractExactCoreSpecSettleRelModel` that involve no
symbolic execution: zero-amount phases are the identity, the capital move of the firewall and the margin
sync balance (`Flow`), and a `Flow` yields the three-bucket market-credit conservation equation.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleAlgebra
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel

/-- A balance between `Dex` / `Market` records that leaves the portfolio alone holds over any portfolio. -/
theorem Flow.reframe {D D' : Dex} {M M' : Market} {H H2 : PortfolioHeader} {L L2 : Leg}
    (x : Flow ⟨D, M, H, L⟩ ⟨D', M', H, L⟩) : Flow ⟨D, M, H2, L2⟩ ⟨D', M', H2, L2⟩ := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := x
  exact ⟨x1, x2, x3, by simpa using x4, rfl, x6, x7, x8⟩

/-- A zero credit changes nothing. -/
theorem loser_zero (D : Dex) (M : Market) : loserD D M 0 = D ∧ loserM M 0 = M := by
  simp [loserD, loserM, minU_zero_left]

/-- A zero shortfall charges nothing. -/
theorem wo_zero (D : Dex) (M : Market) : woD D M 0 = D ∧ woM M 0 = M := by
  constructor
  · unfold woD loserD
    simp [minU_zero_left]
  · unfold woM loserM chargeM
    simp [minU_zero_left]

/-- A shortfall against an empty buffer charges nothing. -/
theorem wo_empty (D : Dex) (M : Market) (sf : UInt64) (hz : minU sf M.buffer = 0) :
    woD D M sf = D ∧ woM M sf = M := by
  constructor
  · show loserD { D with totalBuffer := D.totalBuffer - minU sf M.buffer } M (minU sf M.buffer) = D
    rw [hz]
    have h1 : { D with totalBuffer := D.totalBuffer - 0 } = D := by simp
    rw [h1]
    exact (loser_zero D M).1
  · show loserM (chargeM M sf) (minU sf M.buffer) = M
    rw [hz]
    have h2 : chargeM M sf = M := by
      show { M with buffer := M.buffer - minU sf M.buffer,
                    cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer } = M
      rw [hz]
      simp
    rw [h2]
    exact (loser_zero D M).2

/-- The capital move of the firewall balances: free capital and the leg's lock leave `totalCapital`. -/
theorem capMove (X : Dex) (Y : Market) (H : PortfolioHeader) (L : Leg) (fd ld : UInt64)
    (h1 : fd.toNat ≤ H.capital.toNat) (h2 : ld.toNat ≤ L.lockedMm.toNat) (h3 : fd.toNat + ld.toNat < 2 ^ 64)
    (hc : (fd + ld).toNat ≤ X.totalCapital.toNat) (hl : ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) :
    Flow ⟨X, Y, H, L⟩ ⟨{ X with totalCapital := X.totalCapital - (fd + ld) }, Y,
      { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld },
      { L with lockedMm := L.lockedMm - ld }⟩ := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  all_goals
    dsimp only
    u64_arith

/-- The margin sync balances: it only moves value between free capital and the leg's lock. -/
theorem syncFlow (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (cur : UInt64)
    (lf : LockFacts L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm) :
    Flow ⟨D, M, H, L⟩ ⟨D, M, syncH M H L, syncL cur M H L⟩ := by
  have h1 := lf.1
  have h2 := lf.2
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [syncH, syncL]
    omega
  · simp only [syncH, syncL]
    omega

/-- Three-bucket market-credit conservation (`insurance + buffer + rewards`) read off a `Flow`. -/
theorem Flow.credit {a b : Rec} (x : Flow a b) :
    b.dex.totalInsurance.toNat + b.dex.totalBuffer.toNat + b.dex.totalRewards.toNat +
      (a.mkt.insurance.toNat + a.mkt.buffer.toNat + a.mkt.rewardAccrued.toNat) =
    a.dex.totalInsurance.toNat + a.dex.totalBuffer.toNat + a.dex.totalRewards.toNat +
      (b.mkt.insurance.toNat + b.mkt.buffer.toNat + b.mkt.rewardAccrued.toNat) := by
  have h1 := x.ins
  have h2 := x.buf
  have h3 := congrArg UInt64.toNat x.rewD
  have h4 := congrArg UInt64.toNat x.rewM
  omega

/-- The firewall debits are bounded by the loss: they sum without wrapping and each fits its bucket. -/
theorem fw_bounds (H : PortfolioHeader) (L : Leg) (pp loss : UInt64) :
    (fwFd H pp loss).toNat ≤ H.capital.toNat ∧ (fwLd H L pp loss).toNat ≤ L.lockedMm.toNat ∧
    (fwFd H pp loss).toNat + (fwLd H L pp loss).toNat < 2 ^ 64 := by
  have h1 : (fwFd H pp loss).toNat = min (loss - minU loss pp).toNat H.capital.toNat := minU_toNat _ _
  have h2 : (fwLd H L pp loss).toNat = min (loss - minU loss pp - fwFd H pp loss).toNat L.lockedMm.toNat :=
    minU_toNat _ _
  have h3 := minU_toNat loss pp
  refine ⟨by omega, by omega, ?_⟩
  u64_arith

/-- Nothing is realized for a zero `posPnl`. -/
theorem winGo_zero (M : Market) : winGo M 0 = false := by
  simp_all [winGo]

/-- Nothing is realized outside an active market. -/
theorem winGo_inactive (M : Market) (pp : UInt64) (hs : (M.status != STATUS_ACTIVE) = true) :
    winGo M pp = false := by
  simp_all [winGo]

/-- A pool covering the whole market's positive PnL realizes. -/
theorem winGo_direct (M : Market) (pp : UInt64) (hp : ¬ (pp == 0) = true)
    (hs : ¬ (M.status != STATUS_ACTIVE) = true)
    (hd : (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true) :
    winGo M pp = true := by
  simp_all [winGo]

/-- With fronting enabled and an uncovered pool, realization is decided by the fronted test. -/
theorem winGo_front (M : Market) (pp : UInt64) (hp : ¬ (pp == 0) = true)
    (hs : ¬ (M.status != STATUS_ACTIVE) = true)
    (hd : ¬ (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true)
    (hf : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true) :
    winGo M pp = true ↔ (M.realizedPool + availOf M ≥ M.totalPosPnl ∧ pp ≤ M.totalPosPnl) := by
  simp_all [winGo]
  u64_arith

/-- An uncovered pool without fronting realizes nothing. -/
theorem winGo_none (M : Market) (pp : UInt64)
    (hd : ¬ (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true)
    (hf : ¬ (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true) :
    winGo M pp = false := by
  simp_all [winGo]
  intro _ _ h3
  u64_arith

/-- A realization the pool covers alone touches neither insurance nor the fronting counters. -/
theorem front_direct (D : Dex) (M : Market) (pp : UInt64) (hle : pp.toNat ≤ M.realizedPool.toNat) :
    frontD D M pp = { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp } ∧
    frontM M pp = { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp } := by
  have hm : minU pp M.realizedPool = pp := by
    apply UInt64.toNat_inj.mp
    rw [minU_toNat]
    omega
  simp [frontD, frontM, hm]

end Percolator.Verify.AbstractExactCoreSpecSettleAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleAlgebra."
