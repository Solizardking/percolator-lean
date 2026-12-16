import Percolator.Verify.AbstractExactCoreSpecSettleAlgebra
import Percolator.Verify.AbstractExactCoreSpecLiqLeg
import Percolator.Verify.AbstractTradeWire1
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the loss phases of `settleAndRefreshLeg` (Issue #171, keystone)

`creditMarketFromLoser`, `writeOffShortfall`, and `settleFirewallLoss`, each pinned once to its pure
model (`loserD` / `loserM`, `woD` / `woM`, `fwR`) together with the Nat-level `Flow` balance of the phase,
which carries the no-wrap facts of every checked add and sub the phase performs.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleLoss
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel
open Percolator.Verify.AbstractExactCoreSpecSettleAlgebra

variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- `creditMarketFromLoser` refines `loserD` / `loserM` exactly. -/
theorem loser_exact (f : Frame d m p lp) (cap : UInt64) (c : Ctx s0 s d m p lp D M H L)
    (h : creditMarketFromLoser d m cap s = .ok () t) :
    Ctx s0 t d m p lp (loserD D M cap) (loserM M cap) H L ∧
    Flow ⟨D, M, H, L⟩ ⟨loserD D M cap, loserM M cap, H, L⟩ := by
  obtain ⟨D', M', c', rfl, rfl, hmin, hsum⟩ := creditMarketFromLoser_spec f cap s t c.rd c.rm c.rh c.rl h
  obtain ⟨hR, hI⟩ := creditMarketFromLoser_bounds f cap s t c.rd c.rm c.rh c.rl h
  refine ⟨c.trans c', ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [loserD, loserM] at hsum ⊢
    u64_arith

/-- `writeOffShortfall` refines `woD` / `woM` exactly. -/
theorem writeOff_exact (f : Frame d m p lp) (sf : UInt64) (ab : Bool) {ret : UInt64}
    (c : Ctx s0 s d m p lp D M H L) (h : writeOffShortfall d m sf ab s = .ok ret t) :
    ret = sf ∧ Ctx s0 t d m p lp (woD D M sf) (woM M sf) H L ∧
    Flow ⟨D, M, H, L⟩ ⟨woD D M sf, woM M sf, H, L⟩ ∧ (sf ≠ 0 → ab = true) := by
  unfold writeOffShortfall at h
  by_cases hs0 : (sf == 0) = true
  all_goals simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    obtain rfl := eq_of_beq hs0
    rw [(wo_zero D M).1, (wo_zero D M).2]
    exact ⟨hr, c, Flow.refl _, fun hne => absurd rfl hne⟩
  · cases ab
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      rw [show (if sf < M.buffer then sf else M.buffer) = minU sf M.buffer from rfl] at h
      by_cases hcp : minU sf M.buffer > 0
      all_goals simp only [hcp, ↓reduceIte] at h
      · ctx_peel h
        bd
        obtain ⟨c2, fl⟩ := loser_exact f _ c hk
        obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        have fl0 : Flow ⟨D, M, H, L⟩ ⟨{ D with totalBuffer := D.totalBuffer - minU sf M.buffer }, chargeM M sf,
            H, L⟩ := by
          refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [chargeM]
          u64_arith
        exact ⟨hr, c2, fl0.trans fl, fun _ => rfl⟩
      · obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        obtain ⟨e1, e2⟩ := wo_empty D M sf (u64_eq_zero_of_not_pos hcp)
        rw [e1, e2]
        exact ⟨hr, c, Flow.refl _, fun _ => rfl⟩

/-- The capital debit and loser credit closing `settleFirewallLoss`. -/
theorem cap_exact (f : Frame d m p lp) (cap : UInt64) (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m cap s = .ok () t) :
    Ctx s0 t d m p lp (loserD { D with totalCapital := D.totalCapital - cap } M cap) (loserM M cap) H L ∧
    Flow ⟨{ D with totalCapital := D.totalCapital - cap }, M, H, L⟩
      ⟨loserD { D with totalCapital := D.totalCapital - cap } M cap, loserM M cap, H, L⟩ ∧
    cap.toNat ≤ D.totalCapital.toNat := by
  unfold capStep at h
  by_cases hq : cap > 0
  all_goals simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    obtain ⟨c2, fl⟩ := loser_exact f cap c h
    exact ⟨c2, fl, ro⟩
  · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    obtain rfl := u64_eq_zero_of_not_pos hq
    obtain ⟨e1, e2⟩ := loser_zero { D with totalCapital := D.totalCapital - 0 } M
    rw [e1, e2]
    exact ⟨by simpa using c, Flow.refl _, Nat.zero_le _⟩

/-- `settleFirewallLoss` refines `fwR` exactly: return pair, records, balances, and stack pointer. -/
theorem firewall_exact (f : Frame d m p lp) (pp loss : UInt64) (ab : Bool) {ret : UInt64 × UInt64}
    (c : Ctx s0 s d m p lp D M H L) (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) :
    ret = (pp - minU loss pp, fwSf H L pp loss) ∧
    Ctx s0 t d m p lp (fwR ⟨D, M, H, L⟩ pp loss).dex (fwR ⟨D, M, H, L⟩ pp loss).mkt
      (fwR ⟨D, M, H, L⟩ pp loss).hdr (fwR ⟨D, M, H, L⟩ pp loss).leg ∧
    Flow ⟨D, M, H, L⟩ (fwR ⟨D, M, H, L⟩ pp loss) ∧ (minU loss pp).toNat ≤ M.totalPosPnl.toNat ∧
    t.stackSp = s.stackSp ∧ (fwSf H L pp loss ≠ 0 → ab = true) := by
  have hsp := TypedCommitAndSplBridge.settleFirewallLoss_sp d m p lp pp loss ab h
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = minU loss pp from rfl] at h
  bd
  obtain ⟨M1, c, rfl, hpb⟩ := burnStep_spec f _ c hk
  ctx_peel h
  simp only [show (if loss - minU loss pp < H.capital then loss - minU loss pp else H.capital) =
    fwFd H pp loss from rfl] at h
  bd
  obtain ⟨H2, c, rfl⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  simp only [show (if loss - minU loss pp - fwFd H pp loss < L.lockedMm then loss - minU loss pp - fwFd H pp loss
    else L.lockedMm) = fwLd H L pp loss from rfl] at h
  bd
  obtain ⟨H3, L3, c, rfl, rfl, hlk⟩ := lockStep_spec f _ _ c rfl hk
  bd
  obtain ⟨hret, c, fw, hab⟩ := writeOff_exact f _ ab c hk
  bd
  obtain ⟨c, fc, hcap⟩ := cap_exact f _ c hk
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hr0 hret
  obtain ⟨b1, b2, b3⟩ := fw_bounds H L pp loss
  have g1 : Flow ⟨D, M, H, L⟩ ⟨D, burnM M pp loss, H, L⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : Flow ⟨D, burnM M pp loss, H, L⟩ ⟨woD D (burnM M pp loss) (fwSf H L pp loss),
    woM (burnM M pp loss) (fwSf H L pp loss), H, L⟩ := Flow.reframe fw
  have g3 := capMove (woD D (burnM M pp loss) (fwSf H L pp loss)) (woM (burnM M pp loss) (fwSf H L pp loss))
    H L (fwFd H pp loss) (fwLd H L pp loss) b1 b2 b3 hcap hlk
  exact ⟨rfl, c, ((g1.trans g2).trans g3).trans fc, hpb, hsp, hab⟩

end Percolator.Verify.AbstractExactCoreSpecSettleLoss

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleLoss."
