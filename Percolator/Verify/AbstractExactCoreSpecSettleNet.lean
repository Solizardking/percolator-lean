import Percolator.Verify.AbstractExactCoreSpecSettleModel
import Percolator.Verify.TypedPnlSolvent
import LeanSVM.Verify.Hygiene
/-!
# Net-pool effect of the settlement sub-kernels (Issue #171, keystone)

The exact models are `UInt64` record updates. Solvency-style invariants need their `Nat`
meaning, which holds only because the compiled kernel succeeded without wrapping. This leaf
turns those success guards into one equation per kernel on `poolNet = R - P - F`.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleNet
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedPnlSolvent (poolNet)
open Percolator.Verify.AbstractExactCoreSpecSettleModel

/-- Routing `c` into a market raises `R - P - F` by exactly `c` when `realizedPool` does not wrap. -/
theorem credit_net {M : Market} {c : UInt64}
    (hb : M.realizedPool.toNat + (c.toNat - (minU c M.insFronted).toNat) < 2 ^ 64) :
    poolNet (creditMkt M c) - poolNet M = c.toNat := by
  have hmin := minU_toNat c M.insFronted
  have h1 : (M.insFronted - minU c M.insFronted).toNat = M.insFronted.toNat - (minU c M.insFronted).toNat :=
    toNat_sub_eq (by omega)
  have h2 : (c - minU c M.insFronted).toNat = c.toNat - (minU c M.insFronted).toNat := toNat_sub_eq (by omega)
  have h3 : (M.realizedPool + (c - minU c M.insFronted)).toNat =
      M.realizedPool.toNat + (c - minU c M.insFronted).toNat := toNat_add_eq (by omega)
  unfold poolNet creditMkt
  dsimp only
  omega

/-- A successful `writeOffShortfall` raises `R - P - F` by exactly the buffer charge. -/
theorem writeOffShortfall_net {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (ab : Bool)
    {s0 s s1 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (h : writeOffShortfall d m sf ab s = .ok ret s1) :
    poolNet (writeOffMkt M sf) - poolNet M = min sf.toNat M.buffer.toNat := by
  have hmin := minU_toNat sf M.buffer
  have key (hb : M.realizedPool.toNat +
      ((minU sf M.buffer).toNat - (minU (minU sf M.buffer) M.insFronted).toNat) < 2 ^ 64) :
      poolNet (writeOffMkt M sf) - poolNet M = min sf.toNat M.buffer.toNat := by
    rw [← hmin]
    exact credit_net
      (M := { M with buffer := M.buffer - minU sf M.buffer,
                     cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer }) hb
  have triv (hz : (minU sf M.buffer).toNat = 0) : poolNet (writeOffMkt M sf) - poolNet M =
      min sf.toNat M.buffer.toNat := key (by
    have := M.realizedPool.toNat_lt
    omega)
  unfold writeOffShortfall at h
  by_cases hs0 : (sf == 0) = true
  all_goals simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
  · exact triv (by
      rw [hmin, eq_of_beq hs0]
      exact Nat.zero_min _)
  · cases ab
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      have hcc : (if sf < M.buffer then sf else M.buffer) = minU sf M.buffer := rfl
      rw [hcc] at h
      by_cases hcp : minU sf M.buffer > 0
      all_goals simp only [hcp, ↓reduceIte] at h
      · ctx_peel h
        bd
        exact key (creditMarketFromLoser_bounds f _ _ _ c.rd c.rm c.rh c.rl hk).1
      · exact triv (congrArg UInt64.toNat (u64_eq_zero_of_not_pos hcp))

/-- A successful `capStep` raises `R - P - F` by exactly the collected capital. -/
theorem capStep_net {d m p lp : Ptr} (f : Frame d m p lp) (cap : UInt64)
    {s0 s s1 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (h : capStep d m cap s = .ok () s1) :
    poolNet (creditMkt M cap) - poolNet M = cap.toNat := by
  unfold capStep at h
  by_cases hq : cap > 0
  all_goals simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    exact credit_net (creditMarketFromLoser_bounds f cap _ _ c.rd c.rm c.rh c.rl h).1
  · refine credit_net ?_
    rw [u64_eq_zero_of_not_pos hq]
    have := M.realizedPool.toNat_lt
    simp only [UInt64.toNat_zero]
    omega

/-- A successful `settleFirewallLoss` raises `R - P - F` by burn + collected capital + buffer charge. -/
theorem settleFirewallLoss_net {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    {s s' : SvmState} (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    poolNet (firewallQ ⟨D, M, H, L⟩ posPnl loss).mkt - poolNet M =
      (fwBurn posPnl loss).toNat + (fwFree ⟨D, M, H, L⟩ posPnl loss + fwLock ⟨D, M, H, L⟩ posPnl loss).toNat +
        min (fwShortfall ⟨D, M, H, L⟩ posPnl loss).toNat M.buffer.toNat := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < posPnl then loss else posPnl) = fwBurn posPnl loss from rfl] at h
  bd
  obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f _ c hk
  ctx_peel h
  simp only [show (if loss - fwBurn posPnl loss < H.capital then loss - fwBurn posPnl loss else H.capital) =
    fwFree ⟨D, M, H, L⟩ posPnl loss from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  simp only [show (if loss - fwBurn posPnl loss - fwFree ⟨D, M, H, L⟩ posPnl loss < L.lockedMm
    then loss - fwBurn posPnl loss - fwFree ⟨D, M, H, L⟩ posPnl loss else L.lockedMm) =
    fwLock ⟨D, M, H, L⟩ posPnl loss from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, hL3, _⟩ := lockStep_spec f _ _ c rfl hk
  bd
  have hnW := writeOffShortfall_net f _ _ ab c hk
  obtain ⟨hret, hab, D2, M2, c, hD2, hM2, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  have hnC := capStep_net f _ c hk
  subst hret hD2 hM2 hM1 hH2 hH3 hL3
  have hB : poolNet { M with totalPosPnl := M.totalPosPnl - fwBurn posPnl loss } - poolNet M =
      (fwBurn posPnl loss).toNat := by
    have hsub := toNat_sub_eq hpbLe
    unfold poolNet
    dsimp only
    omega
  have hC : poolNet (firewallQ ⟨D, M, H, L⟩ posPnl loss).mkt -
      poolNet (writeOffMkt { M with totalPosPnl := M.totalPosPnl - fwBurn posPnl loss }
        (fwShortfall ⟨D, M, H, L⟩ posPnl loss)) =
      (fwFree ⟨D, M, H, L⟩ posPnl loss + fwLock ⟨D, M, H, L⟩ posPnl loss).toNat := hnC
  have hW : poolNet (writeOffMkt { M with totalPosPnl := M.totalPosPnl - fwBurn posPnl loss }
        (fwShortfall ⟨D, M, H, L⟩ posPnl loss)) -
      poolNet { M with totalPosPnl := M.totalPosPnl - fwBurn posPnl loss } =
      min (fwShortfall ⟨D, M, H, L⟩ posPnl loss).toNat M.buffer.toNat := hnW
  omega

/-- The fronting allowance never pushes `insFronted` past `u64::MAX`. -/
theorem winnerAvail_bound (M : Market) : (winnerAvail M).toNat + M.insFronted.toNat ≤ 2 ^ 64 - 1 := by
  have gen (capIns F ins : UInt64) :
      (if capIns > F then (if capIns - F < ins then capIns - F else ins) else 0).toNat + F.toNat ≤ 2 ^ 64 - 1 := by
    have hc := capIns.toNat_lt
    have hF := F.toNat_lt
    split
    · rename_i hgt
      have hgt' := UInt64.lt_iff_toNat_lt.mp hgt
      have hsub : (capIns - F).toNat = capIns.toNat - F.toNat := toNat_sub_eq (by omega)
      split
      · omega
      · rename_i hlt
        have hlt' : ¬ (capIns - F).toNat < ins.toNat := fun hx => hlt (UInt64.lt_iff_toNat_lt.mpr hx)
        omega
    · simp only [UInt64.toNat_zero]
      omega
  exact gen _ M.insFronted M.insurance

/-- Winner realization leaves `R - P - F` unchanged once the realized amount fits `totalPosPnl`. -/
theorem winnerQ_net (q : Quad) (pos : UInt64)
    (hle : winnerPath q.mkt pos ≠ 0 → pos.toNat ≤ q.mkt.totalPosPnl.toNat) :
    poolNet (winnerQ q pos).mkt = poolNet q.mkt := by
  unfold winnerQ
  split
  · rename_i h1
    have hc : q.mkt.totalPosPnl.toNat ≤ q.mkt.realizedPool.toNat ∧ 0 < q.mkt.totalPosPnl.toNat := by
      unfold winnerPath at h1
      split at h1
      · exact absurd h1 (by decide)
      · split at h1
        · assumption
        · split at h1
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
    have hp := hle (by
      rw [h1]
      decide)
    have e1 : (q.mkt.realizedPool - pos).toNat = q.mkt.realizedPool.toNat - pos.toNat := toNat_sub_eq (by omega)
    have e2 : (q.mkt.totalPosPnl - pos).toNat = q.mkt.totalPosPnl.toNat - pos.toNat := toNat_sub_eq hp
    unfold poolNet
    dsimp only
    omega
  · split
    · rename_i h1 h2
      have hc : 0 < q.mkt.maxFrontBps.toNat ∧ 0 < q.mkt.totalPosPnl.toNat ∧
          q.mkt.totalPosPnl.toNat ≤ q.mkt.realizedPool.toNat + (winnerAvail q.mkt).toNat ∧
          pos.toNat ≤ q.mkt.totalPosPnl.toNat := by
        unfold winnerPath at h2
        split at h2
        · exact absurd h2 (by decide)
        · split at h2
          · exact absurd h2 (by decide)
          · split at h2
            · assumption
            · exact absurd h2 (by decide)
      have hb := winnerAvail_bound q.mkt
      have hmin := minU_toNat pos q.mkt.realizedPool
      have e1 : (q.mkt.realizedPool - minU pos q.mkt.realizedPool).toNat =
          q.mkt.realizedPool.toNat - (minU pos q.mkt.realizedPool).toNat := toNat_sub_eq (by omega)
      have e2 : (pos - minU pos q.mkt.realizedPool).toNat = pos.toNat - (minU pos q.mkt.realizedPool).toNat :=
        toNat_sub_eq (by omega)
      have e3 : (q.mkt.insFronted + (pos - minU pos q.mkt.realizedPool)).toNat =
          q.mkt.insFronted.toNat + (pos - minU pos q.mkt.realizedPool).toNat := toNat_add_eq (by omega)
      have e4 : (q.mkt.totalPosPnl - pos).toNat = q.mkt.totalPosPnl.toNat - pos.toNat := toNat_sub_eq hc.2.2.2
      unfold poolNet
      dsimp only
      omega
    · rfl

/-- A successful `realizeWinnerPnl` leaves `R - P - F` unchanged. -/
theorem realizeWinnerPnl_net {d m p lp : Ptr} (f : Frame d m p lp) (pos ret : UInt64)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p pos s = .ok ret s') :
    poolNet (winnerQ ⟨D, M, H, L⟩ pos).mkt = poolNet M := by
  obtain ⟨hret, -⟩ := realizeWinnerPnl_exact f pos ret hD hM hH hL hSp h
  have hW := realizeWinnerPnl_spec f pos ret s s' hD hM hH hL hSp h
  refine winnerQ_net ⟨D, M, H, L⟩ pos (fun hne => ?_)
  rcases hW with ⟨hrp, -⟩ | ⟨-, hle, -⟩
  · have hz : winnerRet M pos = 0 := by
      unfold winnerRet
      rw [ite_eq_right hne]
    have hp0 : pos = 0 := hrp.symm.trans (hret.trans hz)
    exact absurd (show winnerPath M pos = 0 by
      unfold winnerPath
      rw [ite_eq_left (Or.inl hp0)]) hne
  · exact hle

end Percolator.Verify.AbstractExactCoreSpecSettleNet

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleNet."
