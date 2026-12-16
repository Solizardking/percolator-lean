import Percolator.Verify.AbstractCoreInsModel
import Percolator.Verify.AbstractExactCoreSpecSettle

/-!
Compiled `realizeWinnerPnl` insurance and buffer bridge, from the exact post-state
`winnerQ` of `AbstractExactCoreSpecSettleModel` and pure cap algebra.
-/
namespace Percolator.Verify.AbstractCoreInsBufLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)
open Percolator.Core.Kernels.Specs (Frame Ctx minU minU_toNat u64_add_toNat)
open Percolator.Verify.AbstractExactCoreSpecSettleModel (Quad winnerQ winnerPath winnerAvail
  realizeWinnerPnl_exact)

/-- The exact compiled `availIns` bound, including the saturated NAV branch. -/
private theorem winner_avail_bounds (ins front cap : UInt64) :
    let avail := if cap > front then minU (cap - front) ins else 0
    avail.toNat ≤ ins.toNat ∧ (avail.toNat = 0 ∨ front.toNat + avail.toNat ≤ cap.toNat) := by
  dsimp only
  split
  · rename_i hc
    have hc' := UInt64.lt_iff_toNat_lt.mp hc
    rw [minU_toNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    exact ⟨Nat.min_le_right _ _, Or.inr (by omega)⟩
  · exact ⟨Nat.zero_le _, Or.inl rfl⟩

/-- The fronting cap behind `winnerAvail` stays within `maxFrontBps` of the insurance NAV. -/
private theorem winnerAvail_cap (M : Market) :
    ∃ cap : UInt64, cap.toNat * BPS_DEN.toNat ≤
        (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat ∧
      (winnerAvail M).toNat ≤ M.insurance.toNat ∧
      ((winnerAvail M).toNat = 0 ∨ M.insFronted.toNat + (winnerAvail M).toNat ≤ cap.toNat) := by
  let nav : UInt64 := if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then
    0xFFFFFFFFFFFFFFFF else M.insurance + M.insFronted
  have hsub : (0xFFFFFFFFFFFFFFFF - M.insFronted).toNat =
      18446744073709551615 - M.insFronted.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (Nat.le_of_lt_succ M.insFronted.toNat_lt))
  have hn : nav.toNat ≤ M.insurance.toNat + M.insFronted.toNat := by
    dsimp [nav]
    split
    · rename_i hc
      simp only [GT.gt, UInt64.lt_iff_toNat_lt, hsub] at hc
      change 18446744073709551615 ≤ _
      omega
    · rename_i hc
      simp only [GT.gt, UInt64.lt_iff_toNat_lt, hsub] at hc
      have := M.insFronted.toNat_lt
      rw [u64_add_toNat (by omega)]
      exact Nat.le_refl _
  refine ⟨_, ?_, winner_avail_bounds M.insurance M.insFronted _⟩
  split
  · rename_i hb
    have he : M.maxFrontBps.toNat = BPS_DEN.toNat := by
      simpa using congrArg UInt64.toNat (eq_of_beq hb)
    rw [he]
    exact Nat.mul_le_mul_right _ hn
  · rw [UInt64.toNat_ofNat', UInt16.toNat_toUInt64]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _))
      (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ hn))

/-- Pure insurance and buffer effect of the exact `realizeWinnerPnl` post-market `winnerQ`. -/
theorem winnerQ_effect (q : Quad) (pos : UInt64) :
    SettleEffect q.mkt (winnerQ q pos).mkt ∧ (winnerQ q pos).mkt.buffer = q.mkt.buffer := by
  unfold winnerQ
  split
  · exact ⟨effect_keep rfl rfl rfl rfl rfl, rfl⟩
  split
  · rename_i h2
    have hp : q.mkt.status = STATUS_ACTIVE ∧
        q.mkt.totalPosPnl.toNat ≤ q.mkt.realizedPool.toNat + (winnerAvail q.mkt).toNat ∧
        pos.toNat ≤ q.mkt.totalPosPnl.toNat := by
      unfold winnerPath at h2
      split at h2
      · exact absurd h2 (by decide)
      rename_i hn
      split at h2
      · exact absurd h2 (by decide)
      split at h2
      · rename_i hc
        exact ⟨Decidable.byContradiction fun hs => hn (Or.inr hs), hc.2.2⟩
      · exact absurd h2 (by decide)
    obtain ⟨cap, hCap, hAvail, hRoom⟩ := winnerAvail_cap q.mkt
    have hmin := minU_toNat pos q.mkt.realizedPool
    have hsub : (pos - minU pos q.mkt.realizedPool).toNat =
        pos.toNat - min pos.toNat q.mkt.realizedPool.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmin]
    generalize pos - minU pos q.mkt.realizedPool = a at hsub ⊢
    have hI : (q.mkt.insurance - a).toNat = q.mkt.insurance.toNat - a.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hF : (q.mkt.insFronted + a).toNat = q.mkt.insFronted.toNat + a.toNat := by
      have := cap.toNat_lt
      have := q.mkt.insFronted.toNat_lt
      exact u64_add_toNat (by omega)
    refine ⟨⟨⟨0, a.toNat, ?_, hF, Or.inl rfl, rfl,
      fun hr => absurd (hp.1.symm.trans hr) (by decide), ?_⟩, Nat.le_refl _⟩, rfl⟩
    · dsimp only
      omega
    · by_cases hz : a.toNat = 0
      · exact Or.inl hz
      · refine Or.inr ?_
        dsimp only
        rw [hI, hF, show q.mkt.insurance.toNat - a.toNat + (q.mkt.insFronted.toNat + a.toNat) =
          q.mkt.insurance.toNat + q.mkt.insFronted.toNat by omega]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hCap
  · exact ⟨effect_keep rfl rfl rfl rfl rfl, rfl⟩

/-- Compiled `realizeWinnerPnl` satisfies `InsSettleShape` (keep, pool pay,
or fronting `A` preserving `I + F` under the cap) and is a zero buffer
charge, from the exact spec `realizeWinnerPnl_exact`. -/
theorem compiled_realizeWinnerPnl_insBufShape {d m p lp : Ptr} (f : Frame d m p lp)
    (pos ret : UInt64) {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8)
    (run : Percolator.Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat := by
  obtain ⟨-, c⟩ := realizeWinnerPnl_exact f pos ret hD hM hH hL hSp run
  obtain ⟨eff, hB⟩ := winnerQ_effect ⟨D, M, H, L⟩ pos
  obtain ⟨hIns, hBuf⟩ := effect_shapes eff hm1 (hm2.trans c.rm)
  exact ⟨hIns, hBuf, congrArg UInt64.toNat
    ((congrArg Market.buffer (hm2.trans c.rm)).trans (hB.trans (congrArg Market.buffer hm1).symm))⟩

/-- Compiled `realizeWinnerPnl` satisfies both step laws. -/
theorem compiled_realizeWinnerPnl_laws {pid : Pubkey} {sg : List Pubkey} {d m p lp : Ptr}
    (f : Frame d m p lp) (pos ret : UInt64) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8)
    (run : Percolator.Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨hIns, hBuf, -⟩ :=
    compiled_realizeWinnerPnl_insBufShape f pos ret hD hM hH hL hSp run hm1 hm2
  exact ⟨mktInsStepLaw_of_insSettleShape hIns, mktBufStepLaw_of_settleChargeRecord hIns hBuf⟩

end Percolator.Verify.AbstractCoreInsBufLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreInsBufLink."
