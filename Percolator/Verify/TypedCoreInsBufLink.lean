import Percolator.Verify.TypedBufferNavAndBounty
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractTradeWire2
import Percolator.Verify.AbstractTradeWire3
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.DispatchFrameTactic

/-!
Compiled insurance and buffer bridges for issue 107.

The winner bridge proves the exact fronting bound from the compiled saturated NAV,
cap calculation and availability check, with no external cap or arithmetic assumptions.
The shortfall bridge derives its addition bound from the compiled senior repayment.
The settlement bridge composes the actual gain or firewall loss execution, optional
active-to-wind-down flip, winner realization and margin synchronization.

The concrete witness executes both compiled kernels with `decide +kernel` and
instantiates the unconditional bridges. Dust routing uses the compiled exhaustive spec.

The Core record adapter below is conditional on its records. It does not derive them
from dispatch. The separate compiled withdrawal theorem derives signer membership and
both market laws from serialized execution. `combinedInsStep_withdrawal_obstruction`
proves why the existing combined insurance relation cannot cover signed cash withdrawals
at unchanged zero shares. This file therefore does not establish closure of issue 107.
-/
namespace Percolator.Verify.TypedCoreInsBufLink

open LeanSVM.Verify.DoStep LeanSVM.Verify.WireAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)
open Percolator.Core.Kernels.Specs (Frame PFrame Ctx minU minU_toNat
  realizeWinnerPnl_spec writeOffShortfall_spec u64_add_toNat)

private theorem acctIns_eq (a : ChainAcct) : acctMktInsurance a = (mktOf a).insurance := rfl
private theorem acctFront_eq (a : ChainAcct) :
    acctMktInsFronted a = (mktOf a).insFronted := rfl
private theorem acctStatus_eq (a : ChainAcct) : acctMktStatus a = (mktOf a).status := rfl
private theorem acctBps_eq (a : ChainAcct) :
    acctMktMaxFrontBps a = (mktOf a).maxFrontBps := rfl
private theorem acctBuf_eq (a : ChainAcct) : acctMktBuffer a = (mktOf a).buffer := rfl
private theorem acctInsAuth_eq (a : ChainAcct) :
    acctMktInsuranceAuth a = (mktOf a).insuranceAuth := rfl

/-- Buffer-status monotonicity composes (keep/flip chains). -/
private theorem bufStatusMono_trans {m1 m2 m3 : ChainAcct}
    (h1 : BufStatusMono m1 m2) (h2 : BufStatusMono m2 m3) : BufStatusMono m1 m3 := by
  rcases h1 with e1 | ⟨a1, w1⟩
  · rcases h2 with e2 | ⟨a2, w2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨e1.symm.trans a2, w2⟩
  · rcases h2 with e2 | ⟨a2, -⟩
    · exact Or.inr ⟨a1, e2.trans w1⟩
    · exact absurd (w1.symm.trans a2) (by decide)

/-- Buffer charges compose by adding the charges. -/
theorem bufChargeShape_trans {m1 m2 m3 : ChainAcct}
    (h1 : BufChargeShape m1 m2) (h2 : BufChargeShape m2 m3) : BufChargeShape m1 m3 := by
  obtain ⟨c1, hB1, hS1, hBps1⟩ := h1
  obtain ⟨c2, hB2, hS2, hBps2⟩ := h2
  exact ⟨c1 + c2, by omega, bufStatusMono_trans hS1 hS2, hBps2.trans hBps1⟩

/-- A buffer/status/bps-preserving transition is a zero charge. -/
theorem bufChargeShape_of_eq {m1 m2 : ChainAcct}
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1) : BufChargeShape m1 m2 :=
  ⟨0, by omega, Or.inl hS, hBps⟩

/-- The insurance and buffer projection of a winner realization. -/
private def WinnerEffect (M N : Market) : Prop :=
  ∃ A : Nat,
    N.insurance.toNat + A = M.insurance.toNat ∧
    N.insFronted.toNat = M.insFronted.toNat + A ∧
    N.status = M.status ∧ N.buffer = M.buffer ∧ N.maxFrontBps = M.maxFrontBps ∧
    (M.status = STATUS_RESOLVED → A = 0) ∧
    (A = 0 ∨ N.insFronted.toNat * BPS_DEN.toNat ≤
      (N.insurance.toNat + N.insFronted.toNat) * M.maxFrontBps.toNat)

private theorem winnerEffect_keep {M N : Market}
    (hI : N.insurance = M.insurance) (hF : N.insFronted = M.insFronted)
    (hS : N.status = M.status) (hB : N.buffer = M.buffer) (hC : N.maxFrontBps = M.maxFrontBps) :
    WinnerEffect M N := by
  exact ⟨0, by simp [hI], by simp [hF], hS, hB, hC, fun _ => rfl, Or.inl rfl⟩

open Percolator.Core.Kernels.Specs in
private theorem winnerEffect_fronted {d m p lp : Ptr} (f : Frame d m p lp)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret avail cap : UInt64}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hActive : M.status = STATUS_ACTIVE)
    (hAvail : avail.toNat ≤ M.insurance.toNat)
    (hRoom : avail.toNat = 0 ∨ M.insFronted.toNat + avail.toNat ≤ cap.toNat)
    (hCap : cap.toNat * BPS_DEN.toNat ≤
      (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat)
    (run : Percolator.Core.Kernels.realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s =
      .ok ret t) : WinnerEffect M (Market.read t m) := by
  obtain ⟨-, hcase⟩ := realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s t
    hD hM hH hL run
  rcases hcase with ⟨-, rfl, -⟩ | ⟨-, hTot, hPos, D', M', H', c, -, hN, -⟩
  · rw [hM]
    exact winnerEffect_keep rfl rfl rfl rfl rfl
  · rw [c.rm, hN]
    have hmin := minU_toNat pos M.realizedPool
    have hsub : (pos - minU pos M.realizedPool).toNat =
        pos.toNat - min pos.toNat M.realizedPool.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmin]
    have hA : (pos - minU pos M.realizedPool).toNat ≤ avail.toNat := by omega
    have hLe : (pos - minU pos M.realizedPool).toNat ≤ M.insurance.toNat := by omega
    have hNW : M.insFronted.toNat + (pos - minU pos M.realizedPool).toNat < 2 ^ 64 := by
      have := cap.toNat_lt
      rcases hRoom with hz | hb
      · have := M.insFronted.toNat_lt
        omega
      · omega
    have hI : (M.insurance - (pos - minU pos M.realizedPool)).toNat =
        M.insurance.toNat - (pos - minU pos M.realizedPool).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)
    have hF : (M.insFronted + (pos - minU pos M.realizedPool)).toNat =
        M.insFronted.toNat + (pos - minU pos M.realizedPool).toNat := u64_add_toNat hNW
    refine ⟨(pos - minU pos M.realizedPool).toNat, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only
      omega
    · exact hF
    · intro hr
      exact absurd (hActive.symm.trans hr) (by decide)
    · by_cases hz : (pos - minU pos M.realizedPool).toNat = 0
      · exact Or.inl hz
      · right
        have hb : M.insFronted.toNat + (pos - minU pos M.realizedPool).toNat ≤ cap.toNat := by
          rcases hRoom with h0 | hb
          · omega
          · omega
        have hmul := Nat.mul_le_mul_right BPS_DEN.toNat hb
        dsimp only
        rw [hI, hF]
        have hsum : M.insurance.toNat - (pos - minU pos M.realizedPool).toNat +
            (M.insFronted.toNat + (pos - minU pos M.realizedPool).toNat) =
            M.insurance.toNat + M.insFronted.toNat := by omega
        rw [hsum]
        exact Nat.le_trans hmul hCap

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

open Percolator.Core.Kernels.Specs in
private theorem winnerEffect_compiled {d m p lp : Ptr} (f : Frame d m p lp) (pos ret : UInt64)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (hSp : StackRoom s 8)
    (h : Percolator.Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret s') :
    WinnerEffect M (Market.read s' m) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold Percolator.Core.Kernels.realizeWinnerPnl at h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    rw [hM]
    exact winnerEffect_keep rfl rfl rfl rfl rfl
  ctx_peel h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    rw [c.rm]
    exact winnerEffect_keep rfl rfl rfl rfl rfl
  · rename_i hActive
    have ha : M.status = STATUS_ACTIVE := by simpa using hActive
    split at h
    · ctx_peel h
      obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      rw [c.rm]
      exact winnerEffect_keep rfl rfl rfl rfl rfl
    · ctx_peel h
      split at h
      · ctx_peel h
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
        by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
        all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        all_goals bd
        · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
          have hcap : nav.toNat * BPS_DEN.toNat ≤
              (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat := by
            have he : M.maxFrontBps.toNat = BPS_DEN.toNat := by
              have he := congrArg UInt64.toNat (eq_of_beq hb)
              simpa using he
            rw [he]
            exact Nat.mul_le_mul_right _ hn
          have hav := winner_avail_bounds M.insurance M.insFronted nav
          exact winnerEffect_fronted f c.rd c.rm c.rh c.rl ha hav.1 hav.2 hcap h
        · obtain ⟨-, hq, step⟩ := mulDiv64_step hSp hk
          have c := c.stackOnly f step.2.1
          have hcap : v.toNat * BPS_DEN.toNat ≤
              (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat := by
            rw [hq]
            have hdiv := Nat.div_mul_le_self (nav.toNat * M.maxFrontBps.toNat) BPS_DEN.toNat
            exact Nat.le_trans hdiv (Nat.mul_le_mul_right _ hn)
          have hav := winner_avail_bounds M.insurance M.insFronted v
          exact winnerEffect_fronted f c.rd c.rm c.rh c.rl ha hav.1 hav.2 hcap h
      · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        rw [c.rm]
        exact winnerEffect_keep rfl rfl rfl rfl rfl

/-- Compiled `realizeWinnerPnl` satisfies `InsSettleShape` (keep, pool pay,
or fronting `A` preserving `I + F` under the cap) and is a zero buffer
charge, from the compiled spec `realizeWinnerPnl_spec`. -/
theorem compiled_realizeWinnerPnl_insBufShape {d m p lp : Ptr} (f : Frame d m p lp)
    (pos ret : UInt64) {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8)
    (run : Percolator.Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat := by
  obtain ⟨A, hI, hF, hS, hB, hBps, hRes, hCap⟩ :=
    winnerEffect_compiled f pos ret hD hM hH hL hSp run
  simp only [InsSettleShape, acctIns_eq, acctFront_eq, acctStatus_eq, acctBps_eq,
    acctBuf_eq, hm1, hm2]
  have hBuf := congrArg UInt64.toNat hB
  exact ⟨⟨0, A, by omega, by omega, Or.inl hS, hBps, hRes, hCap⟩,
    bufChargeShape_of_eq (by simpa only [acctBuf_eq, hm1, hm2] using hBuf)
      (by simpa only [acctStatus_eq, hm1, hm2] using hS)
      (by simpa only [acctBps_eq, hm1, hm2] using hBps), hBuf⟩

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

open Percolator.Core.Kernels.Specs in
private theorem writeOff_insurance_noWrap {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold Percolator.Core.Kernels.writeOffShortfall at h
  by_cases hz : (sf == 0) = true
  · have he := eq_of_beq hz
    rw [he, minU_zero_left, minU_zero_left]
    simpa using M.insurance.toNat_lt
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    cases allowBankrupt
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize he : (if sf < M.buffer then sf else M.buffer) = charge at h
      have he' : minU sf M.buffer = charge := he
      rw [he']
      by_cases hc : charge > 0
      · simp only [hc, ↓reduceIte] at h
        ctx_peel h
        bd
        exact (creditMarketFromLoser_bounds f charge _ _ c.rd c.rm c.rh c.rl hk).2
      · have hzero := u64_eq_zero_of_not_pos hc
        rw [hzero, minU_zero_left]
        simpa using M.insurance.toNat_lt

/-- Compiled `writeOffShortfall` charges `minU sf buffer` from the buffer
and repays `minU chg insFronted` senior from fronted back into insurance
(`InsSettleShape` repay), preserving status and bps, from the compiled spec
`writeOffShortfall_spec`. -/
theorem compiled_writeOffShortfall_insBufShape {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (run : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧ ret = sf ∧
      (acctMktBuffer m2).toNat + (minU sf M.buffer).toNat = (acctMktBuffer m1).toNat ∧
      acctMktStatus m2 = acctMktStatus m1 := by
  have hNW := writeOff_insurance_noWrap f sf ret allowBankrupt hD hM hH hL run
  obtain ⟨hret, hcase⟩ :=
    writeOffShortfall_spec f sf ret allowBankrupt s s' hD hM hH hL run
  rcases hcase with ⟨hsf0, c⟩ | ⟨-, -, D', M', c, -, hMp, -, -, -⟩
  · have hm : mktOf m2 = mktOf m1 := hm2.trans (c.rm.trans hm1.symm)
    have hchg0 : (minU sf M.buffer).toNat = 0 := by simp [minU_toNat, hsf0]
    have hB : (acctMktBuffer m2).toNat + (minU sf M.buffer).toNat = (acctMktBuffer m1).toNat := by
      rw [acctBuf_eq, acctBuf_eq, hm]
      omega
    exact ⟨insSettleShape_keep (congrArg Market.status hm)
        (congrArg (UInt64.toNat ∘ Market.insurance) hm)
        (congrArg (UInt64.toNat ∘ Market.insFronted) hm) (congrArg Market.maxFrontBps hm),
      bufChargeShape_of_eq (by rw [acctBuf_eq, acctBuf_eq, hm])
        (congrArg Market.status hm) (congrArg Market.maxFrontBps hm),
      hret, hB, congrArg Market.status hm⟩
  · have e2 := hm2.trans (c.rm.trans hMp)
    have hS : acctMktStatus m2 = acctMktStatus m1 := by rw [acctStatus_eq, acctStatus_eq, hm1, e2]
    have hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1 := by
      rw [acctBps_eq, acctBps_eq, hm1, e2]
    have hleF : (minU (minU sf M.buffer) M.insFronted).toNat ≤ M.insFronted.toNat :=
      (minU_toNat ..).symm ▸ Nat.min_le_right _ _
    have hleB : (minU sf M.buffer).toNat ≤ M.buffer.toNat :=
      (minU_toNat ..).symm ▸ Nat.min_le_right _ _
    have hI2 : (acctMktInsurance m2).toNat =
        (acctMktInsurance m1).toNat + (minU (minU sf M.buffer) M.insFronted).toNat := by
      rw [acctIns_eq, acctIns_eq, hm1, e2]
      exact u64_add_toNat_noWrap hNW
    have hF2 : (acctMktInsFronted m2).toNat +
        (minU (minU sf M.buffer) M.insFronted).toNat = (acctMktInsFronted m1).toNat := by
      rw [acctFront_eq, acctFront_eq, hm1, e2,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hleF)]
      omega
    have hB : (acctMktBuffer m2).toNat + (minU sf M.buffer).toNat = (acctMktBuffer m1).toNat := by
      rw [acctBuf_eq, acctBuf_eq, hm1, e2,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hleB)]
      omega
    exact ⟨insSettleShape_repay hS hI2 hF2 hBps, ⟨_, hB, Or.inl hS, hBps⟩, hret, hB, hS⟩

/-- Compiled `writeOffShortfall` satisfies both step laws. -/
theorem compiled_writeOffShortfall_laws {pid : Pubkey} {sg : List Pubkey} {d m p lp : Ptr}
    (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (run : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨hIns, hBuf, -⟩ :=
    compiled_writeOffShortfall_insBufShape f sf ret allowBankrupt hD hM hH hL run hm1 hm2
  exact ⟨mktInsStepLaw_of_insSettleShape hIns, mktBufStepLaw_of_settleChargeRecord hIns hBuf⟩

/-- A compositional projection of the actual settlement stages. -/
def SettleEffect (M N : Market) : Prop :=
  (∃ R A : Nat,
    N.insurance.toNat + A = M.insurance.toNat + R ∧
    N.insFronted.toNat + R = M.insFronted.toNat + A ∧
    (N.status = M.status ∨ (M.status = STATUS_ACTIVE ∧ N.status = STATUS_WINDDOWN)) ∧
    N.maxFrontBps = M.maxFrontBps ∧ (M.status = STATUS_RESOLVED → A = 0) ∧
    (A = 0 ∨ N.insFronted.toNat * BPS_DEN.toNat ≤
      (N.insurance.toNat + N.insFronted.toNat) * M.maxFrontBps.toNat)) ∧
    N.buffer.toNat ≤ M.buffer.toNat

theorem effect_keep {M N : Market}
    (hI : N.insurance = M.insurance) (hF : N.insFronted = M.insFronted)
    (hS : N.status = M.status) (hB : N.buffer = M.buffer) (hC : N.maxFrontBps = M.maxFrontBps) :
    SettleEffect M N := by
  exact ⟨⟨0, 0, by simp [hI], by simp [hF], Or.inl hS, hC, fun _ => rfl, Or.inl rfl⟩,
    by rw [hB]
       exact Nat.le_refl _⟩

private theorem effect_of_winner {M N : Market} (h : WinnerEffect M N) : SettleEffect M N := by
  obtain ⟨A, hI, hF, hS, hB, hC, hRes, hCap⟩ := h
  exact ⟨⟨0, A, by omega, by omega, Or.inl hS, hC, hRes, hCap⟩, by
    rw [hB]
    exact Nat.le_refl _⟩

theorem effect_flip (M : Market) (ha : M.status = STATUS_ACTIVE) :
    SettleEffect M { M with status := STATUS_WINDDOWN } := by
  exact ⟨⟨0, 0, by simp, by simp, Or.inr ⟨ha, rfl⟩, rfl, fun _ => rfl, Or.inl rfl⟩,
    Nat.le_refl _⟩

theorem effect_trans {M1 M2 M3 : Market}
    (h1 : SettleEffect M1 M2) (h2 : SettleEffect M2 M3) : SettleEffect M1 M3 := by
  obtain ⟨R1, A1, hI1, hF1, hSt1, hBps1, hRes1, hCap1⟩ := h1.1
  obtain ⟨R2, A2, hI2, hF2, hSt2, hBps2, hRes2, hCap2⟩ := h2.1
  refine ⟨?_, Nat.le_trans h2.2 h1.2⟩
  refine ⟨R1 + R2, A1 + A2, by omega, by omega, ?_, hBps2.trans hBps1, ?_, ?_⟩
  · rcases hSt1 with e1 | ⟨a1, w1⟩
    · rcases hSt2 with e2 | ⟨a2, w2⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr ⟨e1.symm.trans a2, w2⟩
    · rcases hSt2 with e2 | ⟨a2, -⟩
      · exact Or.inr ⟨a1, e2.trans w1⟩
      · exact absurd (w1.symm.trans a2) (by decide)
  · intro hs1res
    have ha1 : A1 = 0 := hRes1 hs1res
    rcases hSt1 with e1 | ⟨a1, -⟩
    · have ha2 : A2 = 0 := hRes2 (e1.trans hs1res)
      omega
    · exact absurd (a1.symm.trans hs1res) (by decide)
  · rcases hCap2 with ha2 | hcap2
    · subst ha2
      rcases hCap1 with ha1 | hcap1
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        have hle := Nat.mul_le_mul (show M3.insFronted.toNat ≤ M2.insFronted.toNat by omega)
          (Nat.le_refl BPS_DEN.toNat)
        rw [show M3.insurance.toNat + M3.insFronted.toNat = M2.insurance.toNat + M2.insFronted.toNat
          by omega]
        omega
    · refine Or.inr ?_
      rw [congrArg UInt16.toNat hBps1] at hcap2
      exact hcap2

theorem effect_shapes {M N : Market} {m1 m2 : ChainAcct}
    (h : SettleEffect M N) (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = N) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨hIns, hB⟩ := h
  have hi : InsSettleShape m1 m2 := by
    simpa only [InsSettleShape, acctIns_eq, acctFront_eq, acctStatus_eq, acctBps_eq, hm1, hm2] using hIns
  obtain ⟨R, A, hI, hF, hS, hC, -⟩ := hIns
  refine ⟨hi, M.buffer.toNat - N.buffer.toNat, ?_, ?_, ?_⟩
  · rw [acctBuf_eq, acctBuf_eq, hm1, hm2]
    omega
  · simpa only [BufStatusMono, acctStatus_eq, hm1, hm2] using hS
  · simpa only [acctBps_eq, hm1, hm2] using hC

open Percolator.Core.Kernels.Specs in
private theorem credit_effect {d m p lp : Ptr} (f : Frame d m p lp) (amount : UInt64)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.creditMarketFromLoser d m amount s = .ok () t) :
    (∃ D' N, Ctx s t d m p lp D' N H L ∧ SettleEffect M N) := by
  obtain ⟨D', N, c, -, hN, -⟩ := creditMarketFromLoser_spec f amount s t hD hM hH hL h
  have hNW := (creditMarketFromLoser_bounds f amount s t hD hM hH hL h).2
  refine ⟨D', N, c, ?_⟩
  rw [hN]
  have hmin := minU_toNat amount M.insFronted
  refine ⟨⟨(minU amount M.insFronted).toNat, 0, ?_, ?_, Or.inl rfl, rfl,
    fun _ => rfl, Or.inl rfl⟩, Nat.le_refl _⟩
  · dsimp only
    rw [u64_add_toNat hNW]
    omega
  · dsimp only
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

open Percolator.Core.Kernels.Specs in
private theorem writeOff_effect {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (ab : Bool) {s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.writeOffShortfall d m sf ab s = .ok ret t) :
    ∃ D' N, Ctx s t d m p lp D' N H L ∧ SettleEffect M N := by
  have hNW := writeOff_insurance_noWrap f sf ret ab hD hM hH hL h
  obtain ⟨-, hcase⟩ := writeOffShortfall_spec f sf ret ab s t hD hM hH hL h
  rcases hcase with ⟨-, c⟩ | ⟨-, -, D', N, c, -, hN, -⟩
  · exact ⟨D, M, c, effect_keep rfl rfl rfl rfl rfl⟩
  · refine ⟨D', N, c, ?_⟩
    rw [hN]
    have hmin := minU_toNat (minU sf M.buffer) M.insFronted
    have hcharge := minU_toNat sf M.buffer
    refine ⟨⟨(minU (minU sf M.buffer) M.insFronted).toNat, 0, ?_, ?_, Or.inl rfl, rfl,
      fun _ => rfl, Or.inl rfl⟩, ?_⟩
    · dsimp only
      rw [u64_add_toNat hNW]
      omega
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega

open Percolator.Core.Kernels.Specs in
private theorem firewall_effect {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    ∃ D' N H' L', Ctx s t d m p lp D' N H' L' ∧ SettleEffect M N := by
  let pb := minU loss pos
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, -⟩ := burnStep_spec f pb c hk
  have e1 : SettleEffect M M1 := by
    rw [hM1]
    exact effect_keep rfl rfl rfl rfl rfl
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, -⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, -⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨D2, M2, c2, e2⟩ := writeOff_effect f _ _ ab c.rd c.rm c.rh c.rl hk
  have c := c.trans c2
  have eff := effect_trans e1 e2
  unfold capStep at h
  by_cases hc : fd + ld > 0
  · simp only [hc, ↓reduceIte, bind_assoc] at h
    ctx_peel h
    bd
    obtain ⟨D3, M3, c3, e3⟩ := credit_effect f _ c.rd c.rm c.rh c.rl hk
    have c := c.trans c3
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨D3, M3, H3, L3, c, effect_trans eff e3⟩
  · simp only [hc, ↓reduceIte, pure_bind] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨D2, M2, H3, L3, c, eff⟩

open Percolator.Core.Kernels.Specs in
private theorem tail_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p i) = L)
    (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 →
      Percolator.Core.Kernels.realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p i cur pp sf s = .ok ret t) : SettleEffect M (Market.read t m) := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s1 hk
  have eff := effect_of_winner (winnerEffect_compiled f pp v hD hM hH hL (room.mono (by omega)) hk)
  obtain ⟨D1, M1, H1, c, -⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s s1 hD hM hH hL (room.mono (by omega)) hk)
  rw [c.rm] at eff
  have step := hRW _ _ _ _ (room.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have room1 := StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))
  bdn v2 s2 hk2
  obtain ⟨_, _, _, _, c2, -⟩ := syncLegMargins_spec pf hi cur _ s2 c.rd c.rm c.rh c.rl room1 hk2
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  rwa [c2.rm]

open Percolator.Core.Kernels.Specs in
private theorem fin_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur k pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p i) = L)
    (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 →
      Percolator.Core.Kernels.realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p i cur k pp sf s = .ok ret t) : SettleEffect M (Market.read t m) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (Percolator.Core.Kernels.legPtrAt p i) D M H L :=
    ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact tail_effect pf hi cur pp sf ret c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq room (storeU64_sp hk)) hRW h

open Percolator.Core.Kernels.Specs in
theorem settle_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p i) = L) (room : StackRoom s 56)
    (h : Percolator.Core.Kernels.settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    SettleEffect M (Market.read t m) := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  have f := pf.leg hi
  have c : Ctx s s d m p (Percolator.Core.Kernels.legPtrAt p i) D M H L :=
    ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold Percolator.Core.Kernels.settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    ctx_peel h
    have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = k at h
    by_cases hg : k > L.entryK
    · simp only [hg, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨-, step⟩ := mulDiv64Sat_spec hd (room.mono (by omega)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨-, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have eff := fin_effect pf hi cur k pn 0 ret c.rd c.rm c.rh c.rl
        (StackStep.room_after room (StackStep.of_sp step.1 spB)) hRW h
      have pre : SettleEffect M
          { M with totalPosPnl := M.totalPosPnl + Percolator.Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl } :=
        effect_keep rfl rfl rfl rfl rfl
      exact effect_trans pre eff
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > k
      · simp only [hl, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨-, step⟩ := mulDiv64CeilSat_spec hd (room.mono (by omega)) hk1
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        obtain ⟨D1, M1, H1, L1, cB, eff⟩ := firewall_effect f L.posPnl loss ab c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have st : StackStep s sB 8 := StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2)
        by_cases hs : x.snd > 0
        · simp only [hs, ↓reduceIte] at h
          ctx_peel h
          by_cases hf : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [hf, ↓reduceIte] at h
            have ha : M1.status = STATUS_ACTIVE := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hf
              exact hf.1
            setM Market.read_after_set_status
            exact effect_trans (effect_trans eff (effect_flip M1 ha))
              (fin_effect pf hi cur k x.fst x.snd ret c.rd c.rm c.rh c.rl
                (StackStep.room_after room (StackStep.of_sp st (storeU8_sp hk))) hRW h)
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
            exact effect_trans eff (fin_effect pf hi cur k x.fst x.snd ret c.rd c.rm c.rh c.rl
              (StackStep.room_after room st) hRW h)
        · simp only [hs, ↓reduceIte] at h
          exact effect_trans eff (fin_effect pf hi cur k x.fst x.snd ret c.rd c.rm c.rh c.rl
            (StackStep.room_after room st) hRW h)
      · simp only [hl, ↓reduceIte] at h
        exact fin_effect pf hi cur k _ 0 ret hD hM hH hL (room.mono (by omega)) hRW h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact tail_effect pf hi cur _ 0 ret hD hM hH hL (room.mono (by omega)) hRW h

/-- Both settlement shapes and laws, derived from the actual compiled stages.
The firewall charges shortfall before crediting loser payments. The optional wind-down
flip precedes winner realization. Margin synchronization preserves market fields. -/
theorem compiled_settleAndRefreshLeg_insBufShape {pid : Pubkey} {sg : List Pubkey}
    {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8))
    (run : Percolator.Core.Kernels.settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      ∃ M', Market.read s' m = M' ∧ mktOf m2 = M' := by
  have eff := settle_effect pf hi curSlot ab hD hM hH hL hSp run
  obtain ⟨hIns, hBuf⟩ := effect_shapes eff hm1 hm2
  exact ⟨hIns, hBuf, mktInsStepLaw_of_insSettleShape hIns,
    mktBufStepLaw_of_settleChargeRecord hIns hBuf, Market.read s' m, rfl, hm2⟩

private theorem stageResidual_props (a b : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageResidual a b D M).2 =
      (TypedDustRouting.stageResidual a b (Dex.readBytes ByteArray.empty) M).2 ∧
    (TypedDustRouting.stageResidual a b D M).2.status = M.status ∧
    (TypedDustRouting.stageResidual a b D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.stageResidual
  by_cases h1 : M.realizedPool > 0
  all_goals cases a
  all_goals cases b
  all_goals simp [h1]

private theorem stageOrphanIns_props (a b : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanIns a b D M).2 =
      (TypedDustRouting.stageOrphanIns a b (Dex.readBytes ByteArray.empty) M).2 ∧
    (TypedDustRouting.stageOrphanIns a b D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanIns a b D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.stageOrphanIns
  by_cases h1 : M.insurance > 0
  all_goals cases a
  all_goals cases b
  all_goals simp [h1]

private theorem stageOrphanBuf_props (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanBuf a b c D M).2 =
      (TypedDustRouting.stageOrphanBuf a b c (Dex.readBytes ByteArray.empty) M).2 ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.stageOrphanBuf
  by_cases h1 : M.buffer > 0
  all_goals cases a
  all_goals cases b
  all_goals cases c
  all_goals simp [h1]

/-- The compiled dust sweep's market projection does not depend on the dex
input (the dex fields only move in the first components of each stage). -/
theorem dustSweepSpec_snd_indep (a b c : Bool) (D1 D2 : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D1 M).2 =
      (TypedDustRouting.dustSweepSpec a b c D2 M).2 := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stageResidual_props a c D1 M).1, (stageResidual_props a c D2 M).1]
  rw [(stageOrphanIns_props a c _ _).1]
  symm
  rw [(stageOrphanIns_props a c _ _).1]
  symm
  rw [(stageOrphanBuf_props a b c _ _).1]
  symm
  rw [(stageOrphanBuf_props a b c _ _).1]

/-- The compiled dust sweep never changes the market status. -/
theorem dustSweepSpec_status (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D M).2.status = M.status := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stageOrphanBuf_props a b c _ _).2.1, (stageOrphanIns_props a c _ _).2.1,
    (stageResidual_props a c D M).2.1]

/-- The compiled dust sweep never changes the outstanding positive PnL. -/
theorem dustSweepSpec_totalPosPnl (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stageOrphanBuf_props a b c _ _).2.2, (stageOrphanIns_props a c _ _).2.2,
    (stageResidual_props a c D M).2.2]

/-- Compiled `sweepResolvedDust` on a resolved market with no outstanding
positive PnL satisfies `BufResolvedSweep` and both step laws, from
`resolved_dust_routing_exhaustive`. -/
theorem compiled_sweepResolvedDust_bufRouting {pid : Pubkey} {sg : List Pubkey}
    {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (run : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t)
    (hPos : (Market.read s m).totalPosPnl = 0)
    (hRes : (Market.read s m).status = STATUS_RESOLVED)
    (hNW : (Market.read s m).insurance.toNat + (Market.read s m).realizedPool.toNat +
      (Market.read s m).buffer.toNat < 2 ^ 64)
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = Market.read s m)
    (hm2 : mktOf m2 = Market.read t m) :
    BufResolvedSweep m1 m2 ∧ MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨⟨-, hM⟩, -, ⟨-, hFront0, hInsEq, -, hBufEq⟩, -, -⟩ :=
    TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hPos hRes run
  have hS1 : acctMktStatus m1 = STATUS_RESOLVED := by rw [acctStatus_eq, hm1, hRes]
  have hS2 : acctMktStatus m2 = STATUS_RESOLVED := by
    rw [acctStatus_eq, hm2, hM, dustSweepSpec_status, hRes]
  have hF2 : (acctMktInsFronted m2).toNat = 0 := by
    rw [acctFront_eq, hm2, hFront0]
    rfl
  have ht1 : (mktOf m1).totalPosPnl = 0 := hm1 ▸ hPos
  have ht2' : (mktOf m2).totalPosPnl = 0 := by rw [hm2, hM, dustSweepSpec_totalPosPnl, hPos]
  have hpre : bufPreSweep m1 m2 = mktOf m1 := by
    have hst : (mktOf m1).status ≠ STATUS_WINDDOWN := by
      rw [hm1, hRes]
      decide
    unfold bufPreSweep
    simp [hst, ht1, ht2']
    rw [← ht1]
  have hRouting : BufResolvedRouting m1 m2 := by
    show (mktOf m2).totalPosPnl.toNat ≤ (mktOf m1).totalPosPnl.toNat ∧
      mktOf m2 = (if (bufPreSweep m1 m2).totalPosPnl = 0 then
          (TypedDustRouting.dustSweepSpec
            (decide ((bufPreSweep m1 m2).insuranceAuth ≠ Pubkey.zero))
            (decide ((bufPreSweep m1 m2).bufferAuth ≠ Pubkey.zero))
            (decide ((bufPreSweep m1 m2).rewardRecipient ≠ Pubkey.zero))
            (Dex.readBytes ByteArray.empty) (bufPreSweep m1 m2)).2
        else bufPreSweep m1 m2)
    rw [hpre, ite_eq_left ht1, hm2, hM, dustSweepSpec_snd_indep, hm1]
    exact ⟨by rw [dustSweepSpec_totalPosPnl, hPos]
              exact Nat.zero_le _, rfl⟩
  have hBmono : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat := by
    rw [acctBuf_eq, acctBuf_eq, hm1, hm2, hBufEq]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have hImono : acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat := by
    intro hauth
    have hdet : decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero) = true := by
      simp [acctInsAuth_eq, hm1] at hauth
      simp [hauth]
    rw [acctIns_eq, acctIns_eq, hm1, hm2, hInsEq]
    simp [hdet]
    split
    all_goals try simp only [UInt64.toNat_zero]
    all_goals omega
  have hSweep : BufResolvedSweep m1 m2 := ⟨Or.inr hS1, hS2, hF2, hBmono, hRouting⟩
  exact ⟨hSweep, mktInsStepLaw_of_resolveRecord hS2 hF2 hImono,
    mktBufStepLaw_of_resolveRecord hSweep⟩

/-- At zero shares, the existing insurance trace cannot reduce active insurance NAV. -/
private theorem zeroShares_nav {cap I F : Nat} {last : Nat × Nat × Nat × Bool}
    (trace : InsPoolTrace cap (I, F, 0, false) last) :
    last.2.2.1 = 0 ∧ (last.2.2.2 = false → I + F ≤ last.1 + last.2.1) := by
  induction trace with
  | refl => exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | @snoc pre post _ step ih =>
    rcases pre with ⟨i, f, sh, resolved⟩
    obtain ⟨hS, hNav⟩ := ih
    dsimp only at hS hNav ⊢
    cases step
    all_goals first
      | (refine ⟨hS, fun hr => ?_⟩
         dsimp only at hr
         exact absurd hr (by decide))
      | omega
      | (refine ⟨by simp [hS], fun hr => ?_⟩
         dsimp only at hr
         have := hNav hr
         dsimp only
         omega)

/-- A signed Core withdrawal at unchanged zero shares is outside `CombinedInsStep`.
That relation's Core constructor explicitly excludes the pool authority's signature. -/
theorem combinedInsStep_withdrawal_obstruction {perc pool : Pubkey} {cap I F J G : Nat}
    (decrease : J + G < I + F) :
    ¬ CombinedInsStep perc pool cap (I, F, 0, false) (J, G, 0, false) := by
  intro step
  have initial : (I, F, 0, false).2.2.2 = true → (I, F, 0, false).2.1 = 0 := by
    intro h
    cases h
  have trace := combinedInsStep_refines_insPoolTrace step initial
  have nav := (zeroShares_nav trace).2 rfl
  dsimp only at nav
  omega

/-- Both market laws for an actual compiled signed insurance withdrawal.
The signer membership comes from the serialized handler's signer check. -/
theorem compiled_withdrawInsurance_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Percolator.Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      (acctMktInsurance m2).toNat < (acctMktInsurance m1).toNat ∧
      acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨b, auth, -, hNZ, hAuth, hPos, hLe, -, -, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawInsurance_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, hM2⟩ := result.stateCommit
  have hRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← hRead] at hNZ hAuth hLe
  have hSub : (acctMktInsurance m2).toNat + (byteArrayReadU64 ix 1).toNat =
      (acctMktInsurance (b.acct 1)).toNat := by
    change (Market.readBytes m2.data).insurance.toNat + (byteArrayReadU64 ix 1).toNat =
      (Market.readBytes (b.acct 1).data).insurance.toNat
    have he := congrArg UInt64.toNat (congrArg Market.insurance hM2)
    rw [UInt64.toNat_sub_of_le _ _ hLe] at he
    have hn := UInt64.le_iff_toNat_le.mp hLe
    dsimp only at he hn
    omega
  have hS : acctMktStatus m2 = acctMktStatus (b.acct 1) := congrArg Market.status hM2
  have hF : acctMktInsFronted m2 = acctMktInsFronted (b.acct 1) := congrArg Market.insFronted hM2
  have law := (core_withdrawInsurance_mktInsStepLaw bounds policy hNe22 run).1
    (b.key 1) (b.acct 1) m2 pre.stPresent hm2
  have positive : 0 < (byteArrayReadU64 ix 1).toNat := by
    simpa using UInt64.lt_iff_toNat_lt.mp hPos
  refine ⟨b.key 1, b.acct 1, m2, pre.stPresent, hm2, hNZ,
    (show acctMktInsuranceAuth (b.acct 1) = b.key 2 from hAuth) ▸ auth.signer,
    by omega, hF, hS, law,
    mktBufStepLaw_of_withdrawInsuranceRecord hS
      (congrArg UInt64.toNat (congrArg Market.buffer hM2)) (congrArg UInt64.toNat hF)⟩

/-- The buffer-state ghost starting from market buffer cash `B1`. -/
private def bufStart (b : Nat) : BufferState := ⟨b, 0, 0, 0, 0⟩

/-- Every compiled Core handler preserves the typed world on every live op:
the discharged wire obligations `simpleOpsPres`, `vaultOpsPres` and
`tradeOpsPres` assembled by `TypedComposition.waveHandlers`. -/
theorem compiled_wire_pres_all_liveOps (w : TypedWorld) (op : LiveOp) :
    HandlerPres w op :=
  Percolator.Verify.TypedChainComposition.WaveHandlers.get
    (Percolator.Verify.TypedComposition.waveHandlers w) op

private theorem buf_of_step {perc poolKey : Pubkey} {b : BufferState} {m1 m2 : ChainAcct}
    (hstep : CombinedBufStep perc poolKey (bufStart (acctMktBuffer m1).toNat) b)
    (hb : b.cash = (acctMktBuffer m2).toNat) :
    ∃ a b, CombinedBufStep perc poolKey a b ∧ BufferTrace a b ∧
      a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat :=
  ⟨bufStart (acctMktBuffer m1).toNat, b, hstep,
    combinedBufStep_refines_bufferTrace hstep, rfl, hb⟩

/-- Conditional adapter from Core financial records to the step laws and traces.
`exec` binds the buffer step to dispatch, but the financial records remain hypotheses.
The no-signature premise excludes an authorized pool insurance withdrawal. -/
theorem compiled_core_dispatch_ins_buf_laws {perc poolKey : Pubkey} {sg : List Pubkey}
    (op : LiveOp) {m1 m2 : ChainAcct} (exec : CoreBufExecution op m1 m2)
    (hInsRec : CoreLiveOpRecord op sg m1 m2) (hBufRec : CoreBufLiveOpRecord op sg m1 m2)
    (hL1 : isLiveMktAcct perc m1) (hL2 : isLiveMktAcct perc m2)
    (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero)
    (hNoSig : poolKey ∉ sg) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 ∧
      CombinedInsStep perc poolKey (acctMktMaxFrontBps m1).toNat
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
          decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
      ∃ a b, CombinedBufStep perc poolKey a b ∧ BufferTrace a b ∧
        a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat := by
  have hInsLaw : MktInsStepLaw perc sg m1 m2 := mktInsStepLaw_of_any_core_liveOp op hInsRec
  have hBufLaw : MktBufStepLaw perc sg m1 m2 := mktBufStepLaw_of_any_core_buf_liveOp op hBufRec
  refine ⟨hInsLaw, hBufLaw,
    CombinedInsStep.coreMktStep hInsLaw hL1 hL2 hAuthEq hPoolNZ hNoSig rfl, ?_⟩
  cases op
  all_goals first
    | exact buf_of_step
        (CombinedBufStep.coreKeep exec (by unfold BufKeepOp BufChargeOp
                                           decide) hBufRec rfl)
        (by dsimp only [bufStart]
            simp only [CoreBufLiveOpRecord] at hBufRec
            omega)
    | (obtain ⟨chg, hnet, -, -⟩ := hBufRec.2
       exact buf_of_step
         (CombinedBufStep.coreCharge chg exec (by unfold BufChargeOp
                                                  decide) hBufRec hnet rfl)
         (by dsimp only [bufStart]
             omega))
    | (have hle : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat := hBufRec.2.2.2.2.1
       exact buf_of_step
         (CombinedBufStep.coreCharge ((acctMktBuffer m1).toNat - (acctMktBuffer m2).toNat)
           exec (by unfold BufChargeOp
                    decide) hBufRec (by omega) rfl)
         (by dsimp only [bufStart]
             omega))
    | (obtain ⟨amt, hnet⟩ := hBufRec.1
       exact buf_of_step (CombinedBufStep.coreDeposit amt exec hBufRec hnet rfl)
         (by dsimp only [bufStart]
             omega))
    | (obtain ⟨amt, -, hnet⟩ := hBufRec.2.2.2.2.2
       exact buf_of_step (CombinedBufStep.coreWithdraw amt exec hBufRec hnet rfl)
         (by dsimp only [bufStart]
             omega))

/-! ### Concrete kernel-checked witness -/

/-- Byte function for the concrete witness market accounts: buffer, insurance,
fronted, total positive PnL, realized pool and the three cumulative counters. -/
private def witKByte (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) (i : Nat) : UInt8 :=
  if i = 0 then 0x4D
  else if i = 1 then 0x4B
  else if i = 2 then 0x54
  else if i = 3 then 0x50
  else if i = 4 then st
  else if i = 6 then bps.toUInt8
  else if i = 7 then (bps >>> 8).toUInt8
  else if 176 ≤ i ∧ i < 184 then (rpool >>> UInt64.ofNat (8 * (i - 176))).toUInt8
  else if 184 ≤ i ∧ i < 192 then (ins >>> UInt64.ofNat (8 * (i - 184))).toUInt8
  else if 192 ≤ i ∧ i < 200 then (tot >>> UInt64.ofNat (8 * (i - 192))).toUInt8
  else if 360 ≤ i ∧ i < 368 then (front >>> UInt64.ofNat (8 * (i - 360))).toUInt8
  else if 400 ≤ i ∧ i < 408 then (buf >>> UInt64.ofNat (8 * (i - 400))).toUInt8
  else if 440 ≤ i ∧ i < 448 then (cumF >>> UInt64.ofNat (8 * (i - 440))).toUInt8
  else if 448 ≤ i ∧ i < 456 then (cumR >>> UInt64.ofNat (8 * (i - 448))).toUInt8
  else if 456 ≤ i ∧ i < 464 then (cumB >>> UInt64.ofNat (8 * (i - 456))).toUInt8
  else 0

private def witKAcct (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 =>
      witKByte buf ins front tot rpool cumF cumR cumB bps st j.val), false⟩

private theorem witK_read_any (buf ins front tot rpool cumF cumR cumB : UInt64)
    (bps : UInt16) (st : UInt8) (i : Nat) :
    byteArrayRead (witKAcct buf ins front tot rpool cumF cumR cumB bps st).data i =
      witKByte buf ins front tot rpool cumF cumR cumB bps st i := by
  by_cases hi : i < 464
  · unfold witKAcct byteArrayRead
    have hsz : (ByteArray.mk (Array.ofFn fun j : Fin 464 =>
        witKByte buf ins front tot rpool cumF cumR cumB bps st j.val)).size = 464 := by
      simp [ByteArray.size]
    simp only [hsz, hi, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp [hi])
  · have h0 : witKByte buf ins front tot rpool cumF cumR cumB bps st i = 0 := by
      unfold witKByte
      repeat rw [ite_eq_right (by omega)]
    have hsz : (witKAcct buf ins front tot rpool cumF cumR cumB bps st).data.size = 464 := by
      simp [witKAcct, ByteArray.size]
    unfold byteArrayRead
    simp only [hsz, show ¬ i < 464 from hi, ↓reduceDIte, h0]

/-- Concrete dex bytes: vault balance, insurance, residual and buffer totals. -/
private def witDexByte (i : Nat) : UInt8 :=
  if 88 ≤ i ∧ i < 96 then (10000 >>> UInt64.ofNat (8 * (i - 88))).toUInt8
  else if 104 ≤ i ∧ i < 112 then (1000 >>> UInt64.ofNat (8 * (i - 104))).toUInt8
  else if 112 ≤ i ∧ i < 120 then (1000 >>> UInt64.ofNat (8 * (i - 112))).toUInt8
  else if 128 ≤ i ∧ i < 136 then (1000 >>> UInt64.ofNat (8 * (i - 128))).toUInt8
  else 0

private def witKD : Ptr := ACC_MEM_LO
private def witKM : Ptr := ACC_MEM_LO + 1000
private def witKP : Ptr := ACC_MEM_LO + 2000
private def witKLP : Ptr := ACC_MEM_LO + 2144

private def witKState (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) : SvmState :=
  { stackSp := STACK_MEM_HI
    cpiHandler := fun mem _ => (0, mem)
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 136 then witDexByte i
      else if 1000 ≤ i ∧ i < 1464 then
        witKByte buf ins front tot rpool cumF cumR cumB bps st (i - 1000)
      else 0 }

private theorem witK_frame : Frame witKD witKM witKP witKLP := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (dsimp only [witKD, witKM, witKP, witKLP, Dex.size, Market.size,
         PortfolioHeader.size, Leg.size, ACC_MEM_LO]
       svm_disjoint_ptrs)
    | decide

private def witPost64 (step : SvmStep UInt64) : SvmState :=
  match step with | .ok _ s => s | .err _ s => s

private theorem wit_run64 {step : SvmStep UInt64} {v : UInt64}
    (hok : (match step with | .ok x _ => decide (x = v) | .err _ _ => false) = true) :
    step = .ok v (witPost64 step) := by
  cases step with
  | ok x s =>
    have hx : x = v := by simpa using hok
    subst hx
    rfl
  | err => cases hok

private def witK0 : SvmState := witKState 400 900 100 300 0 0 0 0 10000 STATUS_ACTIVE
private def witKBefore : ChainAcct := witKAcct 400 900 100 300 0 0 0 0 10000 STATUS_ACTIVE
private def witKAfterR : ChainAcct := witKAcct 400 800 200 200 0 100 0 0 10000 STATUS_ACTIVE
private def witKAfterW : ChainAcct := witKAcct 250 1000 0 300 50 0 100 150 10000 STATUS_ACTIVE
private def witKPostR : SvmState :=
  witPost64 (Percolator.Core.Kernels.realizeWinnerPnl witKD witKM witKP 100 witK0)
private def witKPostW : SvmState :=
  witPost64 (Percolator.Core.Kernels.writeOffShortfall witKD witKM 150 true witK0)

private theorem witK_realize_run :
    Percolator.Core.Kernels.realizeWinnerPnl witKD witKM witKP 100 witK0 = .ok 0 witKPostR :=
  wit_run64 (by decide +kernel)

private theorem witK_writeOff_run :
    Percolator.Core.Kernels.writeOffShortfall witKD witKM 150 true witK0 = .ok 150 witKPostW :=
  wit_run64 (by decide +kernel)

private theorem witK_before : Market.read witK0 witKM = mktOf witKBefore := by decide +kernel
private theorem witK_afterR : Market.read witKPostR witKM = mktOf witKAfterR := by decide +kernel
private theorem witK_afterW : Market.read witKPostW witKM = mktOf witKAfterW := by decide +kernel

/-- Concrete kernel-checked executions of compiled `realizeWinnerPnl`
(fronting `A = 100 > 0`, preserving `I + F = 1000` and the buffer `400`) and
compiled `writeOffShortfall` (charging `min(150, 400) = 150` from the buffer),
instantiating both compiled bridges to the two step laws. -/
theorem compiled_core_settle_ins_buf_witness :
    (∃ m1 m2, MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      (acctMktInsurance m1).toNat = 900 ∧ (acctMktInsurance m2).toNat = 800 ∧
      (acctMktInsFronted m1).toNat = 100 ∧ (acctMktInsFronted m2).toNat = 200 ∧
      (acctMktBuffer m1).toNat = 400 ∧ (acctMktBuffer m2).toNat = 400) ∧
    (∃ m1 m2, MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      (acctMktBuffer m1).toNat = 400 ∧ (acctMktBuffer m2).toNat = 250 ∧
      (acctMktInsurance m2).toNat = 1000 ∧ (acctMktInsFronted m2).toNat = 0) := by
  have hLawR : MktInsStepLaw Pubkey.zero [] witKBefore witKAfterR ∧
      MktBufStepLaw Pubkey.zero [] witKBefore witKAfterR :=
    compiled_realizeWinnerPnl_laws witK_frame 100 0 rfl rfl rfl rfl ⟨by decide, by decide⟩
      witK_realize_run witK_before.symm witK_afterR.symm
  have hLawW : MktInsStepLaw Pubkey.zero [] witKBefore witKAfterW ∧
      MktBufStepLaw Pubkey.zero [] witKBefore witKAfterW :=
    compiled_writeOffShortfall_laws witK_frame 150 150 true rfl rfl rfl rfl
      witK_writeOff_run witK_before.symm witK_afterW.symm
  refine ⟨⟨witKBefore, witKAfterR, hLawR.1, hLawR.2, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨witKBefore, witKAfterW, hLawW.1, hLawW.2, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [witKBefore, witKAfterR, witKAfterW, acctMktInsurance, acctMktInsFronted,
      acctMktBuffer, byteArrayReadU64, byteArrayReadU32, witK_read_any,
      show MktOff.insurance.toNat = 184 from rfl,
      show MktOff.insFronted.toNat = 360 from rfl,
      show MktOff.buffer.toNat = 400 from rfl]
    decide +kernel

end Percolator.Verify.TypedCoreInsBufLink

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreInsBufLink."
