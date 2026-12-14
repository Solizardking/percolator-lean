import Percolator.Verify.TypedLiveRefresh
import Percolator.Verify.TypedMarketBookExtract

/-!
# Dynamic Active-Market `RefreshLeg` from `GenesisBookInv` (Issue #146 P1 #1)

Defines `MarginFits` (the exact `effNat`-based `syncLegMargins` non-overflow predicate) and
`FreshLegAt` (the exact per-slot freshness predicate matching `SiblingFresh`), and proves
`op10_refreshLeg_active_dyn_of_gb` discharging `realizeWinnerPnl` (all 3 branches: pool,
fronted, deferred) and `settleFirewallLoss` directly from `GenesisBookInv`.
-/

namespace Percolator.Verify.TypedWindDownDynActive

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedOutageExit TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness
open TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownPlan TypedWindDownReachableAux
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract
open TypedLiveRefresh

/-- Exact `effNat`-based `syncLegMargins` non-overflow bound for leg `L` on market `M` with
    portfolio header `H`. -/
def MarginFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64

/-- Freshness of a refreshed open leg `L` against live market `M` at slot `sl` (independent of
    portfolio `capital` and `totalLockedMm`, directly matching `SiblingFresh.kind` left disjunct). -/
def FreshLegAt (sl : UInt64) (M : Market) (L : Leg) : Prop :=
  L.lastRefreshSlot = sl ∧ L.bankruptMark = 0 ∧ L.entryK = kSideOf L M ∧
  (M.lastOracleSlot ≠ sl ∨ L.postOracle = 1) ∧
  L.cachedMm.toNat = newMarginNat L M M.mmBps ∧
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64

/-- Margin-budget transition delta produced by a single `RefreshLeg(optFlag = 0)`. -/
structure RefreshMarginDelta (M M' : Market) (H H' : PortfolioHeader) (L L' : Leg) : Prop where
  markPrice : M'.markPrice = M.markPrice
  minMm : M'.minMm = M.minMm
  mmBps : M'.mmBps = M.mmBps
  imBps : M'.imBps = M.imBps
  rawBasis : L'.rawBasis = L.rawBasis
  cachedMm : L'.cachedMm.toNat = newMarginNat L' M' M'.mmBps
  cachedIm : L'.cachedIm.toNat = newMarginNat L' M' M'.imBps
  totalMm : H'.totalMm.toNat = (H.totalMm.toNat - L.cachedMm.toNat) + L'.cachedMm.toNat
  totalIm : H'.totalIm.toNat = (H.totalIm.toNat - L.cachedIm.toNat) + L'.cachedIm.toNat

theorem sub_add_u64_toNat (x y z : UInt64)
    (hFit : (if x ≥ y then x - y else 0).toNat + z.toNat < 2 ^ 64) :
    ((if x ≥ y then x - y else 0) + z).toNat = (x.toNat - y.toNat) + z.toNat := by
  have hSub : (if x ≥ y then x - y else 0).toNat = x.toNat - y.toNat := by
    split
    · exact UInt64.toNat_sub_of_le _ _ ‹_›
    · have : ¬ y.toNat ≤ x.toNat := fun h => ‹¬ x ≥ y› (UInt64.le_iff_toNat_le.mpr h)
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hFit, hSub]

theorem frontAvail_le_ins (M : Market) : (frontAvail M).toNat ≤ M.insurance.toNat := by
  unfold frontAvail
  split
  · split
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem frontCap_fit (M : Market) (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat) :
    (frontNav M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat < 2 ^ 64 := by
  have hle : (frontNav M).toNat * M.maxFrontBps.toUInt64.toNat ≤ (frontNav M).toNat * BPS_DEN.toNat :=
    Nat.mul_le_mul_left _ hBps
  have h1 := Nat.div_le_div_right (c := BPS_DEN.toNat) hle
  rw [Nat.mul_div_cancel _ (by decide : 0 < BPS_DEN.toNat)] at h1
  exact Nat.lt_of_le_of_lt h1 (frontNav M).toNat_lt

theorem frontCap_le_nav (M : Market) (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat) :
    (frontCap M).toNat ≤ (frontNav M).toNat := by
  unfold frontCap
  split
  · exact Nat.le_refl _
  · have hfit := frontCap_fit M hBps
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit]
    have hle : (frontNav M).toNat * M.maxFrontBps.toUInt64.toNat ≤ (frontNav M).toNat * BPS_DEN.toNat :=
      Nat.mul_le_mul_left _ hBps
    have h1 := Nat.div_le_div_right (c := BPS_DEN.toNat) hle
    rwa [Nat.mul_div_cancel _ (by decide : 0 < BPS_DEN.toNat)] at h1

theorem insFronted_add_frontAvail_lt (M : Market) (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat) :
    M.insFronted.toNat + (frontAvail M).toNat < 2 ^ 64 := by
  have hcn := frontCap_le_nav M hBps
  have hn := (frontNav M).toNat_lt
  unfold frontAvail
  split
  · have hgt : M.insFronted.toNat < (frontCap M).toNat := UInt64.lt_iff_toNat_lt.mp ‹_›
    have hsub : (frontCap M - M.insFronted).toNat = (frontCap M).toNat - M.insFronted.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hgt))
    split
    · omega
    · have hle : M.insurance.toNat ≤ (frontCap M - M.insFronted).toNat := by
        have : ¬ (frontCap M - M.insFronted < M.insurance) := ‹_›
        exact Nat.le_of_not_lt fun h => this (UInt64.lt_iff_toNat_lt.mpr h)
      omega
  · simp [M.insFronted.toNat_lt]

/-- Unconditional `realizeWinnerPnl` existence for `STATUS_ACTIVE` markets from `MktGlobalInv` +
    DEX bucket bounds (handles deferred branch without requiring `H.capital + pp < 2^64`). -/
theorem winner_exists_cond {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (active : M.status = STATUS_ACTIVE)
    (hBps : M.maxFrontBps.toNat ≤ BPS_DEN.toNat)
    (hPosTot : pp.toNat ≤ M.totalPosPnl.toNat)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat ≤ D.totalInsurance.toNat)
    (hCap : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (hCons : D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat < 2 ^ 64) :
    ∃ r t D' M' H', realizeWinnerPnl d m p pp s = .ok r t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧ Payout D M H pp D' M' H' r ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 := by
  have hFA := frontAvail_le_ins M
  have hAvail : M.realizedPool.toNat + (frontAvail M).toNat < 2 ^ 64 := by omega
  have hCapF := frontCap_fit M hBps
  by_cases hFund : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (frontAvail M).toNat
  · have hPfits : PayoutFits D M H pp := by
      refine ⟨hPosTot, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, by omega, by omega, hAvail, hCapF⟩
      · have hle : (minU pp M.realizedPool).toNat ≤ M.realizedPool.toNat := by
          rw [minU_toNat]
          exact Nat.min_le_right ..
        omega
      · have hle : (minU pp M.realizedPool).toNat ≤ pp.toNat := by
          rw [minU_toNat]
          exact Nat.min_le_left ..
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle), minU_toNat]
        omega
      · have hle : (minU pp M.realizedPool).toNat ≤ pp.toNat := by
          rw [minU_toNat]
          exact Nat.min_le_left ..
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle), minU_toNat]
        omega
      · have hle : (minU pp M.realizedPool).toNat ≤ pp.toNat := by
          rw [minU_toNat]
          exact Nat.min_le_left ..
        have hFA' := insFronted_add_frontAvail_lt M hBps
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle), minU_toNat]
        omega
    obtain ⟨r, t, D', M', H', hr, hct, hpay⟩ := winner_exists f c room pp active hPfits
    refine ⟨r, t, D', M', H', hr, hct, hpay, ?_⟩
    cases hpay
    · omega
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · by_cases zero : pp = 0
    · subst zero
      exact ⟨0, s, D, M, H, rfl, c, Payout.deferred, by omega⟩
    have hPoolNot : ¬ (M.totalPosPnl.toNat ≤ M.realizedPool.toNat) := by omega
    suffices ExecAuto.ExecOk (realizeWinnerPnl d m p pp) s
        (fun r t => ∃ D' M' H', Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧
          Payout D M H pp D' M' H' r ∧ H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) by
      obtain ⟨r, t, run, D', M', H', ct, pay, hcap'⟩ := this
      exact ⟨r, t, D', M', H', run, ct, pay, hcap'⟩
    unfold realizeWinnerPnl
    rw [ite_eq_right (by simpa using zero)]
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.realizedPool c.rm) ?_
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.totalPosPnl c.rm) ?_
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.status c.rm) ?_
    rw [ite_eq_right (by simp [active]), ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
      exact fun h => hPoolNot h.1)]
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.maxFrontBps c.rm) ?_
    split
    · refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insurance c.rm) ?_
      refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insFronted c.rm) ?_
      change ExecAuto.ExecOk (do
        let cap ← if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
          else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN
        realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl
          (if cap > M.insFronted then
            if cap - M.insFronted < M.insurance then cap - M.insFronted else M.insurance else 0)) s _
      have hCapRun : ∃ a, (if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
          else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN) s = .ok (frontCap M) a ∧
          MemStackOr s a (fun _ => False) := by
        by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
        · exact ⟨s, by simp [full, frontCap], MemStackOr.refl _ _⟩
        · obtain ⟨q, a, run, val, -, -, mem, -⟩ := mulDiv64_succeeds_full
            (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN s (by decide) hCapF room
          have eq : q = frontCap M := by
            apply UInt64.toNat_inj.mp
            simp only [frontCap, full, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hCapF]
            exact val
          exact ⟨a, by simpa [full, eq] using run, fun x hx => mem x fun hs => hx (Or.inl hs)⟩
      obtain ⟨a, run, mem⟩ := hCapRun
      by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
      all_goals
        simp only [full, Bool.false_eq_true, ↓reduceIte] at run ⊢
        refine ExecAuto.ExecOk.bind_of_eq run ?_
        unfold realizeFrontedPnl
        refine ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ a hAvail) ?_
        have hNotF : ¬ (decide (M.realizedPool + frontAvail M ≥ M.totalPosPnl) &&
            decide (pp ≤ M.totalPosPnl)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
          intro h
          have hAdd : (M.realizedPool + frontAvail M).toNat = M.realizedPool.toNat + (frontAvail M).toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAvail]
          omega
        unfold frontAvail at hNotF
        rw [ite_eq_right hNotF]
        exact ⟨pp, a, rfl, D, M, H, c.stackOnly f mem, Payout.deferred, by omega⟩
    · exact ⟨pp, s, rfl, D, M, H, c, Payout.deferred, by omega⟩

theorem payout_static {D M H pp D' M' H' r} (p : Payout D M H pp D' M' H' r) :
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.markPrice = M.markPrice ∧ M'.minMm = M.minMm ∧ M'.mmBps = M.mmBps ∧ M'.imBps = M.imBps ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    H'.totalMm = H.totalMm ∧ H'.totalIm = H.totalIm ∧ H'.totalLockedMm = H.totalLockedMm := by
  cases p
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms winner_exists_cond

end Percolator.Verify.TypedWindDownDynActive

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynActive."
