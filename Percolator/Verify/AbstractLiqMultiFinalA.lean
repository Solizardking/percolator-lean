import Percolator.Verify.AbstractLiqMultiCoverG
import LeanSVM.Verify.SplTokenSpecs
/- Exact mark-to-market eligibility and the complete solvent loss waterfall. -/
namespace Percolator.Verify.AbstractLiqMultiFinalA
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiCoverA AbstractLiqMultiCoverB AbstractKernelInvPfl
/-- The saturating gain actually credited by the settle kernel. -/
def legGainNat (L : Leg) (M : Market) : Nat := (winGain L M).toNat
/-- Bad debt after all three portfolio collateral tiers have been exhausted. -/
def legShortfallNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
/-- Sibling coverage localizes the portfolio breach, including an unsettled target gain. -/
theorem target_mtm_breach_of_sibling_cover {s : SvmState} {p : Ptr} {i : UInt64}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (gain : Nat) (hbreach : portfolioEquityNat s p + gain < portfolioMmNat s p) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true ∧ 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat + gain < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hsumL := list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi)
  have hsumR := list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have hSibLe : (((List.range 8).erase i.toNat).map g).sum ≤ (((List.range 8).erase i.toNat).map f).sum :=
    list_sum_map_le_of_all_le _ _ _ fun j hj =>
      have hj8 : j < 8 := List.mem_range.mp (List.mem_of_mem_erase hj)
      hsib (UInt64.ofNat j) (Specs.ofNat_lt8 hj8)
        (Specs.ofNat_ne hj8 fun eq => List.Nodup.not_mem_erase List.nodup_range (eq ▸ hj))
  have hEq : portfolioEquityNat s p = (PortfolioHeader.read s p).capital.toNat + ((List.range 8).map f).sum := by
    unfold portfolioEquityNat sumPosPnl
    rw [coh.lockExact, Nat.add_assoc]
    exact congrArg ((PortfolioHeader.read s p).capital.toNat + ·) (list_sum_map_add (List.range 8)
      (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat)
      (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat)).symm
  have hMm : portfolioMmNat s p = ((List.range 8).map g).sum := coh.mmExact
  have hlt : (PortfolioHeader.read s p).capital.toNat + f i.toNat + gain < g i.toNat := by omega
  dsimp only [f, g] at hlt
  simp only [UInt64.ofNat_toNat] at hlt
  have hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by omega
  exact ⟨legIsOpen_of_pos_cachedMm coh hi hpos, hpos, by omega⟩
/-- One portfolio, market and target for both shortfall branches. No solvency branch is assumed. -/
structure MultiLegBreachLiqBundle (s : SvmState) (pfl : Ptr) (idx : UInt64) (M : Market) (H : PortfolioHeader)
    (L : Leg) : Prop where
  (coherent : PortfolioMarginCoherent s pfl) (index : idx.toNat < 8) (multiLeg : 2 ≤ activeLegCount s pfl)
  (header : PortfolioHeader.read s pfl = H) (leg : Leg.read s (legPtrAt pfl idx) = L)
  mtmBreach : portfolioEquityNat s pfl + legGainNat L M < portfolioMmNat s pfl
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
    (Leg.read s (legPtrAt pfl j)).cachedMm.toNat ≤
      (Leg.read s (legPtrAt pfl j)).lockedMm.toNat + (Leg.read s (legPtrAt pfl j)).posPnl.toNat
/-- The common target is an open leg with a strictly positive maintenance requirement. -/
theorem bundle_target_breach {s : SvmState} {pfl : Ptr} {idx : UInt64} {M : Market} {H : PortfolioHeader} {L : Leg}
    (b : MultiLegBreachLiqBundle s pfl idx M H L) :
    legIsOpen L = true ∧ 0 < L.cachedMm.toNat ∧
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < L.cachedMm.toNat := by
  have h := target_mtm_breach_of_sibling_cover b.coherent b.index b.sibCovered _ b.mtmBreach
  rwa [b.header, b.leg] at h
/-- Exactly the complement of positive bad debt, with all three loss-absorption tiers. -/
theorem shortfall_zero_iff_solvent (H : PortfolioHeader) (L : Leg) (M : Market) :
    legShortfallNat H L M = 0 ↔ legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
  unfold legShortfallNat
  omega
/-- The pure three-tier waterfall, using the same saturating subtractions as Core. -/
def waterfallNat (loss pnl cap lock : Nat) : Nat × Nat × Nat × Nat :=
  let pb := min loss pnl
  let fd := min (loss - pb) cap
  let ld := min (loss - pb - fd) lock
  (pb, fd, ld, loss - pb - fd - ld)
/-- Each loss unit is burned from exactly one tier or left as bad debt. -/
theorem waterfallNat_accounting (loss pnl cap lock : Nat) :
    let w := waterfallNat loss pnl cap lock
    w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = loss ∧ w.1 ≤ pnl ∧ w.2.1 ≤ cap ∧ w.2.2.1 ≤ lock ∧
      w.2.2.2 = loss - (pnl + cap + lock) := by
  unfold waterfallNat
  dsimp only
  omega
/-- No restriction to pending PnL: capital and locked margin absorb the remaining solvent loss. -/
theorem waterfallNat_solvent_equity (loss pnl cap lock : Nat) (solvent : loss ≤ pnl + cap + lock) :
    let w := waterfallNat loss pnl cap lock
    w.2.2.2 = 0 ∧ (cap - w.2.1) + (lock - w.2.2.1) + (pnl - w.1) + loss = cap + lock + pnl := by
  have h := waterfallNat_accounting loss pnl cap lock
  omega
/-- Rebalancing preserves target equity, independently of how the loss was absorbed. -/
theorem lockFacts_target_equity {oldLock newMm cap tlm : UInt64} (h : LockFacts oldLock newMm cap tlm) :
    (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).1.toNat =
      cap.toNat + oldLock.toNat := by
  unfold LockFacts at h
  omega
/-- The handler's eligibility guard follows from the pre-settle mark-to-market breach and
exact settlement accounting. There is no independent post-settle breach premise. -/
theorem mode1_mtm_guard {s : SvmState} {p : Ptr} {i : UInt64} {L : Leg} {M : Market}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8) (readL : Leg.read s (legPtrAt p i) = L)
    (sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (mtmBreach : portfolioEquityNat s p + legGainNat L M < portfolioMmNat s p)
    (freeCap legLock posPnl newMm : UInt64) (fresh : L.cachedMm.toNat ≤ newMm.toNat)
    (accounting : freeCap.toNat + legLock.toNat + posPnl.toNat + legLossNat L M =
      (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M)
    (u : SvmState) :
    freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat ∧
      coreIsLiquidatableCheck freeCap legLock posPnl newMm 0 u = .ok () u := by
  obtain ⟨-, -, target⟩ := target_mtm_breach_of_sibling_cover coh hi sibCovered (legGainNat L M) mtmBreach
  rw [readL] at target
  have breach : freeCap.toNat + legLock.toNat + posPnl.toNat < newMm.toNat := by omega
  exact ⟨breach, core_isLiquidatable_check_true _ _ _ _ _ u
    (Nat.lt_trans breach (UInt64.toNat_lt _)) (Or.inr breach)⟩
/-- Pending PnL burned before touching either collateral tier. -/
def solventBurn (L : Leg) (M : Market) : UInt64 := minU (coverLossU L M) L.posPnl
/-- Shared free capital drained after the PnL firewall. -/
def solventFree (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  minU (coverLossU L M - solventBurn L M) H.capital
/-- The target's own locked margin, the last solvent collateral tier. -/
def solventLock (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  minU (coverLossU L M - solventBurn L M - solventFree H L M) L.lockedMm
/-- The exact two collateral debits credited into the market by Core. -/
def solventDebit (H : PortfolioHeader) (L : Leg) (M : Market) : UInt64 :=
  solventFree H L M + solventLock H L M
private theorem minU_sub_toNat (a b : UInt64) :
    (minU a b).toNat = min a.toNat b.toNat ∧ (a - minU a b).toNat = a.toNat - min a.toNat b.toNat := by
  have m := minU_toNat a b
  exact ⟨m, by rw [toNat_sub_eq (m ▸ Nat.min_le_left _ _), m]⟩
/-- UInt64 waterfall operations agree with the natural-number waterfall without modular loss. -/
theorem solvent_waterfall_toNat (H : PortfolioHeader) (L : Leg) (M : Market) :
    let w := waterfallNat (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
    (solventBurn L M).toNat = w.1 ∧ (solventFree H L M).toNat = w.2.1 ∧ (solventLock H L M).toNat = w.2.2.1 ∧
      (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M).toNat = w.2.2.2 := by
  obtain ⟨pb, rem1⟩ := minU_sub_toNat (coverLossU L M) L.posPnl
  obtain ⟨fd, rem2⟩ := minU_sub_toNat (coverLossU L M - solventBurn L M) H.capital
  obtain ⟨ld, rem3⟩ := minU_sub_toNat (coverLossU L M - solventBurn L M - solventFree H L M) L.lockedMm
  simp only [solventBurn, solventFree, solventLock, coverLossU_toNat] at pb rem1 fd rem2 ld rem3 ⊢
  rw [rem1] at fd rem2
  rw [rem2] at ld rem3
  exact ⟨pb, fd, ld, rem3⟩
/-- The compiled waterfall's bad-debt result is exactly `legShortfallNat`, in every tier. -/
theorem solvent_shortfall_toNat (H : PortfolioHeader) (L : Leg) (M : Market) :
    (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M).toNat =
      legShortfallNat H L M :=
  (solvent_waterfall_toNat H L M).2.2.2.trans
    (waterfallNat_accounting (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat).2.2.2.2
/-- Solvent losses cannot overflow the sum of capital debits: it is bounded by the saturating loss. -/
theorem solvent_debit_fit (H : PortfolioHeader) (L : Leg) (M : Market) :
    (solventFree H L M).toNat + (solventLock H L M).toNat < 2 ^ 64 := by
  obtain ⟨pb, fd, ld, sf⟩ := solvent_waterfall_toNat H L M
  have h := (waterfallNat_accounting (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat).1
  have bound : legLossNat L M < 2 ^ 64 := coverLossU_toNat L M ▸ UInt64.toNat_lt _
  omega
/-- Full solvent loss conservation before the subsequent margin rebalance. -/
theorem solvent_firewall_equity (H : PortfolioHeader) (L : Leg) (M : Market)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) :
    (H.capital - solventFree H L M).toNat + (L.lockedMm - solventLock H L M).toNat +
      (L.posPnl - solventBurn L M).toNat + legLossNat L M =
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat := by
  obtain ⟨pb, fd, ld, sf⟩ := solvent_waterfall_toNat H L M
  have h := waterfallNat_accounting (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
  have eq := waterfallNat_solvent_equity (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat solvent
  rw [toNat_sub_eq (by omega), toNat_sub_eq (by omega), toNat_sub_eq (by omega)]
  omega
/-- Constructive Core firewall execution over all solvent tiers. The hypotheses are resource
bounds on the actual buckets, with no pending-PnL-only loss restriction. -/
theorem solvent_firewall_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat) (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat)
    (insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64)
    (resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64) :
    ∃ t, settleFirewallLoss d m p lp L.posPnl (coverLossU L M) false s = .ok (L.posPnl - solventBurn L M, 0) t ∧
      t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp (AbstractWindDownLosingLeg.waterfallD D M (solventBurn L M) 0 (solventDebit H L M))
        (AbstractWindDownLosingLeg.waterfallM M (solventBurn L M) 0 (solventDebit H L M))
        { H with capital := H.capital - solventFree H L M, totalLockedMm := H.totalLockedMm - solventLock H L M }
        { L with lockedMm := L.lockedMm - solventLock H L M } := by
  have sf : coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M = 0 := by
    apply UInt64.toNat_inj.mp
    rw [solvent_shortfall_toNat, (shortfall_zero_iff_solvent H L M).mpr solvent]
    rfl
  have buf : minU (coverLossU L M - solventBurn L M - solventFree H L M - solventLock H L M) M.buffer = 0 := by
    rw [sf, AbstractLiqMultiCoverA.minU_zero_left]
  obtain ⟨pb, -, ld, -⟩ := solvent_waterfall_toNat H L M
  have hacc := waterfallNat_accounting (legLossNat L M) L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
  have pbLe : (solventBurn L M).toNat ≤ M.totalPosPnl.toNat := by omega
  have ldLe : (solventLock H L M).toNat ≤ H.totalLockedMm.toNat := by omega
  simp only [solventDebit, solventLock, solventFree, solventBurn] at sf buf pbLe ldLe insFit totalInsFit poolFit resFit
  obtain ⟨t, run, sameSp, ct⟩ := AbstractWindDownLosingLeg.settleFirewallLoss_exists f c (coverLossU L M) false
    (fun hn => (hn sf).elim) pbLe ldLe (solvent_debit_fit H L M) debitLe
    (by
      change (minU _ M.buffer).toNat ≤ D.totalBuffer.toNat
      rw [buf]
      exact Nat.zero_le _)
    (by simpa only [buf, UInt64.toNat_zero, Nat.add_zero] using insFit)
    (by simpa only [buf, UInt64.toNat_zero, Nat.add_zero] using totalInsFit)
    (by simpa only [buf, UInt64.toNat_zero, Nat.add_zero] using poolFit)
    (by simpa only [buf, UInt64.toNat_zero, Nat.add_zero] using resFit)
  exact ⟨t, by simpa only [solventBurn, sf] using run, sameSp,
    by simpa only [solventDebit, solventLock, solventFree, solventBurn, buf] using ct⟩
/-- Records immediately after a solvent losing-leg firewall. -/
def solventD (D : Dex) (H : PortfolioHeader) (L : Leg) (M : Market) : Dex :=
  AbstractWindDownLosingLeg.waterfallD D M (solventBurn L M) 0 (solventDebit H L M)
def solventM (H : PortfolioHeader) (L : Leg) (M : Market) : Market :=
  AbstractWindDownLosingLeg.waterfallM M (solventBurn L M) 0 (solventDebit H L M)
def solventH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  { H with capital := H.capital - solventFree H L M, totalLockedMm := H.totalLockedMm - solventLock H L M }
def solventL (H : PortfolioHeader) (L : Leg) (M : Market) : Leg :=
  { L with lockedMm := L.lockedMm - solventLock H L M }
/-- Exact natural maintenance arithmetic for one refresh, with checked addition. -/
theorem refresh_mm_exact (H : PortfolioHeader) (L : Leg) (nM : UInt64)
    (fit : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64) :
    ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM).toNat =
      H.totalMm.toNat - L.cachedMm.toNat + nM.toNat := by
  rw [u64_add_toNat_noWrap fit]
  split
  all_goals u64_arith
end Percolator.Verify.AbstractLiqMultiFinalA
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalA."
