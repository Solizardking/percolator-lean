/-
  Percolator.Verify.TypedLiqMultiLegCover
  Closes Issue #103 (Part 3): generalized multi-leg Mode 1 keeper-takeover liquidation with no
  simplifying assumptions on capital, locked margin, pending PnL, liquidation fee bps, or entry K,
  the unified Mode 0 / Mode 1 cover theorem for every coherent portfolio under maintenance, and a
  concrete two-leg witness with all of those quantities genuinely nonzero.
-/
import Percolator.Verify.TypedLiqMultiLegMode1
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedWindDownLosingLeg

namespace Percolator.Verify.TypedLiqMultiLegCover

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegMode1 Percolator.Verify.TypedReduceOnlyOffMark
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Pure Margin Arithmetic: A Breach Always Has A Live Open Leg -/

/-- Pigeonhole: under exact coherence, a maintenance breach (`portfolioEquityNat <
portfolioMmNat`) forces some leg slot `i < 8` to be an active open leg with positive cached
maintenance margin and positive raw basis, for arbitrary capital, locked margin, and pending PnL. -/
theorem exists_open_leg_of_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat := by
  have hmm : 0 < (PortfolioHeader.read s p).totalMm.toNat := by
    unfold portfolioMmNat at hbreach
    omega
  have hsum : 0 < sumCachedMm s p := coh.mmExact ▸ hmm
  obtain ⟨i, hi, hpos⟩ : ∃ i : UInt64, i.toNat < 8 ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
    refine Classical.byContradiction fun hnone => ?_
    have hz : sumCachedMm s p = 0 := by
      unfold sumCachedMm Specs.legSum
      have hgen : ∀ (l : List Nat), (∀ x ∈ l, x = 0) → l.sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          have ha : a = 0 := hl a (by simp)
          have ht : t.sum = 0 := ih (fun x hx => hl x (by simp [hx]))
          simp [ha, ht]
      apply hgen
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj8 : j < 8 := List.mem_range.mp hj
      have hle : (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat ≤ 0 :=
        Nat.le_of_not_lt (fun hpos => hnone ⟨UInt64.ofNat j, Specs.ofNat_lt8 hj8, hpos⟩)
      exact Nat.eq_zero_of_le_zero hle
    omega
  have hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true :=
    legIsOpen_of_pos_cachedMm coh hi hpos
  have hraw : 0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat :=
    ((legIsOpen_iff_parts _).mp hopen).2.2
  exact ⟨i, hi, hopen, hpos, hraw⟩

/-- Corollary: any coherent portfolio under maintenance has at least one active open leg. -/
theorem activeLegCount_pos_of_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    1 ≤ activeLegCount s p := by
  obtain ⟨i, hi, hopen, -, -⟩ := exists_open_leg_of_breach coh hbreach
  exact activeLegCount_pos_of_open hi hopen

/-- Every active leg is fully locked unless shared free capital is exhausted. -/
def PortfolioSynced (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).capital = 0 ∨
    ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
      (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm

/-- A synced coherent portfolio breach has an eligible open target leg. -/
theorem exists_eligible_leg_of_synced_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p)
    (hsync : PortfolioSynced s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  obtain hcap | hlocks := hsync
  · obtain ⟨i, hi, hopen, -, helt⟩ := portfolio_breach_implies_underwater_leg coh hcap hbreach
    exact ⟨i, hi, hopen, helt⟩
  · have hpoint : ∀ j ∈ List.range 8,
        (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat ≤
          (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat := by
      intro j hj
      have hi := Specs.ofNat_lt8 (List.mem_range.mp hj)
      by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
      · rw [(coh.inactiveZero _ hi (Or.inl ha)).2.1]
        exact Nat.zero_le _
      · exact UInt64.le_iff_toNat_le.mp (hlocks _ hi ha)
    have hsum : sumCachedMm s p ≤ sumLockedMm s p := by
      unfold sumCachedMm sumLockedMm Specs.legSum
      have hgen : ∀ (l : List Nat),
          (∀ j ∈ l, (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat ≤
            (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat) →
          (l.map fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat).sum ≤
            (l.map fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat).sum := by
        intro l hl
        induction l with
        | nil => exact Nat.le_refl 0
        | cons a t ih =>
          exact Nat.add_le_add (hl a (by simp)) (ih (fun j hj => hl j (by simp [hj])))
      exact hgen _ hpoint
    unfold portfolioEquityNat portfolioMmNat at hbreach
    rw [coh.mmExact, coh.lockExact] at hbreach
    change _ + sumLockedMm s p + _ < _ at hbreach
    omega
/-- The exact rebalance used by the compiled sync kernel fills the lock or drains free capital. -/
theorem lockRebal_rebalance_bound (oldLock newMm cap tlm : UInt64) :
    (lockRebal oldLock newMm cap tlm).1 = newMm ∨
      (lockRebal oldLock newMm cap tlm).2.1 = 0 := by
  unfold lockRebal
  split
  · exact Or.inl rfl
  · split
    · rename_i hOld hNew
      unfold minU
      split
      · rename_i hNeed
        have hpos : 0 < newMm - oldLock := by u64_arith
        rw [ite_eq_left hpos]
        exact Or.inl (by u64_arith)
      · by_cases hcap : 0 < cap
        · rw [ite_eq_left hcap]
          exact Or.inr (by simp)
        · rw [ite_eq_right hcap]
          exact Or.inr (u64_eq_zero_of_not_pos hcap)
    · rename_i hOld hNew
      exact Or.inl (by u64_arith)

/-- Every successful compiled margin sync covers its refreshed target or exhausts free capital. -/
theorem syncLegMargins_rebalance_bound {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (slot : UInt64) {s t : SvmState}
    (room : StackRoom s 40) (run : syncLegMargins m p i slot s = .ok () t) :
    (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read t (legPtrAt p i)).cachedMm ∨
      (PortfolioHeader.read t p).capital = 0 := by
  obtain ⟨nm, ni, -, -, ctx, -⟩ := syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room run
  rw [ctx.rl, ctx.rh]
  exact lockRebal_rebalance_bound _ _ _ _


/-! ### 2. Exact Post-Settle Records For The Generalized Mode 1 Settle -/

/-- Saturating mark-to-market loss as a `UInt64` (zero outside the losing case). -/
def coverLossU (L : Leg) (M : Market) : UInt64 := UInt64.ofNat (legLossNat L M)

/-- Pending PnL remaining after settling leg `L` against market `M`, before realization:
a winning leg gains `winGain L M`, a losing leg burns `min(loss, posPnl)`, a flat leg is unchanged. -/
def coverPosMid (L : Leg) (M : Market) : UInt64 :=
  L.posPnl + winGain L M - minU (coverLossU L M) L.posPnl

/-- DEX record after the generalized settle (realized-pool payout of `coverPosMid`). -/
def coverD1 (D : Dex) (L : Leg) (M : Market) : Dex :=
  { D with totalResidual := D.totalResidual - coverPosMid L M,
           totalCapital := D.totalCapital + coverPosMid L M }

/-- Market record after the generalized settle: the leg's whole pending PnL leaves `totalPosPnl`
(firewall burn and realized payout telescope) and the payout leaves `realizedPool`. -/
def coverM1 (M : Market) (L : Leg) : Market :=
  { M with totalPosPnl := M.totalPosPnl - L.posPnl,
           realizedPool := M.realizedPool - coverPosMid L M }

/-- Portfolio header after the generalized settle, with the refreshed cached margins of the
target leg (floored at `minMm`) and the `lockRebal` rebalancing of locked margin. -/
def coverH1 (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  let nM : UInt64 := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI : UInt64 := UInt64.ofNat (newMarginNat L M M.imBps)
  let Hm : PortfolioHeader := { H with capital := H.capital + coverPosMid L M }
  { Hm with totalMm := ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM),
            totalIm := ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI),
            capital := (lockRebal L.lockedMm nM Hm.capital H.totalLockedMm).2.1,
            totalLockedMm := (lockRebal L.lockedMm nM Hm.capital H.totalLockedMm).2.2 }

/-- Target leg after the generalized settle: entry K refreshed, PnL realized to zero, margins
refreshed, locked margin rebalanced against the post-realization capital. -/
def coverL1 (H : PortfolioHeader) (L : Leg) (M : Market) (slot : UInt64) : Leg :=
  let nM : UInt64 := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI : UInt64 := UInt64.ofNat (newMarginNat L M M.imBps)
  { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
           lockedMm := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm).1,
           lastRefreshSlot := slot, bankruptMark := 0,
           postOracle := (if (M.lastOracleSlot == slot) = true then 1 else 0) }

/-- `minU 0 x = 0`. -/
theorem minU_zero_left (x : UInt64) : minU 0 x = 0 := by
  by_cases hx : (0 : UInt64) < x
  · simp [minU, hx]
  · have hx0 : x = 0 := u64_eq_zero_of_not_pos hx
    simp [minU, hx0]

private theorem coverStep_of_sp_eq_left {a b c : SvmState} {k : Nat}
    (h : b.stackSp = a.stackSp) (st : StackStep b c k) : StackStep a c k :=
  ⟨h ▸ st.1, h ▸ st.2⟩


private theorem coverCtx_sub_Market_realizedPool {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ M.realizedPool.toNat) :
    ∃ r s', Market.sub_realizedPool m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with realizedPool := M.realizedPool - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.realizedPoolOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem coverCtx_sub_Dex_totalResidual {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ D.totalResidual.toNat) :
    ∃ r s', Dex.sub_totalResidual d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalResidualOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem coverCtx_add_Dex_totalCapital {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : D.totalCapital.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalCapital d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalCapital := D.totalCapital + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem coverCtx_sub_Market_totalPosPnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ M.totalPosPnl.toNat) :
    ∃ r s', Market.sub_totalPosPnl m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := M.totalPosPnl - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.totalPosPnlOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

/-- Realized-pool payout branch of `realizeWinnerPnl` on an active market (`rPool ≥ totPnl ≥ pp > 0`),
returning `0` with the payout moved from the realized pool into portfolio capital. -/
theorem realize_paid_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (pp : UInt64)
    (hSt : M.status = STATUS_ACTIVE) (hTotLe : M.totalPosPnl.toNat ≤ M.realizedPool.toNat)
    (hPpTot : pp.toNat ≤ M.totalPosPnl.toNat) (hPpPool : pp.toNat ≤ M.realizedPool.toNat)
    (hPpRes : pp.toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + pp.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + pp.toNat < 2 ^ 64) :
    ∃ t, Core.Kernels.realizeWinnerPnl d m p pp s = .ok 0 t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p i)
        { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
        { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
        { H with capital := H.capital + pp } L := by
  by_cases hpz : pp = 0
  · subst hpz
    exact ⟨s, rfl, rfl, by simpa using c⟩
  · obtain ⟨r1, s1, h1, sp1, c1⟩ := coverCtx_sub_Market_realizedPool f c pp hPpPool
    obtain ⟨r2, s2, h2, sp2, c2⟩ := coverCtx_sub_Dex_totalResidual f c1 pp hPpRes
    obtain ⟨r3, s3, h3, sp3, c3⟩ := ctx_add_PortfolioHeader_capital f c2 pp hCapFit
    obtain ⟨r4, s4, h4, sp4, c4⟩ := coverCtx_add_Dex_totalCapital f c3 pp hDCapFit
    obtain ⟨r5, s5, h5, sp5, c5⟩ := coverCtx_sub_Market_totalPosPnl f c4 pp hPpTot
    have hTotPos : (0 : UInt64) < M.totalPosPnl := by
      have hp0 : 0 < pp.toNat := Nat.pos_of_ne_zero (fun h => hpz (UInt64.toNat_inj.mp h))
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hp0 hPpTot)
    have hge : M.totalPosPnl ≤ M.realizedPool := UInt64.le_iff_toNat_le.mpr hTotLe
    have hrun : Core.Kernels.realizeWinnerPnl d m p pp s = .ok 0 s5 := by
      unfold Core.Kernels.realizeWinnerPnl
      rw [ite_eq_right (by simpa using hpz)]
      refine bind_step (fieldRun Market.realizedPool c.rm) ?_
      refine bind_step (fieldRun Market.totalPosPnl c.rm) ?_
      refine bind_step (fieldRun Market.status c.rm) ?_
      rw [ite_eq_right (by simp [hSt])]
      rw [ite_eq_left (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt]
        exact ⟨hge, hTotPos⟩)]
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 rfl))))
    exact ⟨s5, hrun, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩

/-- The shared tail of `settleAndRefreshLeg`: refresh `entryK`, realize the pending PnL `pp`
(the realized-pool payout), clear the leg PnL, and re-sync cached margins. -/
def coverFinK (d m p : Ptr) (i curSlot kS pp : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p i) kS
  let r ← Core.Kernels.realizeWinnerPnl d m p pp
  Leg.set_posPnl (legPtrAt p i) r
  syncLegMargins m p i curSlot
  return 0

/-- Forward existence of the shared settle tail with the realized-pool payout of `pp`. -/
theorem coverFinK_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot kS pp : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (hSt : M.status = STATUS_ACTIVE) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hF : SyncFits L M H)
    (hTotLe : M.totalPosPnl.toNat ≤ M.realizedPool.toNat)
    (hPpTot : pp.toNat ≤ M.totalPosPnl.toNat)
    (hPpPool : pp.toNat ≤ M.realizedPool.toNat)
    (hPpRes : pp.toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + pp.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + pp.toNat < 2 ^ 64) :
    ∃ (t : SvmState) (nM nI : UInt64),
      coverFinK d m p i curSlot kS pp s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i)
        { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
        { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
        { H with totalMm := ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM),
                 totalIm := ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI),
                 capital := (lockRebal L.lockedMm nM (H.capital + pp) H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm nM (H.capital + pp) H.totalLockedMm).2.2 }
        { L with entryK := kS, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm nM (H.capital + pp) H.totalLockedMm).1 } ∧
      StackStep s t 40 ∧ LockFacts L.lockedMm nM (H.capital + pp) H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, hE, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  have room1 : StackRoom s1 40 := room.of_sp_eq sp1
  obtain ⟨s2, hR, sp2, c2⟩ := realize_paid_exists f c1 pp hSt hTotLe hPpTot hPpPool hPpRes
    (by omega) hDCapFit
  obtain ⟨s3, hP, sp3, c3⟩ := ctx_set_Leg_posPnl f c2 0
  have room3 : StackRoom s3 40 := room1.of_sp_eq (sp3.trans sp2)
  have hF3 : SyncFits { L with entryK := kS, posPnl := (0 : UInt64) }
      { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hF
    have hcap : (H.capital + pp).toNat + H.totalLockedMm.toNat < 2 ^ 64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, hcap⟩
  obtain ⟨t, nM, nI, hSync, stSync, hnM, hnI, cFin, hLF⟩ :=
    syncLegMargins_act_exists pf hi curSlot c3 room3 hs hr hF3
  have hRun : coverFinK d m p i curSlot kS pp s = .ok 0 t := by
    unfold coverFinK
    exact bind_step hE (bind_step hR (bind_step hP (bind_step hSync rfl)))
  exact ⟨t, nM, nI, hRun, hnM, hnI, cFin,
    coverStep_of_sp_eq_left ((sp3.trans sp2).trans sp1) stSync, hLF⟩

/-- Saturating gain multiplication always succeeds (stack-only success). -/
theorem coverMulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧ StackStep s s' 8 ∧
      MemStackOr s s' (fun _ => False) := by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  obtain ⟨q, t, run, _, _, step, mem, -⟩ := mulDiv64_succeeds_full a b d s hd
    (mulHi_lt (UInt64.not_le.mp ‹_›)) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem legLossNat_lt (L : Leg) (M : Market) : legLossNat L M < 2 ^ 64 := by
  unfold legLossNat
  split
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
  · omega

theorem coverLossU_toNat (L : Leg) (M : Market) :
    (coverLossU L M).toNat = legLossNat L M := by
  simp only [coverLossU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (legLossNat_lt L M)]

/-- Generalized `settleAndRefreshLeg` existence for Mode 1 (`allowBankrupt = false`) with arbitrary
capital, locked margin, pending PnL, and entry K. The mark loss is absorbed by pending PnL alone
(`legLossNat ≤ posPnl`, so the shortfall is `0`), a winning leg is credited its saturating gain, and
all cases share the exact realized-pool tail. The post-settle records are `coverD1/L/M/H`. -/
theorem settle_general_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSt : M.status = STATUS_ACTIVE) (hF : SyncFits L M H)
    (hLossLePos : legLossNat L M ≤ L.posPnl.toNat)
    (hPosLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hTotWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat)
    (hTotLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M)
    (hPosWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64)
    (hRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64) :
    ∃ (t : SvmState) (nM nI : UInt64), settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) (coverD1 D L M) (coverM1 M L) (coverH1 H L M)
        (coverL1 H L M curSlot) ∧
      StackStep s t 56 ∧ LockFacts L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm := by
  have f := pf.leg hi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have hbPool : M.realizedPool.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hbTot : M.totalPosPnl.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hbWin : (winGain L M).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hbPos : L.posPnl.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hMmFit : newMarginNat L M M.mmBps < 2 ^ 64 := by
    have h6 := hF.2.2.2.2.2.1
    omega
  have hImFit : newMarginNat L M M.imBps < 2 ^ 64 := by
    have h7 := hF.2.2.2.2.2.2.1
    omega
  by_cases hg : L.entryK < kSideOf L M
  · -- Winning leg: credit the saturating gain, then the realized-pool tail.
    obtain ⟨rg, sA, hrg, stA, memA⟩ := coverMulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    obtain ⟨hrgv, -⟩ := mulDiv64Sat_spec (by decide) (room.mono (by omega)) hrg
    have cA := c.stackOnly f memA
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, Core.Kernels.creditSatGain m L.posPnl rg sA = .ok r t :=
      ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    have cAB : Ctx s0 sB d m p (legPtrAt p i) D
        { M with totalPosPnl := M.totalPosPnl + winGain L M } H L :=
      (cA.trans cB).cc rfl (by rw [hwin]) rfl rfl
    have hloss0 : coverLossU L M = 0 := by
      unfold coverLossU legLossNat
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hg))]
      rfl
    have hpp : coverPosMid L M = L.posPnl + winGain L M := by
      unfold coverPosMid
      rw [hloss0, minU_zero_left, UInt64.sub_zero]
    have hppNat : (coverPosMid L M).toNat = L.posPnl.toNat + (winGain L M).toNat := by
      rw [hpp, UInt64.toNat_add, Nat.mod_eq_of_lt hPosWinFit]
    have hSpB : StackRoom sB 40 :=
      (StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) stA).of_sp_eq spB
    obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      coverFinK_exists pf hi curSlot (kSideOf L M) (coverPosMid L M) cAB hSpB hSt hs hr hF
        (by show (M.totalPosPnl + winGain L M).toNat ≤ M.realizedPool.toNat
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            omega)
        (by show (coverPosMid L M).toNat ≤ (M.totalPosPnl + winGain L M).toNat
            rw [hppNat, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            omega)
        (by show (coverPosMid L M).toNat ≤ M.realizedPool.toNat
            omega)
        hRes hCapFit hDCapFit
    have hnM0 : nM = UInt64.ofNat (newMarginNat L M M.mmBps) := by
      apply UInt64.toNat_inj.mp
      have h1 : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat =
          newMarginNat L M M.mmBps := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMmFit]
      rw [h1]
      exact hnM
    have hnI0 : nI = UInt64.ofNat (newMarginNat L M M.imBps) := by
      apply UInt64.toNat_inj.mp
      have h1 : (UInt64.ofNat (newMarginNat L M M.imBps)).toNat =
          newMarginNat L M M.imBps := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hImFit]
      rw [h1]
      exact hnI
    have ht1 : (M.totalPosPnl + winGain L M).toNat =
        M.totalPosPnl.toNat + (winGain L M).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (L.posPnl + winGain L M).toNat =
        L.posPnl.toNat + (winGain L M).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hPosWinFit]
    have hle : (L.posPnl + winGain L M).toNat ≤ (M.totalPosPnl + winGain L M).toNat := by
      rw [ht1, ht2]
      omega
    have hsub : (M.totalPosPnl + winGain L M) - coverPosMid L M =
        M.totalPosPnl - L.posPnl := by
      apply UInt64.toNat_inj.mp
      rw [hpp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPosLeTot), ht1, ht2]
      omega
    have hTail' : coverFinK d m p i curSlot (kSideOf L M) (L.posPnl + winGain L M) sB =
        .ok 0 t := hpp ▸ hTail
    have hRun : settleAndRefreshLeg d m p i curSlot false s = .ok 0 t := by
      unfold settleAndRefreshLeg
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
      rw [ite_eq_left hact]
      refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
          Market.kLongOff Market.kShortOff M.kLong M.kShort
        (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
      refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
      rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
      rw [ite_eq_left hg]
      refine bind_step hrg (bind_step (hwin ▸ hcs) ?_)
      exact hTail'
    have hM : { M with totalPosPnl := (M.totalPosPnl + winGain L M) - coverPosMid L M,
                       realizedPool := M.realizedPool - coverPosMid L M } = coverM1 M L := by
      unfold coverM1
      rw [hsub]
    have hH : { H with totalMm := ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM),
                       totalIm := ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI),
                       capital := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm).2.1,
                       totalLockedMm := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm).2.2 } =
        coverH1 H L M := by
      simp only [coverH1, hnM0, hnI0]
    have hL : { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                       lastRefreshSlot := curSlot, bankruptMark := 0,
                       postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                       lockedMm := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm).1 } =
        coverL1 H L M curSlot := by
      simp only [coverL1, hnM0, hnI0]
    exact ⟨t, nM, nI, hRun, hnM, hnI, cFin.cc rfl hM hH hL,
      (stA.trans (coverStep_of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
  · by_cases hl : kSideOf L M < L.entryK
    · -- Losing leg with the loss absorbed by pending PnL: firewall burn, then the shared tail.
      obtain ⟨lossV, sA, hCeil, hLossVal, hLossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
        (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
      have hLossNat : lossV.toNat = legLossNat L M := by
        rw [hLossVal, legLossNat, ite_eq_left hl]
      have hLossLe : lossV.toNat ≤ L.posPnl.toNat := hLossNat ▸ hLossLePos
      clear hLossVal
      have hpbEq : minU lossV L.posPnl = lossV := by
        apply UInt64.toNat_inj.mp
        rw [minU_toNat]
        exact Nat.min_eq_left hLossLe
      have hpbNat : (minU lossV L.posPnl).toNat = legLossNat L M := by
        rw [hpbEq, hLossNat]
      have hpbTot : (minU lossV L.posPnl).toNat ≤ M.totalPosPnl.toNat := by
        rw [hpbNat]
        exact Nat.le_trans hLossLePos hPosLeTot
      have hrem : lossV - minU lossV L.posPnl = 0 := by
        rw [hpbEq, UInt64.sub_self]
      have hfd : minU (lossV - minU lossV L.posPnl) H.capital = 0 := by
        rw [hrem, minU_zero_left]
      have hrem2 : (lossV - minU lossV L.posPnl) -
          minU (lossV - minU lossV L.posPnl) H.capital = 0 := by
        rw [hfd, hrem, UInt64.sub_self]
      have hld : minU ((lossV - minU lossV L.posPnl) -
          minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm = 0 := by
        rw [hrem2, minU_zero_left]
      have hsf : ((lossV - minU lossV L.posPnl) -
          minU (lossV - minU lossV L.posPnl) H.capital) -
          minU ((lossV - minU lossV L.posPnl) -
            minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm = 0 := by
        rw [hld, hrem2, UInt64.sub_self]
      have hbuf : minU (((lossV - minU lossV L.posPnl) -
            minU (lossV - minU lossV L.posPnl) H.capital) -
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm) M.buffer = 0 := by
        rw [hsf, minU_zero_left]
      have hcapDeb : minU (lossV - minU lossV L.posPnl) H.capital +
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm = 0 := by
        rw [hld, hfd, UInt64.add_zero]
      have cA := c.stackOnly f hLossStep.2.1
      obtain ⟨sB, hSfl, spB, cB⟩ :=
        Percolator.Verify.TypedWindDownLosingLeg.settleFirewallLoss_exists f cA lossV false
          (fun h => absurd hsf h)
          hpbTot
          (by rw [hld]
              simp only [UInt64.toNat_zero]
              exact Nat.zero_le _)
          (by rw [hld, hfd]
              simp only [UInt64.toNat_zero, Nat.add_zero]
              omega)
          (by rw [hcapDeb]
              simp only [UInt64.toNat_zero]
              exact Nat.zero_le _)
          (by rw [hbuf]
              simp only [UInt64.toNat_zero]
              exact Nat.zero_le _)
          (by rw [hbuf, hcapDeb]
              simp only [UInt64.toNat_zero, Nat.add_zero]
              have hb1 : M.insurance.toNat < 2 ^ 64 := UInt64.toNat_lt _
              omega)
          (by rw [hbuf, hcapDeb]
              simp only [UInt64.toNat_zero, Nat.add_zero]
              have hb1 : D.totalInsurance.toNat < 2 ^ 64 := UInt64.toNat_lt _
              omega)
          (by rw [hbuf, hcapDeb]
              simp only [UInt64.toNat_zero, Nat.add_zero]
              have hb1 : M.realizedPool.toNat < 2 ^ 64 := UInt64.toNat_lt _
              omega)
          (by rw [hbuf, hcapDeb]
              simp only [UInt64.toNat_zero, Nat.add_zero]
              have hb1 : D.totalResidual.toNat < 2 ^ 64 := UInt64.toNat_lt _
              omega)
      rw [hsf] at hSfl
      have hDwf : Percolator.Verify.TypedWindDownLosingLeg.waterfallD D M
          (minU lossV L.posPnl)
          (minU (((lossV - minU lossV L.posPnl) -
            minU (lossV - minU lossV L.posPnl) H.capital) -
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm) M.buffer)
          (minU (lossV - minU lossV L.posPnl) H.capital +
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm) = D := by
        rw [hbuf, hcapDeb]
        simp only [Percolator.Verify.TypedWindDownLosingLeg.waterfallD,
          Percolator.Verify.TypedWindDownLosingLeg.creditedD,
          Percolator.Verify.TypedWindDownLosingLeg.creditedM,
          minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
      have hMwf : Percolator.Verify.TypedWindDownLosingLeg.waterfallM M
          (minU lossV L.posPnl)
          (minU (((lossV - minU lossV L.posPnl) -
            minU (lossV - minU lossV L.posPnl) H.capital) -
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm) M.buffer)
          (minU (lossV - minU lossV L.posPnl) H.capital +
            minU ((lossV - minU lossV L.posPnl) -
              minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm) =
          { M with totalPosPnl := M.totalPosPnl - minU lossV L.posPnl } := by
        rw [hbuf, hcapDeb]
        simp only [Percolator.Verify.TypedWindDownLosingLeg.waterfallM,
          Percolator.Verify.TypedWindDownLosingLeg.creditedM,
          minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
      have hHwf : { H with capital := H.capital - minU (lossV - minU lossV L.posPnl) H.capital,
                           totalLockedMm := H.totalLockedMm -
                             minU ((lossV - minU lossV L.posPnl) -
                               minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm } = H := by
        rw [hld, hfd, UInt64.sub_zero, UInt64.sub_zero]
      have hLwf : { L with lockedMm := L.lockedMm -
                           minU ((lossV - minU lossV L.posPnl) -
                             minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm } = L := by
        simp only [hld, UInt64.sub_zero]
      have cB' : Ctx s0 sB d m p (legPtrAt p i) D
          { M with totalPosPnl := M.totalPosPnl - minU lossV L.posPnl } H L :=
        cB.cc hDwf hMwf hHwf hLwf
      have hLossEqU : lossV = coverLossU L M := by
        apply UInt64.toNat_inj.mp
        rw [hLossNat, coverLossU_toNat]
      have hwin0 : winGain L M = 0 := by
        rw [winGain, ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hl))]
      have hpp : coverPosMid L M = L.posPnl - minU lossV L.posPnl := by
        unfold coverPosMid
        rw [hwin0, ← hLossEqU, UInt64.add_zero]
      have hSpB : StackRoom sB 40 :=
        (StackStep.room_after (need := 40) (k := 8) (room.mono (by omega)) hLossStep.1).of_sp_eq spB
      have hpbLePos : (minU lossV L.posPnl).toNat ≤ L.posPnl.toNat := by
        rw [hpbNat]
        exact hLossLePos
      have hppNat : (coverPosMid L M).toNat =
          L.posPnl.toNat - (minU lossV L.posPnl).toNat := by
        rw [hpp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbLePos)]
      obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
        coverFinK_exists pf hi curSlot (kSideOf L M) (coverPosMid L M) cB' hSpB hSt hs hr hF
          (by show (M.totalPosPnl - minU lossV L.posPnl).toNat ≤ M.realizedPool.toNat
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbTot)]
              omega)
          (by show (coverPosMid L M).toNat ≤ (M.totalPosPnl - minU lossV L.posPnl).toNat
              rw [hppNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbTot)]
              omega)
          (by show (coverPosMid L M).toNat ≤ M.realizedPool.toNat
              rw [hppNat, hpbNat]
              omega)
          hRes hCapFit hDCapFit
      have hnM0 : nM = UInt64.ofNat (newMarginNat L M M.mmBps) := by
        apply UInt64.toNat_inj.mp
        have h1 : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat =
            newMarginNat L M M.mmBps := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMmFit]
        rw [h1]
        exact hnM
      have hnI0 : nI = UInt64.ofNat (newMarginNat L M M.imBps) := by
        apply UInt64.toNat_inj.mp
        have h1 : (UInt64.ofNat (newMarginNat L M M.imBps)).toNat =
            newMarginNat L M M.imBps := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hImFit]
        rw [h1]
        exact hnI
      have hle1 : (L.posPnl - minU lossV L.posPnl).toNat ≤
          (M.totalPosPnl - minU lossV L.posPnl).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbLePos),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbTot)]
        omega
      have hsub : (M.totalPosPnl - minU lossV L.posPnl) - coverPosMid L M =
          M.totalPosPnl - L.posPnl := by
        apply UInt64.toNat_inj.mp
        rw [hpp,
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle1),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbTot),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbLePos),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPosLeTot)]
        omega
      have hTail' : coverFinK d m p i curSlot (kSideOf L M)
          (L.posPnl - minU lossV L.posPnl) sB = .ok 0 t := hpp ▸ hTail
      have hRun : settleAndRefreshLeg d m p i curSlot false s = .ok 0 t := by
        unfold settleAndRefreshLeg
        refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
        refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
        refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
        rw [ite_eq_left hact]
        refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
          Market.kLongOff Market.kShortOff M.kLong M.kShort
          (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
        refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
        rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
        rw [ite_eq_right (by simpa using hg), ite_eq_left (by simpa using hl)]
        refine bind_step hCeil (bind_step hSfl ?_)
        dsimp only
        rw [ite_eq_right (by decide)]
        exact hTail'
      have hM : { M with totalPosPnl := (M.totalPosPnl - minU lossV L.posPnl) - coverPosMid L M,
                         realizedPool := M.realizedPool - coverPosMid L M } = coverM1 M L := by
        unfold coverM1
        rw [hsub]
      have hH : { H with totalMm := ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM),
                         totalIm := ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI),
                         capital := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M)
                           H.totalLockedMm).2.1,
                         totalLockedMm := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M)
                           H.totalLockedMm).2.2 } =
          coverH1 H L M := by
        simp only [coverH1, hnM0, hnI0]
      have hL : { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                         lastRefreshSlot := curSlot, bankruptMark := 0,
                         postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                         lockedMm := (lockRebal L.lockedMm nM (H.capital + coverPosMid L M) H.totalLockedMm).1 } =
          coverL1 H L M curSlot := by
        simp only [coverL1, hnM0, hnI0]
      exact ⟨t, nM, nI, hRun, hnM, hnI, cFin.cc rfl hM hH hL,
        (hLossStep.1.trans (coverStep_of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
    · -- Flat leg (`entryK = kSideOf`): no gain or loss phase, just the shared tail.
      have heq : L.entryK = kSideOf L M :=
        UInt64.le_antisymm (UInt64.not_lt.mp hl) (UInt64.not_lt.mp hg)
      have hwin0 : winGain L M = 0 := by
        rw [winGain, ite_eq_right (by simp [heq])]
      have hloss0 : coverLossU L M = 0 := by
        unfold coverLossU legLossNat
        rw [ite_eq_right (by simp [heq])]
        rfl
      have hpp : coverPosMid L M = L.posPnl := by
        unfold coverPosMid
        rw [hwin0, hloss0, minU_zero_left, UInt64.add_zero, UInt64.sub_zero]
      obtain ⟨t, nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
        coverFinK_exists pf hi curSlot (kSideOf L M) L.posPnl c (room.mono (by omega)) hSt hs hr hF
          (by omega)
          hPosLeTot
          (by omega)
          (by rw [← hpp]
              exact hRes)
          (by rw [← hpp]
              exact hCapFit)
          (by rw [← hpp]
              exact hDCapFit)
      have hnM0 : nM = UInt64.ofNat (newMarginNat L M M.mmBps) := by
        apply UInt64.toNat_inj.mp
        have h1 : (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat =
            newMarginNat L M M.mmBps := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMmFit]
        rw [h1]
        exact hnM
      have hnI0 : nI = UInt64.ofNat (newMarginNat L M M.imBps) := by
        apply UInt64.toNat_inj.mp
        have h1 : (UInt64.ofNat (newMarginNat L M M.imBps)).toNat =
            newMarginNat L M M.imBps := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hImFit]
        rw [h1]
        exact hnI
      have hRun : settleAndRefreshLeg d m p i curSlot false s = .ok 0 t := by
        unfold settleAndRefreshLeg
        refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
        refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
        refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
        rw [ite_eq_left hact]
        refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
          Market.kLongOff Market.kShortOff M.kLong M.kShort
          (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
        refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
        rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
        rw [ite_eq_right (by simpa using hg), ite_eq_right hl]
        exact hTail
      have hD : { D with totalResidual := D.totalResidual - L.posPnl,
                         totalCapital := D.totalCapital + L.posPnl } = coverD1 D L M := by
        unfold coverD1
        rw [hpp]
      have hM : { M with realizedPool := M.realizedPool - L.posPnl,
                         totalPosPnl := M.totalPosPnl - L.posPnl } = coverM1 M L := by
        unfold coverM1
        rw [hpp]
      have hH : { H with totalMm := ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM),
                         totalIm := ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI),
                         capital := (lockRebal L.lockedMm nM (H.capital + L.posPnl) H.totalLockedMm).2.1,
                         totalLockedMm := (lockRebal L.lockedMm nM (H.capital + L.posPnl) H.totalLockedMm).2.2 } =
          coverH1 H L M := by
        simp only [coverH1, hnM0, hnI0, hpp]
      have hL : { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                         lastRefreshSlot := curSlot, bankruptMark := 0,
                         postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                         lockedMm := (lockRebal L.lockedMm nM (H.capital + L.posPnl) H.totalLockedMm).1 } =
          coverL1 H L M curSlot := by
        simp only [coverL1, hnM0, hnI0, hpp]
      exact ⟨t, nM, nI, hRun, hnM, hnI, cFin.cc hD hM hH hL,
        stTail.mono (by omega), by
          have hLF2 := hLF
          rw [← hpp] at hLF2
          exact hLF2⟩

/-! ### 3. Fee Arithmetic For The Generalized Mode 1 -/

/-- Ceiling notional of the target leg at the mark price, as a natural number. -/
def coverNotionalNat (L : Leg) (M : Market) : Nat :=
  ceilMulDiv (effNat L M) M.markPrice.toNat POS_SCALE.toNat

/-- Maximum liquidation fee (notional times fee bps over the bps denominator), as a natural. -/
def coverMaxFeeNat (L : Leg) (M : Market) : Nat :=
  floorMulDiv (coverNotionalNat L M) M.liqFeeBps.toNat BPS_DEN.toNat

/-- Free capital plus locked margin of the target portfolio after the generalized settle. -/
def coverAvailNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  (coverH1 H L M).capital.toNat +
    (lockRebal L.lockedMm (UInt64.ofNat (newMarginNat L M M.mmBps))
      (H.capital + coverPosMid L M) H.totalLockedMm).1.toNat

/-- The liquidation fee actually charged: the maximum fee capped at the available funds. -/
def coverFeeNat (H : PortfolioHeader) (L : Leg) (M : Market) : Nat :=
  min (coverMaxFeeNat L M) (coverAvailNat H L M)

/-- Portfolio header after the generalized settle and the liquidation fee debit: the fee is taken
first from free capital, then from locked margin. -/
def coverFeeH (H : PortfolioHeader) (L : Leg) (M : Market) (fee : UInt64) : PortfolioHeader :=
  { coverH1 H L M with
    capital := (coverH1 H L M).capital - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital,
    totalLockedMm := (coverH1 H L M).totalLockedMm -
      (fee - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital) }

/-- Target leg after the generalized settle and the liquidation fee debit. -/
def coverFeeL (H : PortfolioHeader) (L : Leg) (M : Market) (slot fee : UInt64) : Leg :=
  { coverL1 H L M slot with
    lockedMm := (coverL1 H L M slot).lockedMm -
      (fee - TypedLiqPhases.feeFreeOf fee (coverH1 H L M).capital) }

/-- The settled leg's locked margin is the `lockRebal` first component, independent of the slot. -/
theorem coverL1_lockedMm (H : PortfolioHeader) (L : Leg) (M : Market) (slot : UInt64) :
    (coverL1 H L M slot).lockedMm =
      (lockRebal L.lockedMm (UInt64.ofNat (newMarginNat L M M.mmBps))
        (H.capital + coverPosMid L M) H.totalLockedMm).1 :=
  rfl

/-- `(lockRebal a 0 c t)` frees the whole old lock into capital and drops the total lock by `a`. -/
theorem lockRebal_zeroMm (a c t : UInt64) :
    lockRebal a 0 c t = (0, c + a, t - a) := by
  unfold lockRebal
  by_cases h1 : a > 0
  · simp [h1]
  · have ha : a = 0 := u64_eq_zero_of_not_pos h1
    simp [ha]

/-- Generalized Mode 1 target-side full close: the debited leg is freed to `zeroLeg` (its locked
margin joins free capital), the market loses one active leg, and the header drops the leg's cached
margins. Works for an arbitrary locked margin bounded by the header total. -/
theorem coverDebitFreeK_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40) (active : L.active ≠ 0)
    (pnl : L.posPnl = 0) (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0,
                 capital := H.capital + L.lockedMm,
                 totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  have hLR := lockRebal_zeroMm L.lockedMm H.capital H.totalLockedMm
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im
    lockLe cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have z : Leg.read t (legPtrAt p i) = zeroLeg := zero (cu.rl ▸ by simp [active, pnl, hLR])
  refine ⟨t, ?_, dex.trans cu.rd, mkt.trans cu.rm, ?_, z, fun j hj ne => ?_, ?_⟩
  · have db : debitLegRaw m p i L.rawBasis curSlot s = .ok () u := by
      unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
      simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
      exact bind_step raw (bind_step side (bind_step debit sync))
    exact bind_step db free
  · rw [hdr, cu.rh]
    simp [hLR]
  · exact (other j hj ne).trans (Ctx.other_leg pf hi hj (Ne.symm ne) cu ▸ rfl)
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)

/-! ### 4. Generalized Multi-Leg Mode 1 Conditions And Postcondition -/

/-- Generalized multi-leg Mode 1 (keeper takeover) preconditions: Part 2's conditions with every
simplifying assumption dropped. The target leg may carry arbitrary pending PnL (only bounded by
the mark loss, the pool, and the realized payout fits), arbitrary free capital and locked margin,
arbitrary entry K, and the market may charge a general liquidation fee. The only under-maintenance
requirement after the settle is `postBreach`: post-settle free capital plus locked margin stays
below the refreshed maintenance margin, so Core's Mode 1 equity guard passes with shortfall `0`.
Keeper solvency premises are stated against the post-settle market `coverM1 M L`. -/
structure MultiLegMode1GeneralConditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  i : UInt64
  k : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  nine : decide (nAcc ≥ 9) = true
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s =
    .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom sIn 2048
  guards : ∀ t, MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    AccountView.nextCursor tokProg t = .ok kp t ∧ AccountView.nextCursor kp t = .ok ko t ∧
    (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) t =
      .ok trailStart t ∧ TypedLiqMode1.TakerGuards dex victim kp ko pid t
  pubkeys : ∀ t, MemStackOr sIn t (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  lossLePos : legLossNat L M ≤ L.posPnl.toNat
  posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat
  totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M
  posWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64
  posMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat
  capFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64
  dCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64
  cachedPos : 0 < L.cachedMm.toNat
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  feeBpsLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  availFit : (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat < 2 ^ 64
  postBreach : (coverH1 H L M).capital.toNat + (coverL1 H L M slot).lockedMm.toNat <
    (UInt64.ofNat (newMarginNat L M M.mmBps)).toNat
  fits : SyncFits L M H
  mmFresh : L.cachedMm.toNat = newMarginNat L M M.mmBps
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  multiLeg : 2 ≤ activeLegCount sIn (AccountView.dataPtr victim)
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 9 then nAcc - 9 else 0) i j sIn
  feeLive : ∀ (u : SvmState) (fee : UInt64),
    Ctx sIn u (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) (coverD1 D L M) (coverM1 M L) (coverH1 H L M)
      (coverL1 H L M slot) →
    fee.toNat = coverFeeNat H L M →
    ∃ u', TypedLiqPhases.liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) (coverH1 H L M).capital
        (coverL1 H L M slot).lockedMm fee tokProg vault mint liqTok (AccountView.keyPtr dex) u =
      .ok () u' ∧
      Ctx sIn u' (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) (TypedLiqPhases.feeDex (coverD1 D L M) fee)
        (coverM1 M L) (coverFeeH H L M fee) (coverFeeL H L M slot fee) ∧
      u'.stackSp = u.stackSp ∧ MemBelowSpOr u u' (fun _ => False)
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot) (coverM1 M L)
      L.side L.rawBasis) (bumped (coverM1 M L)) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot) (coverM1 M L)
      L.side L.rawBasis) (bumped (coverM1 M L)) (coverM1 M L).mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK (coverM1 M L) L.market slot)
      (coverM1 M L) L.side L.rawBasis) (bumped (coverM1 M L)) (coverM1 M L).imBps ≤
    HK.capital.toNat + HK.totalLockedMm.toNat
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact generalized multi-leg Mode 1 outcome: the target leg is cleared (its `rawBasis` and the
portfolio `totalMm` strictly drop, `activeLegCount` drops by one), every sibling leg is untouched,
the DEX pays the liquidation fee, the market loses one active leg, and the keeper holds the leg. -/
def MultiLegMode1GeneralPost {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK (coverM1 h.M h.L) h.L.market h.slot) (coverM1 h.M h.L)
    h.L.side h.L.rawBasis
  let M' := bumped (coverM1 h.M h.L)
  2 ≤ activeLegCount h.sIn pT ∧ activeLegCount h.sIn pT ≤ 8 ∧
  activeLegCount post pT + 1 = activeLegCount h.sIn pT ∧
  (∃ fee : UInt64, fee.toNat = coverFeeNat h.H h.L h.M ∧
    Dex.read post (AccountView.dataPtr h.dex) = TypedLiqPhases.feeDex (coverD1 h.D h.L h.M) fee ∧
    Market.read post (AccountView.dataPtr h.mkt) =
      coverM1 h.M h.L ∧
    PortfolioHeader.read post pT =
      { coverFeeH h.H h.L h.M fee with
        totalMm := if (coverFeeH h.H h.L h.M fee).totalMm ≥ (coverFeeL h.H h.L h.M h.slot fee).cachedMm
          then (coverFeeH h.H h.L h.M fee).totalMm - (coverFeeL h.H h.L h.M h.slot fee).cachedMm
          else 0,
        totalIm := if (coverFeeH h.H h.L h.M fee).totalIm ≥ (coverFeeL h.H h.L h.M h.slot fee).cachedIm
          then (coverFeeH h.H h.L h.M fee).totalIm - (coverFeeL h.H h.L h.M h.slot fee).cachedIm
          else 0,
        capital := (coverFeeH h.H h.L h.M fee).capital + (coverFeeL h.H h.L h.M h.slot fee).lockedMm,
        totalLockedMm := (coverFeeH h.H h.L h.M fee).totalLockedMm -
          (coverFeeL h.H h.L h.M h.slot fee).lockedMm } ∧
    (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
    Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
    (Leg.read post (legPtrAt pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
    (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧
      nI.toNat = newMarginNat kl M' M'.imBps ∧
      Leg.read post (legPtrAt pK h.k) =
        { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                  postOracle := if (coverM1 h.M h.L).lastOracleSlot == h.slot then 1 else 0,
                  lockedMm := nM }) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ h.k →
      Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j)))

private theorem run_congr' {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run

/-- The generalized Mode 1 remainder after the target settle, with the post-settle free capital
and locked margin read back from the settled records. -/
def multiLegMode1GenNext (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (nAcc rawB freeCap legLock nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← multiLegMode1Setup mkt pid tokProg nAcc
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 freeCap legLock nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid nAcc 0 1 side rawB slot mid ctx i)

theorem multiLeg_mode1_general_wire_prefix {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s)
    {t post : SvmState} {nM freeCap legLock : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)
      (coverD1 h.D h.L h.M) (coverM1 h.M h.L) H' L')
    (hc : H'.capital = freeCap) (hl : L'.lockedMm = legLock) (hm : L'.cachedMm = nM)
    (hp : L'.posPnl = 0)
    (next : multiLegMode1GenNext h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis freeCap legLock nM h.L.side h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr' ?_ next
  simp (config := {decide := true}) only [multiLegMode1GenNext, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana,
    beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or, decide_false,
    UInt64.sub_self, ge_iff_le, gt_iff_lt]
  all_goals rfl

abbrev MultiLegMode1GeneralConditions.d {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) : Ptr :=
  AccountView.dataPtr h.dex
abbrev MultiLegMode1GeneralConditions.m {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) : Ptr :=
  AccountView.dataPtr h.mkt
abbrev MultiLegMode1GeneralConditions.pK {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) : Ptr :=
  AccountView.dataPtr h.kp
abbrev MultiLegMode1GeneralConditions.pT {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev MultiLegMode1GeneralConditions.Q {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) : Ptr → Prop :=
  TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK

/-- Stack-step mem preservation for `mulDiv64`, in `Below` form (mulDiv64 analogue of
`mulDiv64Ceil_belowSp`). -/
theorem mulDiv64_belowSp {a b d r : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : LeanSVM.Math.mulDiv64 a b d s = .ok r t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨-, -, stk, mem⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d r s t room.1 run
  refine ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), ?_⟩
  rcases stk with h | h
  · rw [h]
    exact Nat.le_refl _
  · rw [h, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
    omega

theorem multiLeg_mode1_general_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1GeneralPost h sPost ∧
      MemStackOr h.sIn sPost h.Q := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have kidx := h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hImLe : h.L.cachedIm.toNat ≤ h.H.totalIm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.2
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.cachedPos
  have hnM0 : 0 < newMarginNat h.L h.M h.M.mmBps := by
    rw [← h.mmFresh]
    exact hPosCachedMm
  obtain ⟨t, nM, nI, settle, vM, vI, ct, st1, hLF1⟩ := settle_general_exists pfT h.idx h.slot
    h.reads (h.room.mono (by omega)) sideNe h.risk h.activeMarket h.fits h.lossLePos h.posLeTot
    h.totWinPool h.totLossPool h.posWinFit h.posMidRes h.capFit h.dCapFit
  have hXlt : newMarginNat h.L h.M h.M.mmBps < 2 ^ 64 := by
    have h6 := h.fits.2.2.2.2.2.1
    omega
  have hYlt : newMarginNat h.L h.M h.M.imBps < 2 ^ 64 := by
    have h7 := h.fits.2.2.2.2.2.2.1
    omega
  have hnM0u : nM = UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps) :=
    UInt64.toNat_inj.mp (by rw [vM, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hXlt])
  have hnI0u : nI = UInt64.ofNat (newMarginNat h.L h.M h.M.imBps) :=
    UInt64.toNat_inj.mp (by rw [vI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hYlt])
  have eLmm : (coverL1 h.H h.L h.M h.slot).cachedMm = nM := hnM0u.symm
  have eLim : (coverL1 h.H h.L h.M h.slot).cachedIm = nI := hnI0u.symm
  have hlf2 : (coverH1 h.H h.L h.M).totalLockedMm.toNat + h.L.lockedMm.toNat =
      h.H.totalLockedMm.toNat + (coverL1 h.H h.L h.M h.slot).lockedMm.toNat := by
    have h2' := hLF1.2
    rw [hnM0u] at h2'
    exact h2'
  have hcap1 : (coverH1 h.H h.L h.M).capital.toNat +
      (coverH1 h.H h.L h.M).totalLockedMm.toNat < 2 ^ 64 := by
    have h1' := hLF1.1
    rw [hnM0u] at h1'
    show (lockRebal h.L.lockedMm (UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps))
        (h.H.capital + coverPosMid h.L h.M) h.H.totalLockedMm).2.1.toNat +
      (lockRebal h.L.lockedMm (UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps))
        (h.H.capital + coverPosMid h.L h.M) h.H.totalLockedMm).2.2.toNat < 2 ^ 64
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by
      have hf := h.capFit
      omega)] at h1'
    have hf := h.capFit
    omega
  have hlockLe1 : (coverL1 h.H h.L h.M h.slot).lockedMm.toNat ≤
      (coverH1 h.H h.L h.M).totalLockedMm.toNat := by
    have h1 := h.lockLe
    omega
  have st1 : StackStep h.sIn t 56 :=
    ((TypedTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  let tc : UInt64 := if h.nAcc > 9 then h.nAcc - 9 else 0
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := by
    rw [vM]
    exact h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := by
    rw [vI]
    exact h.fits.2.2.2.2.2.2.1
  have hfitT : SyncFits (coverL1 h.H h.L h.M h.slot) (coverM1 h.M h.L) (coverH1 h.H h.L h.M) :=
    syncFits_after h.fits rfl rfl vM vI hnM0u.symm hnI0u.symm
      (by
        rw [hnM0u]
        rfl) (by
        rw [hnI0u]
        rfl) (by
        show (lockRebal h.L.lockedMm (UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps))
            (h.H.capital + coverPosMid h.L h.M) h.H.totalLockedMm).1.toNat ≤
          (lockRebal h.L.lockedMm (UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps))
            (h.H.capital + coverPosMid h.L h.M) h.H.totalLockedMm).2.2.toNat
        have h1 := h.lockLe
        have h2' := hLF1.2
        rw [hnM0u] at h2'
        omega) hcap1
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤ (coverH1 h.H h.L h.M).totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤ (coverH1 h.H h.L h.M).totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
        (coverH1 h.H h.L h.M).totalLockedMm.toNat ∧
      (coverH1 h.H h.L h.M).capital.toNat + (coverH1 h.H h.L h.M).totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    have h2m : h.L.cachedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤
        h.H.totalMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.1
    have h2i : h.L.cachedIm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤
        h.H.totalIm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.2
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.1
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hfmFit' : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
        newMarginNat h.L h.M h.M.mmBps < 2 ^ 64 := by
      rw [← vM]
      exact hfmFit
    have hfiFit' : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
        newMarginNat h.L h.M h.M.imBps < 2 ^ 64 := by
      rw [← vI]
      exact hfiFit
    refine ⟨?_, ?_, ?_, hcap1⟩
    · show (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤
        ((if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) +
          UInt64.ofNat (newMarginNat h.L h.M h.M.mmBps)).toNat
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hXlt,
        Nat.mod_eq_of_lt hfmFit', ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · show (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤
        ((if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) +
          UInt64.ofNat (newMarginNat h.L h.M h.M.imBps)).toNat
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hYlt,
        Nat.mod_eq_of_lt hfiFit', ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · omega
  obtain ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, effVal',
    notRun, notVal, cb, cv, belowAV, vroom⟩ :=
    multiLeg_mode1_fresh_notional_exists qf h.idx h.reads.rm ct roomT h.nine
      (fun X hX => by
        obtain ⟨c1, c2, c3, -⟩ := h.guards X hX
        exact ⟨c1, c2, c3⟩)
      h.pubkeys h.nonzero h.mktHdr h.mktHdrValid
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        rw [eLmm]
        exact vM⟩
      h.magic h.fresh sideNe h.risk h.fits.1 hfitT h1Bound h.siblings
  have hnotFit : coverNotionalNat h.L h.M < 2 ^ 64 := h.fits.1
  have hmaxFit : coverMaxFeeNat h.L h.M < 2 ^ 64 := by
    have h1 : coverMaxFeeNat h.L h.M ≤ coverNotionalNat h.L h.M := by
      have h2 : coverNotionalNat h.L h.M * h.M.liqFeeBps.toNat / BPS_DEN.toNat ≤
          coverNotionalNat h.L h.M * BPS_DEN.toNat / BPS_DEN.toNat :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ h.feeBpsLe)
      rw [Nat.mul_comm _ BPS_DEN.toNat, Nat.mul_div_cancel_left _ (by decide)] at h2
      exact h2
    omega
  obtain ⟨maxFee, w, maxRun, maxVal, -, maxStep, maxMem, -⟩ :=
    mulDiv64_succeeds_full notional h.M.liqFeeBps BPS_DEN v (by decide)
      (by
        rw [notVal, effVal']
        exact hmaxFit) (vroom.mono (by omega))
  have maxVal' : maxFee.toNat = coverMaxFeeNat h.L h.M := by
    unfold coverMaxFeeNat coverNotionalNat
    rw [maxVal, notVal, effVal']
    rfl
  let feeV : UInt64 := if maxFee < (coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm
    then maxFee else (coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm
  have hfeeDef : feeV = if maxFee < (coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm
    then maxFee else (coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm := rfl
  have hAvailNatEq : ((coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm).toNat = coverAvailNat h.H h.L h.M := by
    unfold coverAvailNat
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h.availFit, coverL1_lockedMm]
  have hfeeVal : feeV.toNat = coverFeeNat h.H h.L h.M := by
    unfold coverFeeNat
    rw [hfeeDef]
    by_cases hh : maxFee < (coverH1 h.H h.L h.M).capital +
        (coverL1 h.H h.L h.M h.slot).lockedMm
    · rw [ite_eq_left hh, maxVal']
      have hlt : maxFee.toNat < ((coverH1 h.H h.L h.M).capital +
          (coverL1 h.H h.L h.M h.slot).lockedMm).toNat := UInt64.lt_iff_toNat_lt.mp hh
      rw [hAvailNatEq, maxVal'] at hlt
      exact (Nat.min_eq_left (Nat.le_of_lt hlt)).symm
    · rw [ite_eq_right hh, hAvailNatEq]
      have hle : coverAvailNat h.H h.L h.M ≤ coverMaxFeeNat h.L h.M := by
        have hhNat : ¬ maxFee.toNat < ((coverH1 h.H h.L h.M).capital +
            (coverL1 h.H h.L h.M h.slot).lockedMm).toNat :=
          fun hlt => hh (UInt64.lt_iff_toNat_lt.mpr hlt)
        have h2 : ((coverH1 h.H h.L h.M).capital +
            (coverL1 h.H h.L h.M h.slot).lockedMm).toNat ≤ maxFee.toNat :=
          Nat.le_of_not_lt hhNat
        rwa [hAvailNatEq, maxVal'] at h2
      exact (Nat.min_eq_right hle).symm
  have cw : Ctx h.sIn w (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)
      (coverD1 h.D h.L h.M) (coverM1 h.M h.L) (coverH1 h.H h.L h.M)
      (coverL1 h.H h.L h.M h.slot) :=
    cv.stackOnly fT (memStackOr_false_of_stack maxMem)
  obtain ⟨vf2, feeRun, cf2, spf, feeMem⟩ := h.feeLive w feeV cw hfeeVal
  have roomW : StackRoom w 1000 := maxStep.room_after (vroom.mono (by omega))
  have roomVf2 : StackRoom vf2 1000 := roomW.of_sp_eq spf
  have belowAVf2 : Below a vf2 h.Q :=
    (belowAV.trans (Below.weaken (fun _ => False.elim)
      (mulDiv64_belowSp (vroom.mono (by omega)) maxRun))).trans
      (Below.weaken (fun _ => False.elim) ⟨feeMem, by
        have hsp := congrArg UInt64.toNat spf
        omega⟩)
  have kleg (j : UInt64) (hj : j.toNat < 8) :
      Leg.read vf2 (legPtrAt h.pK j) = Leg.read h.sIn (legPtrAt h.pK j) :=
    foreign_leg qf h.idx hj (op17_wall_of_ctx fT cf2)
  have wVf2 := quadL qf h.idx (op17_wall_of_ctx fT cf2)
  obtain ⟨u1, u2, u3, u4, nK, nIK, alloc, c1rl, settleK, credit, imRun, hK, hIK, c4, cT, roomU4⟩ :=
    mode1_keeper_takeover_exists qf h.idx h.kidx cf2 h.kreads roomT roomVf2 nz r0 r1 r2 r3
      belowAVf2 h.pubkeys h.nonzero h.keyValid h.keyDisj h.magic h.fresh sideNe h.risk
      h.kfree h.kocc h.kmiss h.kother h.kmm h.kim h.kcap h.kcnt h.kfits h.kback h.kcover
  have bm : (if (coverFeeH h.H h.L h.M feeV).totalMm ≥
        (coverFeeL h.H h.L h.M h.slot feeV).cachedMm
      then (coverFeeH h.H h.L h.M feeV).totalMm - (coverFeeL h.H h.L h.M h.slot feeV).cachedMm
      else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    show (if (coverH1 h.H h.L h.M).totalMm ≥ (coverL1 h.H h.L h.M h.slot).cachedMm
      then (coverH1 h.H h.L h.M).totalMm - (coverL1 h.H h.L h.M h.slot).cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0)
    rw [show (coverH1 h.H h.L h.M).totalMm =
        (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM from by
        rw [hnM0u]
        rfl, eLmm]
    exact tot_back _ nM (by
      rw [vM]
      exact h.fits.2.2.2.2.2.1)
  have bmI : (if (coverFeeH h.H h.L h.M feeV).totalIm ≥
        (coverFeeL h.H h.L h.M h.slot feeV).cachedIm
      then (coverFeeH h.H h.L h.M feeV).totalIm - (coverFeeL h.H h.L h.M h.slot feeV).cachedIm
      else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    show (if (coverH1 h.H h.L h.M).totalIm ≥ (coverL1 h.H h.L h.M h.slot).cachedIm
      then (coverH1 h.H h.L h.M).totalIm - (coverL1 h.H h.L h.M h.slot).cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0)
    rw [show (coverH1 h.H h.L h.M).totalIm =
        (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI from by
        rw [hnI0u]
        rfl, eLim]
    exact tot_back _ nI (by
      rw [vI]
      exact h.fits.2.2.2.2.2.2.1)
  have hfeeFreeVal : (TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital).toNat =
      min feeV.toNat (coverH1 h.H h.L h.M).capital.toNat := by
    unfold TypedLiqPhases.feeFreeOf
    by_cases hh : feeV < (coverH1 h.H h.L h.M).capital
    · rw [ite_eq_left hh]
      exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hh))).symm
    · rw [ite_eq_right hh]
      have hhNat : ¬ feeV.toNat < (coverH1 h.H h.L h.M).capital.toNat :=
        fun hlt => hh (UInt64.lt_iff_toNat_lt.mpr hlt)
      have h1 : (coverH1 h.H h.L h.M).capital.toNat ≤ feeV.toNat :=
        Nat.le_of_not_lt hhNat
      exact (Nat.min_eq_right h1).symm
  have hffLeFee : (TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital).toNat ≤
      feeV.toNat := by
    rw [hfeeFreeVal]
    exact Nat.min_le_left _ _
  have hffLeCap : (TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital).toNat ≤
      (coverH1 h.H h.L h.M).capital.toNat := by
    rw [hfeeFreeVal]
    exact Nat.min_le_right _ _
  have hfeeLockLe : (feeV - TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital).toNat ≤
      (coverL1 h.H h.L h.M h.slot).lockedMm.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hffLeFee, hfeeFreeVal]
    have h1 := hfeeVal
    have h2 : feeV.toNat ≤ (coverH1 h.H h.L h.M).capital.toNat +
        (coverL1 h.H h.L h.M h.slot).lockedMm.toNat := by
      have h3 : feeV.toNat ≤ coverAvailNat h.H h.L h.M := by
        rw [hfeeVal]
        exact Nat.min_le_right _ _
      rwa [← hAvailNatEq, UInt64.toNat_add, Nat.mod_eq_of_lt h.availFit] at h3
    omega
  have hfeeLockLeTlm : (feeV - TypedLiqPhases.feeFreeOf feeV
      (coverH1 h.H h.L h.M).capital).toNat ≤ (coverH1 h.H h.L h.M).totalLockedMm.toNat := by
    have h1 := hfeeLockLe
    have h2 := hlockLe1
    omega
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ :=
    coverDebitFreeK_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) h.activeLeg rfl (by
      show ((coverL1 h.H h.L h.M h.slot).lockedMm -
          (feeV - TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital)).toNat ≤
        ((coverH1 h.H h.L h.M).totalLockedMm -
          (feeV - TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital)).toNat
      rw [UInt64.toNat_sub_of_le _ _ hfeeLockLe, UInt64.toNat_sub_of_le _ _ hfeeLockLeTlm]
      have h1 := hlockLe1
      omega) (by
      have h1 := h.count
      have hceq : (coverM1 h.M h.L).activeLegs.toNat = h.M.activeLegs.toNat := rfl
      show 1 ≤ ((coverM1 h.M h.L).activeLegs + 1).toNat
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      have h2 := h.kcnt
      omega) (by
      rw [bm]
      exact h.mm) (by
      rw [bmI]
      exact h.im) (by
      show ((coverH1 h.H h.L h.M).capital -
          TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital).toNat +
        ((coverH1 h.H h.L h.M).totalLockedMm -
          (feeV - TypedLiqPhases.feeFreeOf feeV (coverH1 h.H h.L h.M).capital)).toNat < 2 ^ 64
      rw [UInt64.toNat_sub_of_le _ _ hffLeCap, UInt64.toNat_sub_of_le _ _ hfeeLockLeTlm]
      have h1 := hcap1
      omega)
  have fLr1 : (coverFeeL h.H h.L h.M h.slot feeV).rawBasis = h.L.rawBasis := rfl
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId a.stackSp h.i oi vf2 = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun (by
          rw [← fLr1]
          exact debitRun)))))))
  obtain ⟨cu1, cu2, -, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards vf2 (op17_wall_of_ctx fT cf2)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis
      h.slot h.M.marketId a.stackSp h.i vf2 = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cf2.rm) (rest _ (by simpa only [hs, ↓reduceIte, coverM1] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cf2.rm) (rest _ (by simpa only [hs, ↓reduceIte, coverM1] using h.liveOi))
  have hnM : 0 < nM.toNat := by
    rw [vM]
    exact hnM0
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using hnM)
  have hpost : (coverH1 h.H h.L h.M).capital.toNat +
      (coverL1 h.H h.L h.M h.slot).lockedMm.toNat <
      newMarginNat h.L h.M h.M.mmBps := by
    have h1 := h.postBreach
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hXlt] at h1
  have hAvailLt : ((coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm).toNat < nM.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h.availFit, vM]
    exact hpost
  have hnMu : (coverH1 h.H h.L h.M).capital +
      (coverL1 h.H h.L h.M h.slot).lockedMm < nM :=
    UInt64.lt_iff_toNat_lt.mpr hAvailLt
  have run : multiLegMode1GenNext h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis (coverH1 h.H h.L h.M).capital (coverL1 h.H h.L h.M h.slot).lockedMm nM h.L.side
      h.slot h.M.marketId h.i t = .ok () f := by
    unfold multiLegMode1GenNext
    refine bind_step setup (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds _ _ b h.availFit)
      (bind_step (checkedAdd64_succeeds _ _ b (by
        have hf := h.availFit
        have h2 : ((coverH1 h.H h.L h.M).capital +
            (coverL1 h.H h.L h.M h.slot).lockedMm).toNat =
            (coverH1 h.H h.L h.M).capital.toNat +
              (coverL1 h.H h.L h.M h.slot).lockedMm.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt h.availFit]
        simp only [UInt64.toNat_zero, Nat.add_zero]
        omega)) ?_)
    simp only [UInt64.add_zero]
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_))
    refine bind_step maxRun ?_
    simp only [↓reduceIte, (show ¬ ((0 : UInt64) > 0) by decide)]
    rw [TypedLiqPhases.liqFeeThen_eq]
    exact bind_step feeRun tail
  have wire := multiLeg_mode1_general_wire_prefix h settle ct rfl rfl hnM0u.symm rfl run
  have disp : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact wire
  have klegF := (foreign_leg qf h.idx h.kidx wallF).trans
    ((foreign_leg qf h.idx h.kidx (op17_wall_of_ctx fT cT)).symm.trans c4.rl)
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr hMmLe
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read h.sIn (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cf2]
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt h.pT h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  refine ⟨f, wire, disp, ⟨h.multiLeg, activeLegCount_le_8 h.sIn h.pT,
    activeLegCount_after_zero h.idx hOpenIn legF sibs, feeV, hfeeVal, dexF, ?_, hdrF, ?_, legF, ?_,
    sibs, ⟨nK, nIK, hK, hIK, klegF⟩, fun j hj ne => ?_⟩, ?_⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdrF, bm, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    have hcpos := h.cachedPos
    omega
  · rw [legF]
    exact h.risk
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4, kleg j hj]
  · exact (wVf2.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same
      (quadL qf h.idx wallF)

/-- Constructive generalized multi-leg Mode 1 liquidation (`handleLiquidate` +
`Core.dispatch`), with no simplifying assumptions on the target leg, header, or market fee. -/
theorem multiLeg_mode1_general_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1GeneralPost h sPost := by
  obtain ⟨sPost, hw, hd, hp, -⟩ := multiLeg_mode1_general_constructive_framed h
  exact ⟨sPost, hw, hd, hp⟩

/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Mode 1 Witness (Core `handleLiquidate` + `dispatch`) -/

section TwoLegWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.FrameAuto (slotSize)
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain

def mwSlot : UInt64 := 100
private def mwPid : Pubkey := ⟨10, 0, 0, 0⟩
private def mwDexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def mwM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def mwPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def mwLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def mwMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def mwVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
private def mwM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def mwOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩
private def mwKpKey : Pubkey := ⟨11, 0, 0, 0⟩
private def mwKoKey : Pubkey := ⟨12, 0, 0, 0⟩

private def mwDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat mwMintKey ++
    witPubkey Dex.vaultPdaOff.toNat mwVaultKey ++
    witU64 Dex.vaultBalanceOff.toNat 1120 ++
    witU64 Dex.totalCapitalOff.toNat 100 ++
    witU64 Dex.totalResidualOff.toNat 1000 ++
    witU64 Dex.totalBufferOff.toNat 20)

private def mwMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat mwDexKey ++
    witU64 Market.markPriceOff.toNat 0 ++
    witU64 Market.lastOracleSlotOff.toNat mwSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.liqFeeBpsOff.toNat 100 ++
    witU64 Market.realizedPoolOff.toNat 1000 ++
    witU64 Market.totalPosPnlOff.toNat 50 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

/-- Victim: leg 0 (market 1, long, losing vs entry K, `posPnl = 50`, `lockedMm = 10`) is the
target, leg 1 (market 2, short) is a sibling covered by its own `100` locked margin. Portfolio
free capital is `10`. Portfolio equity `10 + 110 + 50 = 170` is below `totalMm = 200`. -/
private def mwPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 110 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 10 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 200 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) mwM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) 20000 ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 100 ++
    witU64 (144 + Leg.posPnlOff.toNat) 50 ++
    witU64 (144 + Leg.lockedMmOff.toNat) 10 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) mwM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 100 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
private def mwKpData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 2 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwKoKey ++
    witU64 PortfolioHeader.capitalOff.toNat 1000)

private def mwDexAcct : ChainAcct := WitnessAuto.mkAcct mwDexKey mwPid 1 mwDexData
private def mwM0Acct : ChainAcct := WitnessAuto.mkAcct mwM0Key mwPid 1 (mwMktData 1)
private def mwM1Acct : ChainAcct := WitnessAuto.mkAcct mwM1Key mwPid 1 (mwMktData 2)
private def mwPflAcct : ChainAcct := WitnessAuto.mkAcct mwPflKey mwPid 1 mwPflData
private def mwKpAcct : ChainAcct := WitnessAuto.mkAcct mwKpKey mwPid 1 mwKpData
private def mwEmptyAcct (k : Pubkey) : ChainAcct := WitnessAuto.mkAcct k splTokenProgId 1 ByteArray.empty

abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]

def mwChain : Chain :=
  WitnessAuto.mkChain mwSlot
    [mwDexAcct, mwM0Acct, mwPflAcct, mwEmptyAcct mwLiqTokKey, mwEmptyAcct mwMintKey,
     mwEmptyAcct mwVaultKey, mwEmptyAcct splTokenProgId, mwKpAcct, mwEmptyAcct mwKoKey, mwM1Acct]

private theorem mwDex_size : mwDexData.size = Dex.size.toNat := by
  simp [mwDexData, witSparseBytes_size, Dex.size]
private theorem mwMkt_size (mid : UInt64) : (mwMktData mid).size = Market.size.toNat := by
  simp [mwMktData, witSparseBytes_size, Market.size]
private theorem mwPfl_size : mwPflData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl
private theorem mwKp_size : mwKpData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl

theorem mwSetup : LocalTxSetup mwChain mwMetas [mwKoKey] liqMode1Ix mwPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq mwDex_size) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 1)) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq mwPfl_size) (by decide)
    · decide
    · decide
    · decide
    · decide
    · exact Nat.le_trans (Nat.le_of_eq mwKp_size) (by decide)
    · decide
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 2)) (by decide))
    (by decide) (by decide) (by decide)

attribute [local irreducible] serializeTx

/-- A dirty-slot data footprint avoids the program-id bytes. -/
theorem dirty_disj_progId {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) {dirty : List Nat} {x : Ptr} (hx : inSpan b.progIdPtr 32 x) :
    ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_progId b hnd hx

/-- A field inside the 88-byte header of a slot avoids every dirty-slot data footprint. -/
theorem dirty_disj_slotField {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88)
    {x : Ptr} (hx : inSpan (b.slotPtr k.val + off) w x) : ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_slotField b hnd hw hx

/-- The data bytes of a non-dirty slot avoid every dirty-slot data footprint. -/
theorem dirty_disj_data {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} (hk : k.val ∉ dirty) {w : UInt64}
    (hw : w.toNat ≤ (b.acct k).data.size) {x : Ptr} (hx : inSpan (b.dataPtr k.val) w x) :
    ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_data b hnd hk hw hx

private def mwDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := mwMintKey, vaultPda := mwVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 1120, totalCapital := 100, totalInsurance := 0, totalResidual := 1000,
    totalRewards := 0, totalBuffer := 20 }

private def mwMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := mwDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 0, lastOracleSlot := mwSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 100, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 1000,
    insurance := 0, totalPosPnl := 50, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def mwHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 110,
    dex := mwDexKey, owner := mwOwnerKey, capital := 10, totalMm := 200, totalIm := 200,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwHKVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 2, totalLockedMm := 0,
    dex := mwDexKey, owner := mwKoKey, capital := 1000, totalMm := 0, totalIm := 0,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := mwM0Key, rawBasis := POS_SCALE, entryK := 20000, posPnl := 50,
    cachedMm := 100, cachedIm := 100, lastRefreshSlot := mwSlot, lockedMm := 10 }

private def mwL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := mwM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 100, lastRefreshSlot := mwSlot, lockedMm := 100 }

private theorem mwDex_read_eq : Dex.readBytes mwDexData = mwDVal := by decide +kernel
private theorem mwM0_read_eq : Market.readBytes (mwMktData 1) = mwMVal 1 := by decide +kernel
private theorem mwM1_read_eq : Market.readBytes (mwMktData 2) = mwMVal 2 := by decide +kernel
private theorem mwH_read_eq : PortfolioHeader.readBytes mwPflData = mwHVal := by decide +kernel
private theorem mwHK_read_eq : PortfolioHeader.readBytes mwKpData = mwHKVal := by decide +kernel
private theorem mwL0_read_eq : portfolioLayout.readSlotBytes mwPflData 0 = mwL0Val := by decide +kernel
private theorem mwL1_read_eq : portfolioLayout.readSlotBytes mwPflData 1 = mwL1Val := by decide +kernel
private theorem mwLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j →
    portfolioLayout.readSlotBytes mwPflData j = zeroLeg := by decide +kernel
private theorem mwKZ_read_eq : ∀ j : Nat, j < 8 →
    portfolioLayout.readSlotBytes mwKpData j = zeroLeg := by decide +kernel
private theorem mwKp_magic : byteArrayReadU32 mwKpData 0 = MAGIC_PORTFOLIO := by decide +kernel

/-- End-to-end generalized Mode 1 non-vacuity witness: a concrete 2-market, 2-leg cross-margined
portfolio (`activeLegCount = 2`, `equity = 170 < 200 = totalMm`) with genuinely nonzero free capital
(`10`), target locked margin (`10`), pending PnL (`50`), liquidation fee bps (`100`, charged fee `0`
on the zero mark), and a losing target leg (`entryK = 20000 ≠ kSideOf = 10000`), satisfying every
`MultiLegMode1GeneralConditions` field and `DexBucketsConserved`, on which compiled
`Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed: the target leg on market 1 is
cleared (`activeLegCount` drops from `2` to `1`, `totalMm` and the target `rawBasis` strictly drop),
the sibling leg on the trailing market 2 is untouched, the keeper holds the taken-over long leg,
and the DEX buckets stay conserved. -/
theorem multiLeg_mode1_nonzero_witness :
    Nonempty (MultiLegMode1GeneralConditions ACC_MEM_LO mwSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := mwSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok mwSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      DexBucketsConserved (Dex.read clk (b.dataPtr 0)) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = POS_SCALE ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).side = SIDE_LONG ∧
      (PortfolioHeader.read clk (b.dataPtr 2)).capital = 10 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).lockedMm = 10 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).posPnl = 50 ∧
      (Market.read clk (b.dataPtr 1)).liqFeeBps = 100 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).entryK ≠
        TypedGeneralLiveness.kSideOf (Leg.read clk (legPtrAt (b.dataPtr 2) 0))
          (Market.read clk (b.dataPtr 1)) := by
  let S := mwSetup
  let b := S.slots
  let C := mkTwoLegMode1Core S rfl rfl (D := mwDVal) (M0 := mwMVal 1) (M1 := mwMVal 2)
    (H := mwHVal) (HK := mwHKVal) (L0 := mwL0Val) (L1 := mwL1Val)
    (dexAcct := mwDexAcct) (m0Acct := mwM0Acct) (pflAcct := mwPflAcct)
    (kpAcct := mwKpAcct) (m1Acct := mwM1Acct)
    rfl rfl rfl rfl rfl rfl
    (fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 5 | 7 => rfl
      | 4 | 6 | 8 | 9 => exact absurd hj (by decide))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨mwDex_size, mwMkt_size 1, mwPfl_size, mwKp_size, mwMkt_size 2⟩
    mwDex_read_eq mwM0_read_eq mwM1_read_eq mwH_read_eq mwHK_read_eq
    mwL0_read_eq mwL1_read_eq mwLZ_read_eq mwKZ_read_eq
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, mwKp_magic⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, by decide, by decide, by decide, rfl⟩
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩
    ⟨by decide, rfl, rfl, by decide, rfl,
      by unfold TypedGeneralLiveness.kSideOf
         decide,
      by decide, by decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold SyncFits effNat newMarginNat marginAdlFloorNat
         decide⟩
  let hCond : MultiLegMode1GeneralConditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7
    ko := b.slotPtr 8, ix := ixSlice b, pid := b.progIdPtr, sIn := C.clk, nAcc := 10
    trailStart := b.slotPtr 9, D := mwDVal, M := mwMVal 1, H := mwHVal, L := mwL0Val
    HK := mwHKVal, LK := zeroLeg, i := 0, k := 0, slot := mwSlot
    unpack := C.unpack, num := C.num, nine := by decide, mode := C.mode, qty := C.qty
    checks := C.checks, marketDex := C.marketDex, victimDex := C.victimDex
    vaultMint := C.vaultMint, distinct := C.distinct, statusRead := C.statusRead
    clock := C.clock, oracle := C.oracle, scan := C.scan, marketKey := C.marketKey
    frame := C.qf, idx := by decide, kidx := by decide, reads := C.ctx, kreads := C.kctx
    room := ⟨C.spClk.symm ▸ by decide, C.spClk.symm ▸ by decide⟩
    guards := C.guards, pubkeys := C.pubkeys, nonzero := C.nonzero, keyValid := C.keyValid
    keyDisj := C.keyDisj, mktHdr := C.mktHdr, mktHdrValid := C.mktHdrValid
    activeMarket := rfl, magic := rfl, fresh := by decide, activeLeg := by decide
    openLeg := Or.inl rfl, risk := by decide, liveOi := by decide
    lossLePos := by
      unfold legLossNat TypedGeneralLiveness.kSideOf
      decide
    posLeTot := by decide
    totWinPool := by
      unfold winGain TypedGeneralLiveness.kSideOf
      decide
    totLossPool := by
      unfold legLossNat TypedGeneralLiveness.kSideOf
      decide
    posWinFit := by
      unfold winGain TypedGeneralLiveness.kSideOf
      decide
    posMidRes := by
      unfold coverPosMid coverLossU legLossNat winGain TypedGeneralLiveness.kSideOf minU
      decide
    capFit := by
      unfold coverPosMid coverLossU legLossNat winGain TypedGeneralLiveness.kSideOf minU
      decide
    dCapFit := by
      unfold coverPosMid coverLossU legLossNat winGain TypedGeneralLiveness.kSideOf minU
      decide
    cachedPos := by decide, lockLe := by decide, feeBpsLe := by decide
    availFit := by
      unfold coverH1 coverL1 coverPosMid coverLossU legLossNat winGain
        TypedGeneralLiveness.kSideOf minU lockRebal newMarginNat effNat marginAdlFloorNat
      decide
    postBreach := by
      unfold coverH1 coverL1 coverPosMid coverLossU legLossNat winGain
        TypedGeneralLiveness.kSideOf minU lockRebal newMarginNat effNat marginAdlFloorNat
      decide
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    mmFresh := by
      unfold newMarginNat effNat marginAdlFloorNat
      decide
    coherent := C.coherent, equityBreach := C.equityBreach
    multiLeg := by
      have hcnt : activeLegCount C.clk (b.dataPtr 2) = 2 := C.cnt
      change 2 ≤ activeLegCount C.clk (b.dataPtr 2)
      omega
    count := by decide, mm := by decide, im := by decide, siblings := C.siblings
    feeLive := fun u fee cw hfee => by
      have hfeeNat0 : coverFeeNat mwHVal mwL0Val (mwMVal 1) = 0 := by
        unfold coverFeeNat coverMaxFeeNat coverNotionalNat effNat ceilMulDiv floorMulDiv
        decide
      have hfee0 : fee = 0 := by
        apply UInt64.toNat_inj.mp
        rw [hfee, hfeeNat0]
        rfl
      subst hfee0
      have eD : TypedLiqPhases.feeDex (coverD1 mwDVal mwL0Val (mwMVal 1)) 0 =
          coverD1 mwDVal mwL0Val (mwMVal 1) := by decide
      have eH : coverFeeH mwHVal mwL0Val (mwMVal 1) 0 =
          coverH1 mwHVal mwL0Val (mwMVal 1) := by decide
      have eL : coverFeeL mwHVal mwL0Val (mwMVal 1) mwSlot 0 =
          coverL1 mwHVal mwL0Val (mwMVal 1) mwSlot := by decide
      exact ⟨u, rfl, ⟨eD ▸ cw.rd, cw.rm, eH ▸ cw.rh, eL ▸ cw.rl, cw.w⟩, rfl,
        MemBelowSpOr.refl _ _⟩
    kfree := rfl
    kocc := fun _ hj => by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    kmiss := fun j hj => by
      change (Leg.read C.clk (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
        (Leg.read C.clk (legPtrAt (b.dataPtr 7) j)).marketId ≠ (mwMVal 1).marketId
      rw [C.legsK j hj]
      exact Or.inl rfl
    kother := fun j hj _ => C.hkLegs j hj
    kmm := by decide, kim := by decide, kcap := by decide, kcnt := by decide
    kfits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
        coverM1 coverPosMid coverLossU legLossNat winGain minU
      decide
    kback := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
        coverM1 coverPosMid coverLossU legLossNat winGain minU
      decide
    kcover := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
        coverM1 coverPosMid coverLossU legLossNat winGain minU
      decide
    parse := C.parse, ixLen := C.ixLen, opcode := C.opcode }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode1_general_constructive hCond
  obtain ⟨_, _, hCntDrop, fee, hfeeNat, hDexPost, _, _, hMmDrop, _, hRawDrop, hSibs,
    ⟨_, _, _, _, hKeep⟩, _⟩ := hPost
  have hfee0 : fee = 0 := by
    apply UInt64.toNat_inj.mp
    rw [hfeeNat]
    show coverFeeNat mwHVal mwL0Val (mwMVal 1) = (0 : UInt64).toNat
    unfold coverFeeNat coverMaxFeeNat coverNotionalNat effNat ceilMulDiv floorMulDiv
    decide
  have hcDrop : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount C.clk (b.dataPtr 2) := hCntDrop
  have hDexClk : DexBucketsConserved (Dex.read C.clk (b.dataPtr 0)) := by
    rw [C.ctx.rd]
    unfold DexBucketsConserved
    decide
  have hDexPost'' : Dex.read sPost (b.dataPtr 0) =
      TypedLiqPhases.feeDex (coverD1 mwDVal mwL0Val (mwMVal 1)) fee := hDexPost
  have hDexPost' : Dex.read sPost (b.dataPtr 0) =
      TypedLiqPhases.feeDex (coverD1 mwDVal mwL0Val (mwMVal 1)) 0 := by
    rw [hfee0] at hDexPost''
    exact hDexPost''
  have hcPost : activeLegCount sPost (b.dataPtr 2) = 1 := by
    have hcnt : activeLegCount C.clk (b.dataPtr 2) = 2 := C.cnt
    omega
  refine ⟨⟨hCond⟩, C.clk, sPost, C.clock, C.cnt, C.coherent, C.equityBreach, hDexClk, hHandler,
    hDisp, ?_, hcPost, ?_, ?_, hSibs,
    (congrArg Leg.rawBasis hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).2,
    (congrArg Leg.side hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).1,
    congrArg PortfolioHeader.capital C.ctx.rh, congrArg Leg.lockedMm C.ctx.rl,
    congrArg Leg.posPnl C.ctx.rl, congrArg Market.liqFeeBps C.ctx.rm, ?_⟩
  · rw [hDexPost']
    unfold DexBucketsConserved TypedLiqPhases.feeDex coverD1 coverPosMid coverLossU
      legLossNat winGain TypedGeneralLiveness.kSideOf minU
    decide
  · rw [C.ctx.rh]
    exact hMmDrop
  · rw [C.ctx.rl]
    exact hRawDrop
  · rw [C.ctx.rl, C.ctx.rm]
    decide

end TwoLegWitness

end Percolator.Verify.TypedLiqMultiLegCover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegCover."
