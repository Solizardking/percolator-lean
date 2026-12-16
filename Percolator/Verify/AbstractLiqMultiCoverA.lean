import Percolator.Verify.AbstractLiqMultiMode1F
import Percolator.Verify.AbstractReduceOnlySpread
import Percolator.Verify.AbstractReduceOnlyCoreHelpers
import Percolator.Verify.AbstractWindDownLosingLeg
/-
  Percolator.Verify.AbstractLiqMultiCoverA
  Closes Issue #103 (Part 3): generalized multi-leg Mode 1 keeper-takeover liquidation with no
  simplifying assumptions on capital, locked margin, pending PnL, liquidation fee bps, or entry K,
  the unified Mode 0 / Mode 1 cover theorem for every coherent portfolio under maintenance, and a
  concrete two-leg witness with all of those quantities genuinely nonzero.
-/
namespace Percolator.Verify.AbstractLiqMultiCoverA
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness AbstractKernelInvPfl
  AbstractLiqMultiExistsA AbstractLiqMultiExistsC AbstractReduceOnlySpread AbstractReduceOnlyCoreHelpers
/-! ### 1. Pure Margin Arithmetic: A Breach Always Has A Live Open Leg -/
private theorem list_sum_eq_zero : ∀ l : List Nat, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | a :: t, h => by simp [h a (by simp), list_sum_eq_zero t fun x hx => h x (by simp [hx])]
/-- Pigeonhole: under exact coherence, a maintenance breach (`portfolioEquityNat <
portfolioMmNat`) forces some leg slot `i < 8` to be an active open leg with positive cached
maintenance margin and positive raw basis, for arbitrary capital, locked margin, and pending PnL. -/
theorem exists_open_leg_of_breach {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat := by
  obtain ⟨i, hi, hpos⟩ : ∃ i : UInt64, i.toNat < 8 ∧ 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
    refine Classical.byContradiction fun hnone => ?_
    have hz : sumCachedMm s p = 0 := list_sum_eq_zero _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hp =>
        hnone ⟨UInt64.ofNat j, Specs.ofNat_lt8 (List.mem_range.mp hj), hp⟩)
    unfold portfolioMmNat at hbreach
    rw [coh.mmExact, hz] at hbreach
    omega
  have hopen := legIsOpen_of_pos_cachedMm coh hi hpos
  exact ⟨i, hi, hopen, hpos, ((legIsOpen_iff_parts _).mp hopen).2.2⟩
/-- Corollary: any coherent portfolio under maintenance has at least one active open leg. -/
theorem activeLegCount_pos_of_breach {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) : 1 ≤ activeLegCount s p :=
  let ⟨_, hi, hopen, _⟩ := exists_open_leg_of_breach coh hbreach
  activeLegCount_pos_of_open hi hopen
/-- Every active leg is fully locked unless shared free capital is exhausted. -/
def PortfolioSynced (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).capital = 0 ∨
    ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
      (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm
private theorem list_map_sum_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: t, h => Nat.add_le_add (h a (by simp)) (list_map_sum_le f g t fun x hx => h x (by simp [hx]))
/-- A synced coherent portfolio breach has an eligible open target leg. -/
theorem exists_eligible_leg_of_synced_breach {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) (hsync : PortfolioSynced s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  obtain hcap | hlocks := hsync
  · obtain ⟨i, hi, hopen, -, helt⟩ := portfolio_breach_implies_underwater_leg coh hcap hbreach
    exact ⟨i, hi, hopen, helt⟩
  · have hsum : sumCachedMm s p ≤ sumLockedMm s p := by
      refine list_map_sum_le _ _ (List.range 8) fun j hj => ?_
      have hi := Specs.ofNat_lt8 (List.mem_range.mp hj)
      by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
      · rw [(coh.inactiveZero _ hi (Or.inl ha)).2.1]
        exact Nat.zero_le _
      · exact UInt64.le_iff_toNat_le.mp (hlocks _ hi ha)
    unfold portfolioEquityNat portfolioMmNat at hbreach
    rw [coh.mmExact, coh.lockExact] at hbreach
    change _ + sumLockedMm s p + _ < _ at hbreach
    omega
/-- The exact rebalance used by the compiled sync kernel fills the lock or drains free capital. -/
theorem lockRebal_rebalance_bound (oldLock newMm cap tlm : UInt64) :
    (lockRebal oldLock newMm cap tlm).1 = newMm ∨ (lockRebal oldLock newMm cap tlm).2.1 = 0 := by
  unfold lockRebal minU
  split
  · exact Or.inl rfl
  · split
    · split
      · rw [ite_eq_left (by u64_arith)]
        exact Or.inl (by u64_arith)
      · by_cases hcap : 0 < cap
        · rw [ite_eq_left hcap]
          exact Or.inr (by simp)
        · rw [ite_eq_right hcap]
          exact Or.inr (by u64_arith)
    · exact Or.inl (by u64_arith)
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
  unfold minU
  split
  · rfl
  · u64_arith
theorem coverStep_of_sp_eq_left {a b c : SvmState} {k : Nat} (h : b.stackSp = a.stackSp) (st : StackStep b c k) :
    StackStep a c k := ⟨h ▸ st.1, h ▸ st.2⟩
/-- Realized-pool payout branch of `realizeWinnerPnl` on an active market (`rPool ≥ totPnl ≥ pp > 0`),
returning `0` with the payout moved from the realized pool into portfolio capital. -/
theorem realize_paid_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (pp : UInt64)
    (hSt : M.status = STATUS_ACTIVE) (hTotLe : M.totalPosPnl.toNat ≤ M.realizedPool.toNat)
    (hPpTot : pp.toNat ≤ M.totalPosPnl.toNat) (hPpPool : pp.toNat ≤ M.realizedPool.toNat)
    (hPpRes : pp.toNat ≤ D.totalResidual.toNat) (hCapFit : H.capital.toNat + pp.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + pp.toNat < 2 ^ 64) :
    ∃ t, Core.Kernels.realizeWinnerPnl d m p pp s = .ok 0 t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p i)
        { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
        { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
        { H with capital := H.capital + pp } L := by
  by_cases hpz : pp = 0
  · subst hpz
    exact ⟨s, rfl, rfl, by simpa using c⟩
  · obtain ⟨r1, s1, h1, sp1, c1⟩ := ctx_mkt_sub f c Market.realizedPoolOff (by decide) (by decide)
      pp (fun _ => rfl) hPpPool fun _ _ hk =>
      let ⟨rd, _, _, _, w⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm hk
      ⟨c.rm ▸ rd, w⟩
    obtain ⟨r2, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
      (off := Dex.totalResidualOff) (delta := pp) (s := s1) (by rwa [← c1.rd] at hPpRes)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
    have c2 := c1.wD f (by decide) (by decide) (c1.rd ▸ rd2) w2
    have sp2 : s2.stackSp = s1.stackSp := ((subU64At_ok_iff ..).mp h2).2.2.2 ▸ rfl
    obtain ⟨r3, s3, h3, sp3, c3⟩ := ctx_add_PortfolioHeader_capital f c2 pp hCapFit
    obtain ⟨r4, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalCapitalOff)
      (delta := pp) (s := s3) (c3.rd ▸ hDCapFit : (Dex.read s3 d).totalCapital.toNat + pp.toNat < 2 ^ 64)
    obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd h4
    have c4 := c3.wD f (by decide) (by decide) (c3.rd ▸ rd4) w4
    have sp4 : s4.stackSp = s3.stackSp := ((addU64AtErr_ok_iff ..).mp h4).2.2.2 ▸ rfl
    obtain ⟨r5, s5, h5, sp5, c5⟩ := ctx_mkt_sub f c4 Market.totalPosPnlOff (by decide) (by decide)
      pp (fld := Market.totalPosPnl) (fun _ => rfl) hPpTot fun _ _ hk =>
      let ⟨rd, _, _, _, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
      ⟨c4.rm ▸ rd, w⟩
    have hTotPos : (0 : UInt64) < M.totalPosPnl := UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero fun h => hpz (UInt64.toNat_inj.mp h)) hPpTot)
    refine ⟨s5, ?_, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩
    unfold Core.Kernels.realizeWinnerPnl
    rw [ite_eq_right (by simpa using hpz)]
    refine bind_step (fieldRun Market.realizedPool c.rm) (bind_step (fieldRun Market.totalPosPnl c.rm)
      (bind_step (fieldRun Market.status c.rm) ?_))
    rw [ite_eq_right (by simp [hSt]), ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt]
      exact ⟨UInt64.le_iff_toNat_le.mpr hTotLe, hTotPos⟩)]
    exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 rfl))))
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
    (curSlot kS pp : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (hSt : M.status = STATUS_ACTIVE) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hF : SyncFits L M H) (hTotLe : M.totalPosPnl.toNat ≤ M.realizedPool.toNat)
    (hPpTot : pp.toNat ≤ M.totalPosPnl.toNat) (hPpPool : pp.toNat ≤ M.realizedPool.toNat)
    (hPpRes : pp.toNat ≤ D.totalResidual.toNat)
    (hCapFit : H.capital.toNat + pp.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hDCapFit : D.totalCapital.toNat + pp.toNat < 2 ^ 64) :
    ∃ (t : SvmState) (nM nI : UInt64), coverFinK d m p i curSlot kS pp s = .ok 0 t ∧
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
  obtain ⟨s2, hR, sp2, c2⟩ := realize_paid_exists f c1 pp hSt hTotLe hPpTot hPpPool hPpRes (by omega) hDCapFit
  obtain ⟨s3, hP, sp3, c3⟩ := ctx_set_Leg_posPnl f c2 0
  have hF3 : SyncFits { L with entryK := kS, posPnl := (0 : UInt64) }
      { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hF
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, ?_⟩
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨t, nM, nI, hSync, stSync, hnM, hnI, cFin, hLF⟩ :=
    syncLegMargins_act_exists pf hi curSlot c3 (room.of_sp_eq ((sp3.trans sp2).trans sp1)) hs hr hF3
  exact ⟨t, nM, nI, bind_step hE (bind_step hR (bind_step hP (bind_step hSync rfl))), hnM, hnI, cFin,
    coverStep_of_sp_eq_left ((sp3.trans sp2).trans sp1) stSync, hLF⟩
end Percolator.Verify.AbstractLiqMultiCoverA
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverA."
