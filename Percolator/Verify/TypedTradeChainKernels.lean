import Percolator.Verify.TypedTradeChainHelpers
import LeanSVM.Verify.Hygiene

/-!
Kernel-level constructive lemmas for `creditLegRaw`, `debitLegRaw`, flat/deferred-winner
`settleAndRefreshLeg`, and the shared 6-account `handleTrade` stack-staging prefix.
-/

namespace Percolator.Verify.TypedTradeChainKernels

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedTradeChainHelpers

/-- Deferred-payout execution of `realizeWinnerPnl` when `realizedPool = 0`, `maxFrontBps = 0`,
and `totalPosPnl > 0`: returns `pp` unchanged without mutating state. -/
theorem realizeWinnerPnl_deferred_zero_pool {d m p : Ptr} {s : SvmState} {M : Market}
    (hM : Market.read s m = M) (active : M.status = STATUS_ACTIVE)
    (zPool : M.realizedPool = 0) (zFront : M.maxFrontBps = 0)
    (totPos : 0 < M.totalPosPnl.toNat) (pp : UInt64) :
    realizeWinnerPnl d m p pp s = .ok pp s := by
  by_cases hp : pp = 0
  · subst hp
    rfl
  unfold realizeWinnerPnl
  rw [ite_eq_right (by simpa using hp)]
  refine bind_step (fieldRun Market.realizedPool hM) (bind_step (fieldRun Market.totalPosPnl hM)
    (bind_step (fieldRun Market.status hM) ?_))
  rw [ite_eq_right (by simp [active])]
  have hNotGe : ¬ (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true := by
    simp only [zPool, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
      UInt64.toNat_zero]
    omega
  rw [ite_eq_right hNotGe]
  refine bind_step (fieldRun Market.maxFrontBps hM) ?_
  rw [ite_eq_right (by simp [zFront])]
  rfl

/-- `syncLegMargins` on a flat leg (`side = SIDE_FLAT`, `rawBasis = 0`): zeros cached margins
and releases any existing `L.lockedMm` back into `H.capital`. -/
theorem syncLegMargins_flat_release_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (flat : L.side = SIDE_FLAT) (zRaw : L.rawBasis = 0)
    (hLockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCapFit : H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) :
    let baseMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    let baseIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    ∃ t, syncLegMargins m p i curSlot s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p i) D M
        { H with totalMm := baseMm, totalIm := baseIm,
                 capital := H.capital + L.lockedMm,
                 totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0,
                 lockedMm := 0 } := by
  have f := pf.leg hi
  let baseMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
  let baseIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
  have hAct : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = false := by simp [flat]
  have hNotAct : ¬ (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by simp [hAct]
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_PortfolioHeader_totalMm f c baseMm
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_PortfolioHeader_totalIm f c1 baseIm
  obtain ⟨s3, h3, sp3, c3⟩ := ctx_set_Leg_cachedMm f c2 0
  obtain ⟨s4, h4, sp4, c4⟩ := ctx_set_Leg_cachedIm f c3 0
  obtain ⟨s5, h5, sp5, c5⟩ := ctx_set_Leg_lastRefreshSlot f c4 curSlot
  obtain ⟨s6, h6, sp6, c6⟩ := ctx_set_Leg_bankruptMark f c5 0
  let po : UInt8 := if (M.lastOracleSlot == curSlot) = true then 1 else 0
  obtain ⟨s7, h7, sp7, c7⟩ := ctx_set_Leg_postOracle f c6 po
  have hSp7 : s7.stackSp = s.stackSp :=
    sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))))
  by_cases hPos : L.lockedMm > 0
  · obtain ⟨s8, h8, sp8, c8⟩ := ctx_set_Leg_lockedMm f c7 0
    obtain ⟨_, s9, h9, sp9, c9⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c8 L.lockedMm hLockLe
    obtain ⟨_, t, h10, sp10, ct⟩ := ctx_add_PortfolioHeader_capital f c9 L.lockedMm hCapFit
    refine ⟨t, ?_, sp10.trans (sp9.trans (sp8.trans hSp7)), ct⟩
    unfold syncLegMargins activeEffQty computeMarginWithAdlFloor
    refine bind_step (fieldRun Leg.cachedMm c.rl) (bind_step (fieldRun Leg.cachedIm c.rl)
      (bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl) ?_)))
    refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
      Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort (congrArg Market.oiLong c.rm)
      (congrArg Market.oiShort c.rm)) ?_
    refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
      Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort
      (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
    rw [ite_eq_right hNotAct]
    refine bind_step rfl (bind_step (fieldRun Market.markPrice c.rm) (bind_step (fieldRun Market.minMm c.rm)
      (bind_step (fieldRun Market.mmBps c.rm) ?_)))
    rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
    refine bind_step rfl (bind_step (fieldRun Market.imBps c.rm) ?_)
    rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
    refine bind_step rfl (bind_step (fieldRun PortfolioHeader.totalMm c.rh)
      (bind_step (fieldRun PortfolioHeader.totalIm c.rh) ?_))
    have hF0 : (false && decide ((0 : UInt64) < M.minMm)) = false := rfl
    simp only [hAct, hF0, Bool.false_eq_true, ↓reduceIte]
    have hMm0 : baseMm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
      rw [UInt64.toNat_zero]
      have := UInt64.toNat_lt baseMm
      omega
    have hIm0 : baseIm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
      rw [UInt64.toNat_zero]
      have := UInt64.toNat_lt baseIm
      omega
    refine bind_step (checkedAdd64_succeeds baseMm 0 s hMm0)
      (bind_step (checkedAdd64_succeeds baseIm 0 s hIm0) ?_)
    simp only [UInt64.add_zero]
    refine bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 ?_)))))
    refine bind_step (fieldRun Market.lastOracleSlot c6.rm) (bind_step h7 ?_)
    refine bind_step (fieldRun Leg.lockedMm c7.rl) ?_
    rw [ite_eq_left hPos]
    simp only [UInt64.sub_zero]
    exact bind_step h8 (bind_step h9 (bind_step h10 rfl))
  · have hZ : L.lockedMm = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < L.lockedMm.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      rw [UInt64.toNat_zero]
      omega)
    refine ⟨s7, ?_, hSp7, ?_⟩
    · unfold syncLegMargins activeEffQty computeMarginWithAdlFloor
      refine bind_step (fieldRun Leg.cachedMm c.rl) (bind_step (fieldRun Leg.cachedIm c.rl)
        (bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl) ?_)))
      refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
        Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort (congrArg Market.oiLong c.rm)
        (congrArg Market.oiShort c.rm)) ?_
      refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
        Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort
        (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
      rw [ite_eq_right hNotAct]
      refine bind_step rfl (bind_step (fieldRun Market.markPrice c.rm) (bind_step (fieldRun Market.minMm c.rm)
        (bind_step (fieldRun Market.mmBps c.rm) ?_)))
      rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
      refine bind_step rfl (bind_step (fieldRun Market.imBps c.rm) ?_)
      rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
      refine bind_step rfl (bind_step (fieldRun PortfolioHeader.totalMm c.rh)
        (bind_step (fieldRun PortfolioHeader.totalIm c.rh) ?_))
      have hF0 : (false && decide ((0 : UInt64) < M.minMm)) = false := rfl
      simp only [hAct, hF0, Bool.false_eq_true, ↓reduceIte]
      have hMm0 : baseMm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
        rw [UInt64.toNat_zero]
        have := UInt64.toNat_lt baseMm
        omega
      have hIm0 : baseIm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
        rw [UInt64.toNat_zero]
        have := UInt64.toNat_lt baseIm
        omega
      refine bind_step (checkedAdd64_succeeds baseMm 0 s hMm0)
        (bind_step (checkedAdd64_succeeds baseIm 0 s hIm0) ?_)
      simp only [UInt64.add_zero]
      refine bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 ?_)))))
      refine bind_step (fieldRun Market.lastOracleSlot c6.rm) (bind_step h7 ?_)
      refine bind_step (fieldRun Leg.lockedMm c7.rl) ?_
      simp only [hZ, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte]
      rfl
    · have hLz : { L with
          cachedMm := 0
          cachedIm := 0
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := po
          lockedMm := 0 } =
        { L with
          cachedMm := 0
          cachedIm := 0
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := po } := by
        cases L
        simp_all
      simpa only [hZ, UInt64.add_zero, UInt64.sub_zero, hLz, baseMm, baseIm, po] using c7

/-- `settleAndRefreshLeg` on a newly allocated flat slot 0 (`posPnl = 0`, zero margins/lock). -/
theorem settleAndRefreshLeg_flat0_exists {d m p : Ptr} (pf : PFrame d m p) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (flat : L.side = SIDE_FLAT) (zRaw : L.rawBasis = 0) (zPnl : L.posPnl = 0)
    (zMm : L.cachedMm = 0) (zIm : L.cachedIm = 0) (zLock : L.lockedMm = 0) :
    ∃ t, settleAndRefreshLeg d m p 0 curSlot false s = .ok 0 t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p 0) D M H
        { L with
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨s1, hP, sp1, c1⟩ := ctx_set_Leg_posPnl f c 0
  have hLp : { L with posPnl := 0 } = L := by
    cases L
    simp_all
  rw [hLp] at c1
  have hCap0 : H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 := by
    rw [zLock, UInt64.toNat_zero, Nat.add_zero]
    exact H.capital.toNat_lt
  obtain ⟨t, hSync, sp2, ct⟩ := syncLegMargins_flat_release_exists pf (by decide) curSlot c1
    flat zRaw (by simp [zLock]) hCap0
  have hH : { H with
      totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
      totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
      capital := H.capital + L.lockedMm
      totalLockedMm := H.totalLockedMm - L.lockedMm } = H := by
    cases H
    simp [zMm, zIm, zLock]
  have hL : { L with
      cachedMm := 0
      cachedIm := 0
      lastRefreshSlot := curSlot
      bankruptMark := 0
      postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := 0 } =
      { L with
        lastRefreshSlot := curSlot
        bankruptMark := 0
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
    cases L
    simp_all
  rw [hH, hL] at ct
  refine ⟨t, ?_, sp2.trans sp1, ct⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_right (by simp [flat]), zPnl]
  exact bind_step rfl (bind_step hP (bind_step hSync rfl))

#print axioms realizeWinnerPnl_deferred_zero_pool
#print axioms syncLegMargins_flat_release_exists
#print axioms settleAndRefreshLeg_flat0_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeChainKernels."

end Percolator.Verify.TypedTradeChainKernels
