import Percolator.Verify.AbstractLiveRefresh
import Percolator.Verify.AbstractExactCoreSpecSettleWin
import LeanSVM.Verify.Hygiene

/-!
Non-deferred live-market `realizeWinnerPnl` on any funded `STATUS_ACTIVE` market:
proves `realizeWinnerPnl` takes a full-payout branch (`Payout.pool` or `Payout.fronted`),
returning `0` and adding exact `pp` into `PortfolioHeader.capital`.
-/

namespace Percolator.Verify.AbstractLiveWinnerRealize

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.AbstractLiveRefresh
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- Market has enough realized pool or authorized insurance fronting to pay all pending PnL. -/
def PoolOrFrontFunded (M : Market) : Prop :=
  M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨
  (0 < M.maxFrontBps.toNat ∧ M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (frontAvail M).toNat)

/-- Unified post-realization `Dex` record for both pool-paid and fronted full payouts. -/
def realizeD (D : Dex) (M : Market) (pp : UInt64) : Dex :=
  let fromR := minU pp M.realizedPool
  let fromIns := pp - fromR
  { D with totalResidual := D.totalResidual - fromR,
           totalInsurance := D.totalInsurance - fromIns,
           totalCapital := D.totalCapital + pp }

/-- Unified post-realization `Market` record for both pool-paid and fronted full payouts. -/
def realizeM (M : Market) (pp : UInt64) : Market :=
  let fromR := minU pp M.realizedPool
  let fromIns := pp - fromR
  { M with realizedPool := M.realizedPool - fromR,
           insurance := M.insurance - fromIns,
           insFronted := M.insFronted + fromIns,
           cumFronted := M.cumFronted + fromIns,
           totalPosPnl := M.totalPosPnl - pp }

/-- Unified post-realization `PortfolioHeader` record: full `pp` is added to `capital`. -/
def realizeH (H : PortfolioHeader) (pp : UInt64) : PortfolioHeader :=
  { H with capital := H.capital + pp }

private theorem winGo_of_funded {D : Dex} {M : Market} {H : PortfolioHeader} {pp : UInt64}
    (zero : pp ≠ 0) (active : M.status = STATUS_ACTIVE) (funded : PoolOrFrontFunded M)
    (fits : PayoutFits D M H pp) : AbstractExactCoreSpecSettleRelModel.winGo M pp = true := by
  have hPos : 0 < pp.toNat := Nat.pos_of_ne_zero fun h => zero (UInt64.toNat_inj.mp h)
  have hTot := fits.posTot
  have hAvail : AbstractExactCoreSpecSettleRelModel.availOf M = frontAvail M := rfl
  have hAdd := u64_add_toNat_noWrap fits.available
  simp only [AbstractExactCoreSpecSettleRelModel.winGo, decide_eq_true_eq, hAvail, ge_iff_le, gt_iff_lt,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, hAdd, UInt64.toNat_zero,
    UInt16.toNat_zero]
  refine ⟨zero, active, by omega, funded.imp id fun h => ⟨h.1, h.2, hTot⟩⟩

/-- Non-deferred `realizeWinnerPnl` on any funded `STATUS_ACTIVE` market: returns `0` and
transfers exact `pp` into `PortfolioHeader.capital`. -/
theorem realizeWinnerPnl_funded_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (active : M.status = STATUS_ACTIVE) (funded : PoolOrFrontFunded M)
    (fits : PayoutFits D M H pp) :
    ∃ t, realizeWinnerPnl d m p pp s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) (realizeD D M pp) (realizeM M pp) (realizeH H pp) L := by
  by_cases zero : pp = 0
  · subst zero
    refine ⟨s, rfl, ?_⟩
    have hMin : minU 0 M.realizedPool = 0 := UInt64.toNat_inj.mp (by simp [minU_toNat])
    cases D
    cases M
    cases H
    simpa [realizeD, realizeM, realizeH, hMin] using c
  obtain ⟨r, t, -, -, -, run, -, -⟩ := winner_exists f c room pp active fits
  obtain ⟨hr, ct, -⟩ := AbstractExactCoreSpecSettleWin.winner_exact f pp c room run
  have go := winGo_of_funded zero active funded fits
  simp only [AbstractExactCoreSpecSettleRelModel.winRet, AbstractExactCoreSpecSettleRelModel.winD,
    AbstractExactCoreSpecSettleRelModel.winM, AbstractExactCoreSpecSettleRelModel.winH, go, ↓reduceIte] at hr ct
  exact ⟨t, hr ▸ run, ct⟩

theorem free_of_side_ne {s : SvmState} {p i : Ptr}
    (side : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT) : freeLegIfEmpty p i s = .ok () s := by
  have hE : ¬ (s.readU8 (legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.lockedMmOff) == 0) = true := by
    simp [show s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT from side]
  by_cases hA : (s.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals
    obtain ⟨_, t, run, rfl⟩ : ExecAuto.ExecOk (freeLegIfEmpty p i) s (fun _ t => t = s) := by
      svm_fwd
    exact run

/-- Shared Op 10 (`RefreshLeg`, `optFlag = 0`) chain skeleton on a `STATUS_ACTIVE` market: any kernel-level
settle-then-free run from the clock-sampled state lifts to `Core.dispatch` and its `commitTx` epilogue. -/
theorem op10_refresh_of_kernel (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE) {i : UInt64} (idxLt : i.toNat < 8)
    (first : ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes m.data).marketId)
    (target : (portfolioLayout.readSlotBytes f.data i.toNat).active ≠ 0 ∧
      (portfolioLayout.readSlotBytes f.data i.toNat).marketId = (Market.readBytes m.data).marketId ∧
      (portfolioLayout.readSlotBytes f.data i.toNat).market = mktKey)
    {Q : ChainAcct → ChainAcct → ChainAcct → Prop}
    (kernel : ∀ {dp mp pp : Ptr} {s0 : SvmState}, PFrame dp mp pp →
      Ctx s0 s0 dp mp pp (legPtrAt pp i) (Dex.readBytes d.data) (Market.readBytes m.data)
        (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data i.toNat) →
      StackRoom s0 80 → ∃ s3 t, settleAndRefreshLeg dp mp pp i c.slot false s0 = .ok 0 s3 ∧
        freeLegIfEmpty pp i s3 = .ok () t ∧ MemStackOr s0 t (Op17Wall dp mp pp (legPtrAt pp i)) ∧
        ∀ d' m' f' : ChainAcct, Dex.readBytes d'.data = Dex.read t dp →
          Market.readBytes m'.data = Market.read t mp →
          PortfolioHeader.readBytes f'.data = PortfolioHeader.read t pp →
          portfolioLayout.readSlotBytes f'.data i.toNat = Leg.read t (legPtrAt pp i) →
          (∀ j < 8, j ≠ i.toNat →
            portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) → Q d' m' f') :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Q d' m' f') ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨s3, t, settle, free, wall, post⟩ := kernel pf c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard (by simp [active])) (bind_step clock ?_)))
    refine scan _ _ ?_
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step settle free)
  exact ⟨t, (route_serialized bounds (by decide)).trans run, epi clk t clockFrame wall post⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerRealize."

end Percolator.Verify.AbstractLiveWinnerRealize
