import Percolator.Verify.TypedLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Non-deferred Op 10 (`RefreshLeg`) winner realization for a flat winner leg
(`side = SIDE_FLAT`, `rawBasis = 0`, `posPnl > 0`) on a funded `STATUS_ACTIVE` market.
-/

namespace Percolator.Verify.TypedLiveWinnerFlat

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

private theorem syncLegMargins_flat_zero_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (flat : L.side = SIDE_FLAT) (zRaw : L.rawBasis = 0)
    (zMm : L.cachedMm = 0) (zIm : L.cachedIm = 0) (zLock : L.lockedMm = 0) :
    ∃ t, syncLegMargins m p i curSlot s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D M H
        { L with lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
  have f := pf.leg hi
  have hAct : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = false := by simp [flat]
  have hNotAct : ¬ (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by simp [hAct]
  have hBaseMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) = H.totalMm := by
    simp [zMm]
  have hBaseIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) = H.totalIm := by
    simp [zIm]
  obtain ⟨s1, h1, -, c1⟩ := ctx_set_PortfolioHeader_totalMm f c H.totalMm
  obtain ⟨s2, h2, -, c2⟩ := ctx_set_PortfolioHeader_totalIm f c1 H.totalIm
  obtain ⟨s3, h3, -, c3⟩ := ctx_set_Leg_cachedMm f c2 0
  obtain ⟨s4, h4, -, c4⟩ := ctx_set_Leg_cachedIm f c3 0
  obtain ⟨s5, h5, -, c5⟩ := ctx_set_Leg_lastRefreshSlot f c4 curSlot
  obtain ⟨s6, h6, -, c6⟩ := ctx_set_Leg_bankruptMark f c5 0
  let po : UInt8 := if (M.lastOracleSlot == curSlot) = true then 1 else 0
  obtain ⟨s7, h7, -, c7⟩ := ctx_set_Leg_postOracle f c6 po
  have hH1 : { H with totalMm := H.totalMm } = H := rfl
  have hH2 : { H with totalIm := H.totalIm } = H := rfl
  have hL3 : { L with cachedMm := 0 } = L := by
    cases L
    simp_all
  have hL4 : { L with cachedIm := 0 } = L := by
    cases L
    simp_all
  rw [hH1] at c1 c2 c3 c4 c5 c6 c7
  rw [hH2] at c2 c3 c4 c5 c6 c7
  rw [hL3] at c3 c4 c5 c6 c7
  rw [hL4] at c4 c5 c6 c7
  refine ⟨s7, ?_, c7⟩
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
  simp only [hAct, hF0, Bool.false_eq_true, ↓reduceIte, hBaseMm, hBaseIm]
  have hMmLt : H.totalMm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero]
    have := UInt64.toNat_lt H.totalMm
    omega
  have hImLt : H.totalIm.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero]
    have := UInt64.toNat_lt H.totalIm
    omega
  refine bind_step (checkedAdd64_succeeds H.totalMm 0 s hMmLt)
    (bind_step (checkedAdd64_succeeds H.totalIm 0 s hImLt) ?_)
  simp only [UInt64.add_zero]
  refine bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 ?_)))))
  refine bind_step (fieldRun Market.lastOracleSlot c6.rm) (bind_step h7 ?_)
  refine bind_step (fieldRun Leg.lockedMm c7.rl) ?_
  simp only [zLock, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte]
  rfl

private theorem settle_and_free_flat_winner_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c0 : Ctx s0 s0 d m p (legPtrAt p i) D M H L) (room : StackRoom s0 80)
    (active : M.status = STATUS_ACTIVE) (actL : L.active ≠ 0) (flat : L.side = SIDE_FLAT)
    (zRaw : L.rawBasis = 0) (zMm : L.cachedMm = 0) (zIm : L.cachedIm = 0) (zLock : L.lockedMm = 0)
    (funded : PoolOrFrontFunded M) (fits : PayoutFits D M H L.posPnl) :
    ∃ s3 t, settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 s3 ∧
      freeLegIfEmpty p i s3 = .ok () t ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) ∧
      Dex.read t d = realizeD D M L.posPnl ∧
      Market.read t m = realizeM M L.posPnl ∧
      PortfolioHeader.read t p = { H with capital := H.capital + L.posPnl } ∧
      Leg.read t (legPtrAt p i) = zeroLeg := by
  obtain ⟨s1, hReal, c1⟩ := realizeWinnerPnl_funded_exists (pf.leg hi) c0 (room.mono (by omega)) L.posPnl
    active funded fits
  obtain ⟨s2, hSetP, -, c2⟩ := ctx_set_Leg_posPnl (pf.leg hi) c1 0
  obtain ⟨s3, hSync, c3⟩ := syncLegMargins_flat_zero_exists pf hi curSlot c2 flat zRaw zMm zIm zLock
  obtain ⟨t, hFree⟩ := op17_freeLeg_total p i s3
  obtain ⟨hFreeW, zF, _, _, hH_f, hD_f, hM_f⟩ := freeLegIfEmpty_spec pf i hi s3 t hFree
  have hZero : Leg.read t (legPtrAt p i) = zeroLeg := by
    apply zF
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [c3.rl]
      exact actL
    · rw [c3.rl]
      exact flat
    · rw [c3.rl]
      exact zRaw
    · rw [c3.rl]
    · rw [c3.rl]
      exact zLock
  have hFreeWall : MemStackOr s3 t (Op17Wall d m p (legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr ((pf.leg hi).vl.inSpan_sub (by decide) hx)))) hFreeW
  have hSettle : settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 s3 := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl)
      (bind_step (fieldRun Leg.posPnl c0.rl) ?_))
    rw [ite_eq_right (by simp [flat])]
    exact bind_step hReal (bind_step hSetP (bind_step hSync rfl))
  refine ⟨s3, t, hSettle, hFree, (op17_wall_of_ctx (pf.leg hi) c3).trans_same hFreeWall,
    hD_f.trans c3.rd, hM_f.trans c3.rm, hH_f.trans c3.rh, hZero⟩

/-- Permissionless Op 10 (`RefreshLeg`) on a flat winner leg holding pending `posPnl`
on a funded `STATUS_ACTIVE` market: pays exact `posPnl` into `PortfolioHeader.capital`
and frees the leg slot to `zeroLeg`. -/
theorem op10_refreshWinner_flat_funded_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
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
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (i : UInt64) (idxLt : i.toNat < 8)
    (first : ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes m.data).marketId)
    (target : let L := portfolioLayout.readSlotBytes f.data i.toNat
      L.active ≠ 0 ∧ L.marketId = (Market.readBytes m.data).marketId ∧ L.market = mktKey ∧
      L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0)
    (funded : PoolOrFrontFunded (Market.readBytes m.data))
    (fits : PayoutFits (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data i.toNat).posPnl) :
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let H := PortfolioHeader.readBytes f.data
    let L := portfolioLayout.readSlotBytes f.data i.toNat
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = realizeD D M L.posPnl ∧
        Market.readBytes m'.data = realizeM M L.posPnl ∧
        PortfolioHeader.readBytes f'.data = { H with capital := H.capital + L.posPnl } ∧
        portfolioLayout.readSlotBytes f'.data i.toNat = zeroLeg ∧
        (∀ j, j < 8 → j ≠ i.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  dsimp only
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨s3, t, hSettle, hFree, hAllWall, hD_t, hM_t, hH_t, hZero⟩ :=
    settle_and_free_flat_winner_exists pf idxLt c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      active target.1 target.2.2.2.1 target.2.2.2.2.1 target.2.2.2.2.2.1 target.2.2.2.2.2.2.1
      target.2.2.2.2.2.2.2 funded fits
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard (by simp [active])) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hSettle hFree)
  refine ⟨t, (route_serialized bounds (by decide)).trans run, ?_⟩
  apply epi clk t clockFrame hAllWall
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans hD_t, eM.trans hM_t, eH.trans hH_t, eL.trans hZero, eO⟩

#print axioms op10_refreshWinner_flat_funded_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerFlat."

end Percolator.Verify.TypedLiveWinnerFlat
