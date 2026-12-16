import Percolator.Verify.AbstractLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Non-deferred Op 10 (`RefreshLeg`) winner realization for a flat winner leg
(`side = SIDE_FLAT`, `rawBasis = 0`, `posPnl > 0`) on a funded `STATUS_ACTIVE` market.
-/

namespace Percolator.Verify.AbstractLiveWinnerFlat

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiveRefresh
open Percolator.Verify.AbstractLiveWinnerRealize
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
  have hL : { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                       postOracle := po } =
      { L with lastRefreshSlot := curSlot, bankruptMark := 0, postOracle := po } := by
    cases L
    simp_all
  refine ⟨s7, ?_, hL ▸ c7⟩
  unfold syncLegMargins activeEffQty computeMarginWithAdlFloor
  refine bind_step (fieldRun Leg.cachedMm c.rl) (bind_step (fieldRun Leg.cachedIm c.rl)
    (bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl) ?_)))
  refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)) ?_
  refine bind_step (Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  rw [ite_eq_right (by simp [hAct])]
  refine bind_step rfl (bind_step (fieldRun Market.markPrice c.rm) (bind_step (fieldRun Market.minMm c.rm)
    (bind_step (fieldRun Market.mmBps c.rm) ?_)))
  refine bind_step rfl (bind_step (fieldRun Market.imBps c.rm) ?_)
  refine bind_step rfl (bind_step (fieldRun PortfolioHeader.totalMm c.rh)
    (bind_step (fieldRun PortfolioHeader.totalIm c.rh) ?_))
  simp only [hAct, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hBaseMm, hBaseIm]
  refine bind_step (checkedAdd64_succeeds H.totalMm 0 s (UInt64.toNat_lt _))
    (bind_step (checkedAdd64_succeeds H.totalIm 0 s (UInt64.toNat_lt _)) ?_)
  simp only [UInt64.add_zero]
  refine bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 ?_)))))
  refine bind_step (fieldRun Market.lastOracleSlot c6.rm) (bind_step h7 ?_)
  refine bind_step (fieldRun Leg.lockedMm c7.rl) ?_
  simp only [zLock, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte]
  rfl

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
  refine op10_refresh_of_kernel c pid dexKey mktKey pflKey d m f bounds distinct hd hm hf owner size magic linked
    active idxLt first ⟨target.1, target.2.1, target.2.2.1⟩ fun {dp mp p s0} pf c0 room => ?_
  generalize portfolioLayout.readSlotBytes f.data i.toNat = L at target fits c0 ⊢
  obtain ⟨actL, -, -, flat, zRaw, zMm, zIm, zLock⟩ := target
  obtain ⟨s1, hReal, c1⟩ := realizeWinnerPnl_funded_exists (pf.leg idxLt) c0 (room.mono (by omega)) _
    active funded fits
  obtain ⟨s2, hSetP, -, c2⟩ := ctx_set_Leg_posPnl (pf.leg idxLt) c1 0
  obtain ⟨s3, hSync, c3⟩ := syncLegMargins_flat_zero_exists pf idxLt c.slot c2 flat zRaw zMm zIm zLock
  obtain ⟨t, hFree⟩ := op17_freeLeg_total p i s3
  obtain ⟨hFreeW, zF, _, _, hH_f, hD_f, hM_f⟩ := freeLegIfEmpty_spec pf i idxLt s3 t hFree
  have hFreeWall : MemStackOr s3 t (Op17Wall dp mp p (legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr ((pf.leg idxLt).vl.inSpan_sub (by decide) hx)))) hFreeW
  have hSettle : settleAndRefreshLeg dp mp p i c.slot false s0 = .ok 0 s3 := by
    refine bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl)
      (bind_step (fieldRun Leg.posPnl c0.rl) ?_))
    rw [ite_eq_right (by simp [flat])]
    exact bind_step hReal (bind_step hSetP (bind_step hSync rfl))
  exact ⟨s3, t, hSettle, hFree, (op17_wall_of_ctx (pf.leg idxLt) c3).trans_same hFreeWall,
    fun d' m' f' eD eM eH eL eO => ⟨eD.trans (hD_f.trans c3.rd), eM.trans (hM_f.trans c3.rm),
      eH.trans (hH_f.trans c3.rh), eL.trans (zF (c3.rl ▸ ⟨actL, flat, zRaw, rfl, zLock⟩)), eO⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerFlat."

end Percolator.Verify.AbstractLiveWinnerFlat
