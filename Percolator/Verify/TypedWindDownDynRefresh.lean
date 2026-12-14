import Percolator.Verify.TypedWindDownDynMarked

/-!
# Unified Dynamic `RefreshLeg` (`optFlag = 0` & `2`) from `GenesisBookInv` (Issue #146 P1 #1)

Unifies `STATUS_ACTIVE` and `STATUS_WINDDOWN`, and both non-losing and solvent-losing open legs,
into two clean `GenesisBookInv`-preserving theorems:
- `op10_refreshLeg_dyn_of_gb`: refreshes any non-bankrupt open leg (`legShortfallNat = 0`)
  to `FreshLegAt c.slot (mktOf m') (legOf f' idx.toNat)`.
- `op10_probeBankrupt_dyn_of_gb`: marks any bankrupt open leg (`kSide < entryK ∧ 0 < shortfallOf`)
  with `bankruptMark := 1, lastRefreshSlot := c.slot`.
-/

namespace Percolator.Verify.TypedWindDownDynRefresh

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
open TypedLiveRefresh TypedLiqMultiLegExists TypedLiqMultiLegCover TypedLiqMultiLegFinal
open TypedWindDownDynActive TypedWindDownDynMarked
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

private theorem refreshLeg_nonOut :
    IxOp.refreshLeg ≠ 7 ∧ IxOp.refreshLeg ≠ 9 ∧ IxOp.refreshLeg ≠ 12 ∧
    IxOp.refreshLeg ≠ 21 ∧ IxOp.refreshLeg ≠ 25 := by decide

private theorem free_of_side' {s : SvmState} {p i : Ptr}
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

private theorem posPnl_le_sum {openJb : List Jb} {j : Jb} (h : j ∈ openJb) :
    j.leg.posPnl.toNat ≤ (openJb.map (·.leg.posPnl.toNat)).sum := by
  induction openJb with
  | nil => cases h
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h') (Nat.le_add_left ..)

private theorem dist3_of_book {dx mk pk : Pubkey} {openJb flatJb : List Jb}
    {f : ChainAcct} {idx : UInt64}
    (hnd : (dx :: mk :: (openJb.map Jb.key ++ flatJb.map Jb.key)).Nodup)
    (hIn : (⟨pk, f, idx⟩ : Jb) ∈ openJb) : [dx, mk, pk].Nodup := by
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hmem : pk ∈ openJb.map Jb.key ++ flatJb.map Jb.key :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨pk, f, idx⟩, hIn, rfl⟩))
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
    List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
  · rcases List.mem_cons.mp h with rfl | h'
    · exact hnd1.1 (List.mem_cons_self ..)
    · exact hnd1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ hmem))
  · exact hnd2.1 ((List.mem_singleton.mp h) ▸ hmem)

private theorem dispatch_refreshLeg_dyn_exists (c : Chain) (pid dx mk pk : Pubkey)
    (d m f : ChainAcct) (idx : UInt64)
    (hbd : AgaveTxBounds c (op17Metas dx mk pk) [] refreshIx)
    (hDist : [dx, mk, pk].Nodup)
    (hd : c.accts dx = some d) (hm : c.accts mk = some m) (hf : c.accts pk = some f)
    (hOwn : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (hSz : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (hMag : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (hLnk : (Market.readBytes m.data).dex = dx ∧ (PortfolioHeader.readBytes f.data).dex = dx)
    (idxLt : idx.toNat < 8)
    (hFirst : ∀ j < idx.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes m.data).marketId)
    (hTgt : (portfolioLayout.readSlotBytes f.data idx.toNat).active ≠ 0 ∧
      (portfolioLayout.readSlotBytes f.data idx.toNat).marketId = (Market.readBytes m.data).marketId ∧
      (portfolioLayout.readSlotBytes f.data idx.toNat).market = mk)
    (hSide : (portfolioLayout.readSlotBytes f.data idx.toNat).side ≠ SIDE_FLAT)
    (hRawPos : 0 < (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat)
    (hSt : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (hSol : legShortfallNat (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) = 0)
    (hLossFits : TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) < (portfolioLayout.readSlotBytes f.data idx.toNat).entryK →
      LossFits (Dex.readBytes d.data) (Market.readBytes m.data)
        (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx.toNat))
    (hCons3 : (Dex.readBytes d.data).totalCapital.toNat +
      (Dex.readBytes d.data).totalInsurance.toNat + (Dex.readBytes d.data).totalResidual.toNat < 2 ^ 64)
    (hRes : (Market.readBytes m.data).realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat ≤ (Dex.readBytes d.data).totalInsurance.toNat)
    (hCred : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hPosLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLock : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hBps : (Market.readBytes m.data).maxFrontBps.toNat ≤ BPS_DEN.toNat)
    (hMF : MarginFits (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dx mk pk) [] refreshIx pid) = .ok () t ∧
      let c' := commitTx c (op17Metas dx mk pk) [] t
      (∃ d' m' f', c'.accts dx = some d' ∧ MarketAt pid dx c' mk m' ∧ PortfolioAt pid dx c' pk f' ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        (mktOf m').status = (mktOf m).status ∧ (mktOf m').activeLegs = (mktOf m).activeLegs ∧
        FreshLegAt c.slot (mktOf m') (legOf f' idx.toNat) ∧
        (legOf f' idx.toNat).active ≠ 0 ∧ (legOf f' idx.toNat).side ≠ SIDE_FLAT ∧
        (legOf f' idx.toNat).market = mk ∧ (legOf f' idx.toNat).marketId = (mktOf m).marketId ∧
        RefreshMarginDelta (mktOf m) (mktOf m') (pflOf f) (pflOf f')
          (legOf f idx.toNat) (legOf f' idx.toNat) ∧
        (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j)) ∧
      ∀ k, k ≠ dx → k ≠ mk → k ≠ pk → c'.accts k = c.accts k := by
  let S := exitSetup (ix := refreshIx) pid (by decide) hDist hd hm hf hSz
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf hOwn hSz hMag hLnk idxLt hFirst hTgt
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, D', M', H', L', hSettle, ct, hMM, hMD, hMSt, hMLg, hHM, hHD, hFrsh, hLA, hLS, hLM, hLId, hDelta⟩ :=
    settle_dyn_nonbankrupt_exists pf idxLt c.slot c0
      ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      hSt hSide hRawPos hSol hLossFits hCons3 hRes hIns hCred hPosLe hLock hBps hMF
  have hFree : freeLegIfEmpty (S.slots.dataPtr 2) idx t = .ok () t :=
    free_of_side' (fun bad => hSide (hLS.symm.trans ((congrArg Leg.side ct.rl).symm.trans bad)))
  have hStatusGuard : ((Market.readBytes m.data).status == STATUS_ACTIVE ||
      (Market.readBytes m.data).status == STATUS_WINDDOWN) = true := by
    rcases hSt with h | h
    all_goals simp [h]
  have hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard hStatusGuard) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hSettle hFree)
  obtain ⟨⟨d', m', f', hd', hm', hf', _, om', of', sd', sm', sf', hRm, hRh, hRl, hSib⟩, hFr⟩ :=
    epi (Q := fun _ m' f' => Market.readBytes m'.data = M' ∧ PortfolioHeader.readBytes f'.data = H' ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = L' ∧
        ∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)
      clk t clockFrame (op17_wall_of_ctx (pf.leg idxLt) ct)
      (fun _ _ _ _ eM eH eL eO => ⟨eM.trans ct.rm, eH.trans ct.rh, eL.trans ct.rl, eO⟩)
  refine ⟨t, (route_serialized hbd (by decide)).trans hRun, ⟨d', m', f', hd',
    ⟨hm', ⟨om', sm'.trans hSz.2.1, by rw [mktOf, hRm, hMM, hMag.2.1]⟩,
      by rw [mktOf, hRm, hMD, hLnk.1]⟩,
    ⟨hf', ⟨of', sf'.trans hSz.2.2, by rw [pflOf, hRh, hHM, hMag.2.2]⟩,
      by rw [pflOf, hRh, hHD, hLnk.2]⟩,
    sd', sm', sf',
    by rw [mktOf, mktOf, hRm, hMSt],
    by rw [mktOf, mktOf, hRm, hMLg],
    by
      rw [mktOf, hRm, legOf, hRl]
      exact hFrsh,
    by
      rw [legOf, hRl, hLA]
      exact hTgt.1,
    by
      rw [legOf, hRl, hLS]
      exact hSide,
    by
      rw [legOf, hRl, hLM]
      exact hTgt.2.2,
    by
      rw [legOf, hRl, hLId]
      exact hTgt.2.1,
    by
      rw [mktOf, mktOf, pflOf, pflOf, legOf, legOf, hRm, hRh, hRl]
      exact hDelta, hSib⟩, hFr⟩

/-- Unified `RefreshLeg(optFlag = 0)` from `GenesisBookInv` for ANY non-bankrupt open leg
    (`legShortfallNat = 0`) on ANY `STATUS_ACTIVE` or `STATUS_WINDDOWN` market. -/
theorem op10_refreshLeg_dyn_of_gb {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct}
    {mk pk : Pubkey} {idx : UInt64} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hSt : (mktOf m).status = STATUS_ACTIVE ∨ (mktOf m).status = STATUS_WINDDOWN)
    (hp : PortfolioAt w.progId w.dexKey c pk f) (idxLt : idx.toNat < 8)
    (hAct : (legOf f idx.toNat).active ≠ 0) (hMkt : (legOf f idx.toNat).market = mk)
    (hSide : (legOf f idx.toNat).side ≠ SIDE_FLAT)
    (hSol : legShortfallNat (pflOf f) (legOf f idx.toNat) (mktOf m) = 0)
    (hMF : MarginFits (legOf f idx.toNat) (mktOf m) (pflOf f)) :
    ∃ c' d' m' f', StpOp (worldPr w) IxOp.refreshLeg c c' ∧
      GenesisBookInv w c' ∧ ChainDataBounded c' ∧ c'.slot = c.slot ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      PortfolioAt w.progId w.dexKey c' pk f' ∧
      (mktOf m').status = (mktOf m).status ∧ (mktOf m').activeLegs = (mktOf m).activeLegs ∧
      FreshLegAt c.slot (mktOf m') (legOf f' idx.toNat) ∧
      (legOf f' idx.toNat).active ≠ 0 ∧ (legOf f' idx.toNat).side ≠ SIDE_FLAT ∧
      (legOf f' idx.toNat).market = mk ∧ (legOf f' idx.toNat).marketId = (mktOf m).marketId ∧
      RefreshMarginDelta (mktOf m) (mktOf m') (pflOf f) (pflOf f')
        (legOf f idx.toNat) (legOf f' idx.toNat) ∧
      (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j) ∧
      ∀ k, k ≠ w.dexKey → k ≠ mk → k ≠ pk → c'.accts k = c.accts k := by
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  have hIn := eb.complete pk f hp idx.toNat idxLt hAct hMkt
  have hInOpen : (⟨pk, f, idx⟩ : Jb) ∈ openJb := by
    rw [UInt64.ofNat_toNat] at hIn
    rcases hIn with hO | hF
    · exact hO
    · exact absurd (eb.flatOk _ hF).2.2.2.2.2.2.1 hSide
  obtain ⟨_, _, hFirst, _, hMid, _, _, hRawPos⟩ := eb.openOk _ hInOpen
  obtain ⟨d0, _, hd0, ⟨od, sd, dm⟩, _, hCons, _, _, _, _, _, _, hMktGlob, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  have hBps : (mktOf m).maxFrontBps.toNat ≤ BPS_DEN.toNat := (hMktGlob mk m hm.1 hm.2.1 hm.2.2).2.2.1
  have hDist := dist3_of_book eb.distinct hInOpen
  have hbd : AgaveTxBounds c (op17Metas w.dexKey mk pk) [] refreshIx :=
    bounds_of_cdb _ _ _ hcdb (by simp [op17Metas]) (by decide)
  have hPosLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat := by
    have h1 := posPnl_le_sum hInOpen
    have h2 := eb.pnl
    dsimp only [Jb.leg, mktOf] at h1 h2
    omega
  have hLock := lockFits_of_genesisInv gb.gi hp idxLt hAct
  have hCred := credit_le_totalCapital_of_genesisInv gb.gi hd hp
  have hCons3 : (dexOf d).totalCapital.toNat + (dexOf d).totalInsurance.toNat +
      (dexOf d).totalResidual.toNat < 2 ^ 64 := by
    have hV := (dexOf d).vaultBalance.toNat_lt
    unfold DexBucketsConserved at hCons
    omega
  have hLossFits : TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) < (portfolioLayout.readSlotBytes f.data idx.toNat).entryK →
      LossFits (Dex.readBytes d.data) (Market.readBytes m.data)
        (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx.toNat) := fun _ => by
    have hDeb : (solventDebit (pflOf f) (legOf f idx.toNat) (mktOf m)).toNat ≤
        (dexOf d).totalCapital.toNat := by
      have hf1 : (solventFree (pflOf f) (legOf f idx.toNat) (mktOf m)).toNat ≤ (pflOf f).capital.toNat := by
        unfold solventFree
        rw [minU_toNat]
        exact Nat.min_le_right ..
      have hl1 : (solventLock (pflOf f) (legOf f idx.toNat) (mktOf m)).toNat ≤
          (legOf f idx.toNat).lockedMm.toNat := by
        unfold solventLock
        rw [minU_toNat]
        exact Nat.min_le_right ..
      unfold solventDebit
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    have hHr := gb.step_headroom hd hm (buf := 0) (Nat.zero_le _) hDeb
    dsimp only [dexOf, mktOf, pflOf, legOf] at hDeb hHr
    exact ⟨hPosLe, hLock, hDeb, by omega, by omega, by omega, by omega⟩
  obtain ⟨t, hDisp, ⟨d', m', f', hd', hm', hf', sd', sm', sf', hMSt, hMLg, hFrsh,
      hA', hS', hM', hId', hDelta, hSib⟩, hFr⟩ :=
    dispatch_refreshLeg_dyn_exists c w.progId w.dexKey mk pk d m f idx hbd hDist hd hm.1 hp.1
      ⟨od, hm.2.1.1, hp.2.1.1⟩ ⟨sd, hm.2.1.2.1, hp.2.1.2.1⟩ ⟨dm, hm.2.1.2.2, hp.2.1.2.2⟩
      ⟨hm.2.2, hp.2.2⟩ idxLt hFirst ⟨hAct, hMid, hMkt⟩ hSide hRawPos hSt hSol hLossFits
      hCons3 (gb.pool_le_totalResidual hd hm) (gb.insurance_le_totalInsurance hd hm)
      hCred hPosLe hLock hBps hMF
  have hStp : StpOp (worldPr w) IxOp.refreshLeg c (commitTx c (op17Metas w.dexKey mk pk) [] t) :=
    ⟨agaveStep_of_dispatch_ok hbd hDisp (by simp), _, _, t, hbd, by decide, by decide, hDisp, rfl⟩
  exact ⟨_, d', m', f', hStp, genesisBookInv_stpOp refreshLeg_nonOut gb hStp,
    cdb_update3 hcdb hd hm.1 hp.1 hd' hm'.1 hf'.1 sd' sm' sf' hFr,
    rfl, hd', hm', hf', hMSt, hMLg, hFrsh, hA', hS', hM', hId', hDelta, hSib, hFr⟩

#print axioms op10_refreshLeg_dyn_of_gb

end Percolator.Verify.TypedWindDownDynRefresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynRefresh."
