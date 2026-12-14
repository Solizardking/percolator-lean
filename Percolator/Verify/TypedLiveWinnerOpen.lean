import Percolator.Verify.TypedLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Non-deferred Op 10 (`RefreshLeg`) winner realization for an open winner leg
(`side ≠ SIDE_FLAT`, `rawBasis > 0`, `entryK ≤ kSide`) on a funded `STATUS_ACTIVE` market.
-/

namespace Percolator.Verify.TypedLiveWinnerOpen

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

private theorem settle_open_winner_funded_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c0 : Ctx s0 s0 d m p (legPtrAt p i) D M H L) (room : StackRoom s0 80)
    (active : M.status = STATUS_ACTIVE) (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (nonbankrupt : legShortfallNat H L M = 0) (fits : LiveFits D M H L)
    (hNonLoss : L.entryK ≤ kSideOf L M) (funded : PoolOrFrontFunded (markedM H L M))
    (hSync : SyncFits { markedL H L M with posPnl := 0 }
      (realizeM (markedM H L M) (markedPnl L M)) (realizeH H (markedPnl L M))) :
    let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    ∃ t H' L', settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) (realizeD D M1 pp) (realizeM M1 pp) H' L' ∧
      H'.capital.toNat + H'.totalLockedMm.toNat = H.capital.toNat + H.totalLockedMm.toNat + pp.toNat ∧
      (newMarginNat L M M.mmBps = L.lockedMm.toNat → H'.capital = H.capital + pp) ∧
      L'.side = L.side ∧ L'.posPnl = 0 ∧ L'.entryK = kSideOf L M ∧
      L'.lastRefreshSlot = curSlot := by
  dsimp only
  let pp := L.posPnl + winGain L M
  let M1 := markedM H L M
  have hNotLt : ¬ (kSideOf L M < L.entryK) := UInt64.not_lt.mpr hNonLoss
  have hMd : markedD D H L M = D := by simp [markedD, hNotLt]
  have hMh : markedH H L M = H := by simp [markedH, hNotLt]
  have hPp : markedPnl L M = pp := by simp [markedPnl, hNotLt, pp]
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c0 (room.mono (by omega))
    side risk solvent fits.loss
  have hAct1 : M1.status = STATUS_ACTIVE := by
    change (markedM H L M).status = STATUS_ACTIVE
    rw [markedM, ite_eq_right hNotLt]
    exact active
  have hFitsP : PayoutFits D M1 H pp := by
    have hp := fits.payout
    rw [hMd, hMh, hPp] at hp
    exact hp
  obtain ⟨b, br, cb⟩ := realizeWinnerPnl_funded_exists (pf.leg hi)
    (hMd ▸ hMh ▸ ca) (roomA.mono (by omega)) pp hAct1 funded hFitsP
  have stepR := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep
    d m p pp (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb 0
  have hSideM : (markedL H L M).side = L.side := by simp [markedL, hNotLt]
  have hRawM : (markedL H L M).rawBasis = L.rawBasis := by simp [markedL, hNotLt]
  have hEntM : (markedL H L M).entryK = kSideOf L M := by simp [markedL, hNotLt]
  have hLck : ({ markedL H L M with posPnl := 0 }).lockedMm = L.lockedMm := by
    simp [markedL, hNotLt]
  obtain ⟨t, nM, nI, tr, hNmVal, -, ct, -, hLF⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists
    pf hi curSlot cu ((stepR.room_after roomA).of_sp_eq usp) (hSideM ▸ side) (hRawM ▸ risk)
    (hPp ▸ hSync)
  have hSettle : settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t := by
    rw [expand curSlot]
    exact bind_step (hPp ▸ ar) (bind_step br (bind_step ur (bind_step tr rfl)))
  have hCapAdd : (H.capital + pp).toNat = H.capital.toNat + pp.toNat :=
    u64_add_toNat_noWrap hFitsP.capital
  refine ⟨t, _, _, hSettle, ct, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · have hLF1 := hLF.1
    rw [hLck] at hLF1
    dsimp only [realizeH] at hLF1
    dsimp only [TypedWindDownLosingLeg.syncH, realizeH]
    rw [hLck, hLF1, hCapAdd]
    dsimp only [pp]
    omega
  · intro hSame
    have hNmM : newMarginNat { markedL H L M with posPnl := 0 } (realizeM M1 pp)
        (realizeM M1 pp).mmBps = newMarginNat L M M.mmBps := by
      simp [M1, newMarginNat, effNat, marginAdlFloorNat, markedL, markedM, realizeM, hNotLt]
    have hEqNm : nM = L.lockedMm := UInt64.toNat_inj.mp (hNmVal.trans (hNmM.trans hSame))
    dsimp only [TypedWindDownLosingLeg.syncH, realizeH]
    rw [hLck, hEqNm]
    simp [lockRebal, pp]
  · exact hSideM
  · exact hEntM

/-- Permissionless Op 10 (`RefreshLeg`) on an open non-losing winner leg (`entryK ≤ kSide`)
on a funded `STATUS_ACTIVE` market: realizes full `pp = L.posPnl + winGain L M` into portfolio
capital (with exact equity conservation across margin rebalance and `capital' = capital + pp`
whenever `newMarginNat L M M.mmBps = L.lockedMm.toNat`). -/
theorem op10_refreshWinner_open_funded_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i)
    (hNonLoss : (portfolioLayout.readSlotBytes f.data i.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))
    (funded : PoolOrFrontFunded (markedM (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
    (hSync : SyncFits { markedL (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) with posPnl := 0 }
      (realizeM (markedM (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))
        (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
      (realizeH (PortfolioHeader.readBytes f.data)
        (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))) :
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let H := PortfolioHeader.readBytes f.data
    let L := portfolioLayout.readSlotBytes f.data i.toNat
    let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = realizeD D M1 pp ∧ Market.readBytes m'.data = realizeM M1 pp ∧
        (PortfolioHeader.readBytes f'.data).capital.toNat +
          (PortfolioHeader.readBytes f'.data).totalLockedMm.toNat =
          H.capital.toNat + H.totalLockedMm.toNat + pp.toNat ∧
        (newMarginNat L M M.mmBps = L.lockedMm.toNat →
          (PortfolioHeader.readBytes f'.data).capital = H.capital + pp) ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).posPnl = 0 ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).entryK = kSideOf L M ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).lastRefreshSlot = c.slot ∧
        (∀ j, j < 8 → j ≠ i.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  dsimp only
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, H', L', hSettle, ct, hEqCap, hEqDirect, hSide, hPos0, hEnt, hStamp⟩ :=
    settle_open_winner_funded_exists pf h.index c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      h.live.active h.side h.risk h.nonbankrupt h.fits hNonLoss funded hSync
  have free : freeLegIfEmpty (S.slots.dataPtr 2) i t = .ok () t := by
    apply free_of_side_ne
    intro bad
    exact h.side (hSide.symm.trans ((congrArg Leg.side ct.rl).symm.trans bad))
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard (by simp [h.live.active])) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hSettle free)
  refine ⟨t, (route_serialized bounds (by decide)).trans run, ?_⟩
  apply epi clk t clockFrame (op17_wall_of_ctx (pf.leg h.index) ct)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans ct.rd, eM.trans ct.rm, by rw [eH, ct.rh, hEqCap],
    fun hS => by rw [eH, ct.rh, hEqDirect hS], by rw [eL, ct.rl, hPos0],
    by rw [eL, ct.rl, hEnt], by rw [eL, ct.rl, hStamp], eO⟩

#print axioms op10_refreshWinner_open_funded_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerOpen."

end Percolator.Verify.TypedLiveWinnerOpen
