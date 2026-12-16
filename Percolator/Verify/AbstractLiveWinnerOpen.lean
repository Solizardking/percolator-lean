import Percolator.Verify.AbstractLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Non-deferred Op 10 (`RefreshLeg`) winner realization for an open winner leg
(`side ≠ SIDE_FLAT`, `rawBasis > 0`, `entryK ≤ kSide`) on a funded `STATUS_ACTIVE` market.
-/

namespace Percolator.Verify.AbstractLiveWinnerOpen

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness
open AbstractLiqMultiFinalA AbstractLiqMultiExistsA
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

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
  refine op10_refresh_of_kernel c pid dexKey mktKey pflKey d m f bounds distinct hd hm hf owner size h.magic
    h.linked h.live.active h.index h.first h.target fun {d m p s0} pf c0 room => ?_
  obtain ⟨-, -, hIdx, -, -, side, risk, ⟨active, -⟩, nonbankrupt, fits⟩ := h
  generalize Dex.readBytes _ = D, Market.readBytes _ = M, PortfolioHeader.readBytes _ = H,
    portfolioLayout.readSlotBytes _ _ = L at side risk active nonbankrupt fits hNonLoss funded hSync c0 ⊢
  let pp := L.posPnl + winGain L M
  let M1 := markedM H L M
  have hNotLt : ¬ (kSideOf L M < L.entryK) := UInt64.not_lt.mpr hNonLoss
  have hMd : markedD D H L M = D := by simp [markedD, hNotLt]
  have hMh : markedH H L M = H := by simp [markedH, hNotLt]
  have hPp : markedPnl L M = pp := by simp [markedPnl, hNotLt, pp]
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hIdx c0 (room.mono (by omega))
    side risk solvent fits.loss
  have hAct1 : M1.status = STATUS_ACTIVE := by simpa [M1, markedM, hNotLt] using active
  have hFitsP : PayoutFits D M1 H pp := by simpa only [hMd, hMh, hPp] using fits.payout
  obtain ⟨b, br, cb⟩ := realizeWinnerPnl_funded_exists (pf.leg hIdx)
    (hMd ▸ hMh ▸ ca) (roomA.mono (by omega)) pp hAct1 funded hFitsP
  have stepR := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep
    d m p pp (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hIdx) cb 0
  have hSideM : (markedL H L M).side = L.side := by simp [markedL, hNotLt]
  have hRawM : (markedL H L M).rawBasis = L.rawBasis := by simp [markedL, hNotLt]
  have hEntM : (markedL H L M).entryK = kSideOf L M := by simp [markedL, hNotLt]
  have hLck : ({ markedL H L M with posPnl := 0 }).lockedMm = L.lockedMm := by
    simp [markedL, hNotLt]
  obtain ⟨t, nM, nI, tr, hNmVal, -, ct, -, hLF⟩ := AbstractWindDownLosingLeg.syncLegMargins_act_exists
    pf hIdx c.slot cu ((stepR.room_after roomA).of_sp_eq usp) (hSideM ▸ side) (hRawM ▸ risk)
    (hPp ▸ hSync)
  have hSettle : settleAndRefreshLeg d m p i c.slot false s0 = .ok 0 t := by
    rw [expand c.slot]
    exact bind_step (hPp ▸ ar) (bind_step br (bind_step ur (bind_step tr rfl)))
  have hCapAdd : (H.capital + pp).toNat = H.capital.toNat + pp.toNat :=
    u64_add_toNat_noWrap hFitsP.capital
  refine ⟨t, t, hSettle, free_of_side_ne fun bad => side (hSideM.symm.trans ((congrArg Leg.side ct.rl).symm.trans
    bad)), op17_wall_of_ctx (pf.leg hIdx) ct, fun d' m' f' eD eM eH eL eO =>
    ⟨eD.trans ct.rd, eM.trans ct.rm, ?_, fun hSame => ?_, eL ▸ ct.rl ▸ rfl,
      (congrArg Leg.entryK (eL.trans ct.rl)).trans hEntM, eL ▸ ct.rl ▸ rfl, eO⟩⟩
  all_goals rw [eH, ct.rh]
  · have hLF1 := hLF.1
    rw [hLck] at hLF1
    dsimp only [realizeH] at hLF1
    dsimp only [AbstractWindDownLosingLeg.syncH, realizeH]
    rw [hLck, hLF1, hCapAdd]
    dsimp only [pp]
    omega
  · have hNmM : newMarginNat { markedL H L M with posPnl := 0 } (realizeM M1 pp)
        (realizeM M1 pp).mmBps = newMarginNat L M M.mmBps := by
      simp [M1, newMarginNat, effNat, marginAdlFloorNat, markedL, markedM, realizeM, hNotLt]
    have hEqNm : nM = L.lockedMm := UInt64.toNat_inj.mp (hNmVal.trans (hNmM.trans hSame))
    dsimp only [AbstractWindDownLosingLeg.syncH, realizeH]
    rw [hLck, hEqNm]
    simp [lockRebal, pp]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerOpen."

end Percolator.Verify.AbstractLiveWinnerOpen
