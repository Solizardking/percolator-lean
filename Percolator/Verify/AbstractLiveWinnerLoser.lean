import Percolator.Verify.AbstractLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Permissionless Op 10 (`RefreshLeg`) on a solvent losing open leg (`kSide < entryK`,
`posPnl ≤ loss`): commits exact `solventD` and `solventM` (funding `realizedPool` while
keeping `status = STATUS_ACTIVE`).
-/

namespace Percolator.Verify.AbstractLiveWinnerLoser

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiCoverA
open AbstractLiqMultiFinalA AbstractLiqMultiExistsA
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- Permissionless Op 10 (`RefreshLeg`) on a solvent losing open leg (`kSide < entryK`,
`posPnl ≤ loss`): commits exact `solventD` and `solventM` (funding `realizedPool` while
keeping `status = STATUS_ACTIVE`). -/
theorem op10_refreshLoser_solvent_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i)
    (hLoss : kSideOf (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data i.toNat).entryK)
    (hBurnAll : (portfolioLayout.readSlotBytes f.data i.toNat).posPnl.toNat ≤
      legLossNat (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)) :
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
        Dex.readBytes d'.data = solventD D H L M ∧ Market.readBytes m'.data = solventM H L M ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).entryK = kSideOf L M ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).posPnl = 0 ∧
        (portfolioLayout.readSlotBytes f'.data i.toNat).lastRefreshSlot = c.slot ∧
        (∀ j, j < 8 → j ≠ i.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  refine op10_refresh_of_kernel c pid dexKey mktKey pflKey d m f bounds distinct hd hm hf owner size h.magic
    h.linked h.live.active h.index h.first h.target fun {d m p s0} pf c0 room => ?_
  obtain ⟨-, -, hIdx, -, -, side, risk, -, nonbankrupt, fits⟩ := h
  generalize Dex.readBytes _ = D, Market.readBytes _ = M, PortfolioHeader.readBytes _ = H,
    portfolioLayout.readSlotBytes _ _ = L at side risk nonbankrupt fits hLoss hBurnAll c0 ⊢
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hIdx c0 (room.mono (by omega))
    side risk solvent fits.loss
  have hPnl0 : markedPnl L M = 0 := by
    unfold markedPnl
    rw [ite_eq_left hLoss]
    apply UInt64.toNat_inj.mp
    have hb := (solvent_waterfall_toNat H L M).1
    change (solventBurn _ _).toNat = min (legLossNat _ _) _ at hb
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_zero]
    omega
  have hMd : markedD D H L M = solventD D H L M := by rw [markedD, ite_eq_left hLoss]
  have hMm : markedM H L M = solventM H L M := by rw [markedM, ite_eq_left hLoss]
  have hSideM : (markedL H L M).side = L.side := by rw [markedL, ite_eq_left hLoss, solventL]
  have hRawM : (markedL H L M).rawBasis = L.rawBasis := by rw [markedL, ite_eq_left hLoss, solventL]
  have hEntM : (markedL H L M).entryK = kSideOf L M := by rw [markedL, ite_eq_left hLoss]
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hIdx) ca 0
  obtain ⟨t, nM, nI, tr, -, -, ct, -, -⟩ := AbstractWindDownLosingLeg.syncLegMargins_act_exists pf hIdx
    c.slot cu ((roomA.mono (by omega)).of_sp_eq usp) (hSideM ▸ side) (hRawM ▸ risk)
    (hPnl0 ▸ fits.margins _ _ _ _ Payout.deferred)
  have hReal0 : realizeWinnerPnl d m p (markedPnl L M) a = .ok 0 a := by
    rw [hPnl0]
    rfl
  have hSettle : settleAndRefreshLeg d m p i c.slot false s0 = .ok 0 t := by
    rw [expand c.slot]
    exact bind_step ar (bind_step hReal0 (bind_step ur (bind_step tr rfl)))
  refine ⟨t, t, hSettle, free_of_side_ne fun bad => side (hSideM.symm.trans ((congrArg Leg.side ct.rl).symm.trans
    bad)), op17_wall_of_ctx (pf.leg hIdx) ct, fun d' m' f' eD eM _ eL eO => ?_⟩
  exact ⟨eD.trans (ct.rd.trans hMd), eM.trans (ct.rm.trans hMm), (congrArg Leg.entryK (eL.trans ct.rl)).trans hEntM,
    eL ▸ ct.rl ▸ rfl, eL ▸ ct.rl ▸ rfl, eO⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerLoser."

end Percolator.Verify.AbstractLiveWinnerLoser
