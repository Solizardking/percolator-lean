import Percolator.Verify.TypedLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Permissionless Op 10 (`RefreshLeg`) on a solvent losing open leg (`kSide < entryK`,
`posPnl ≤ loss`): commits exact `solventD` and `solventM` (funding `realizedPool` while
keeping `status = STATUS_ACTIVE`).
-/

namespace Percolator.Verify.TypedLiveWinnerLoser

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

private theorem settle_loser_solvent_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c0 : Ctx s0 s0 d m p (legPtrAt p i) D M H L) (room : StackRoom s0 80)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (nonbankrupt : legShortfallNat H L M = 0) (fits : LiveFits D M H L)
    (hLoss : kSideOf L M < L.entryK) (hBurnAll : L.posPnl.toNat ≤ legLossNat L M) :
    ∃ t H' L', settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) (solventD D H L M) (solventM H L M) H' L' ∧
      L'.side = L.side ∧ L'.entryK = kSideOf L M ∧ L'.posPnl = 0 ∧
      L'.lastRefreshSlot = curSlot := by
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c0 (room.mono (by omega))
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
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) ca 0
  have hSyncF : SyncFits { markedL H L M with posPnl := 0 } (markedM H L M) (markedH H L M) := by
    have := fits.margins _ _ _ _ Payout.deferred
    rwa [hPnl0] at this
  obtain ⟨t, nM, nI, tr, -, -, ct, -, -⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists pf hi
    curSlot cu ((roomA.mono (by omega)).of_sp_eq usp) (hSideM ▸ side) (hRawM ▸ risk) hSyncF
  have hReal0 : realizeWinnerPnl d m p (markedPnl L M) a = .ok 0 a := by
    rw [hPnl0]
    rfl
  refine ⟨t, _, _, ?_, hMd ▸ hMm ▸ ct, ?_, ?_, rfl, rfl⟩
  · rw [expand curSlot]
    exact bind_step ar (bind_step hReal0 (bind_step ur (bind_step tr rfl)))
  · exact hSideM
  · exact hEntM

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
  dsimp only
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, H', L', settle, ct, hSide, hEnt, hPos0, hStamp⟩ := settle_loser_solvent_exists pf h.index
    c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩ h.side h.risk h.nonbankrupt h.fits hLoss hBurnAll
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
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step settle free)
  refine ⟨t, (route_serialized bounds (by decide)).trans run, ?_⟩
  apply epi clk t clockFrame (op17_wall_of_ctx (pf.leg h.index) ct)
  intro d' m' f' eD eM _ eL eO
  exact ⟨eD.trans ct.rd, eM.trans ct.rm, by rw [eL, ct.rl, hEnt], by rw [eL, ct.rl, hPos0],
    by rw [eL, ct.rl, hStamp], eO⟩

#print axioms op10_refreshLoser_solvent_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerLoser."

end Percolator.Verify.TypedLiveWinnerLoser
