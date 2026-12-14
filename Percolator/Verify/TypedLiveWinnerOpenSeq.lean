import Percolator.Verify.TypedLiveWinnerSeq
import Percolator.Verify.TypedLiveWinnerOpen
import LeanSVM.Verify.Hygiene

/-!
Permissionless live-market realization sequence for an open winner leg (`entryK ≤ kSide`):
refreshing all solvent losing legs via compiled Op 10 funds `R_m`, and refreshing the open
winner realizes full `pp = L.posPnl + winGain L M1` into portfolio equity (and exact
`capital' = capital + pp` whenever `newMarginNat L M1 M1.mmBps = L.lockedMm.toNat`).
-/

namespace Percolator.Verify.TypedLiveWinnerOpenSeq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerOpen
open Percolator.Verify.TypedLiveWinnerSeq
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3 agaveStep_of_dispatch_ok)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- Permissionless live-market realization sequence for an open winner leg (`entryK ≤ kSide`):
refreshing all solvent losing legs via compiled Op 10 funds `R_m`, and refreshing the winner
realizes full `pp = L.posPnl + winGain L M1` into portfolio equity (and exact
`capital' = capital + pp` when `newMarginNat L M1 M1.mmBps = L.lockedMm.toNat`) on
`STATUS_ACTIVE`. -/
theorem permissionless_live_realize_open_winner_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (pid dexKey mktKey winKey : Pubkey) (hdm : dexKey ≠ mktKey)
    (hWNeD : winKey ≠ dexKey) (hWNeM : winKey ≠ mktKey)
    {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market}
    {losers : List (Pubkey × UInt64)} (hWNotL : winKey ∉ losers.map Prod.fst)
    (hLosers : SolventLosersReady pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data)
      losers D1 M1)
    (hc : ChainDataBounded c) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfW : c.accts winKey = some fW)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fW.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fW.data.size = portfolioLayout.totalSize.toNat)
    (idxW : UInt64) (hRecW : RefreshRecords dexKey mktKey D1 M1 fW idxW)
    (hNonLoss : (portfolioLayout.readSlotBytes fW.data idxW.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
    (funded1 : PoolOrFrontFunded (markedM (PortfolioHeader.readBytes fW.data)
      (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1))
    (hSync : SyncFits { markedL (PortfolioHeader.readBytes fW.data)
        (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1 with posPnl := 0 }
      (realizeM (markedM (PortfolioHeader.readBytes fW.data)
        (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
        (markedPnl (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1))
      (realizeH (PortfolioHeader.readBytes fW.data)
        (markedPnl (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1))) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pp := L.posPnl + winGain L M1
    ∃ cFinal d' m' fW',
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      ChainDataBounded cFinal ∧ cFinal.slot = c.slot ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = realizeD D1 (markedM H L M1) pp ∧
      Market.readBytes m'.data = realizeM (markedM H L M1) pp ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (PortfolioHeader.readBytes fW'.data).capital.toNat +
        (PortfolioHeader.readBytes fW'.data).totalLockedMm.toNat =
        H.capital.toNat + H.totalLockedMm.toNat + pp.toNat ∧
      (newMarginNat L M1 M1.mmBps = L.lockedMm.toNat →
        (PortfolioHeader.readBytes fW'.data).capital = H.capital + pp) ∧
      (portfolioLayout.readSlotBytes fW'.data idxW.toNat).posPnl = 0 := by
  obtain ⟨c1, d1, m1, hTr1, hc1, hSlot1, hd1, hm1, od1, om1, sd1, sm1, rd1, rm1, hFr1⟩ :=
    refresh_losers_trace_exists pid dexKey mktKey hdm hLosers hc hd hm ⟨owner.1, owner.2.1⟩
      ⟨size.1, size.2.1⟩ rfl rfl
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey hWNeD hWNeM hWNotL).trans hfW
  have hDistW : [dexKey, mktKey, winKey].Nodup := by simp [hdm, hWNeD.symm, hWNeM.symm]
  have hBW : AgaveTxBounds c1 (op17Metas dexKey mktKey winKey) [] refreshIx :=
    bounds_of_cdb c1 _ _ hc1 (by simp [op17Metas]) (by decide)
  obtain ⟨tW, hDispW, ⟨d2, m2, fW2, hd2, hm2, hfW2, _, _, _, sd2, sm2, sfW2,
      rd2, rm2, hEqCap, hEqDir, hPnl0, _, _, _⟩, hFr2⟩ :=
    op10_refreshWinner_open_funded_constructive c1 pid dexKey mktKey winKey d1 m1 fW hBW hDistW
      hd1 hm1 hfW1 ⟨od1, om1, owner.2.2⟩ ⟨sd1, sm1, size.2.2⟩ idxW (hRecW.toAccounts rd1 rm1)
      (rm1 ▸ hNonLoss) (rm1 ▸ funded1) (rm1 ▸ hSync)
  let c2 := commitTx c1 (op17Metas dexKey mktKey winKey) [] tW
  have hStepW : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 :=
    .single (agaveStep_of_dispatch_ok hBW hDispW (by simp))
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hM2 : Market.readBytes m2.data =
      realizeM (markedM (PortfolioHeader.readBytes fW.data)
        (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
        ((portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl +
          winGain (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1) := by
    simpa only [rm1] using rm2
  have hNotLt : ¬ (kSideOf (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1 <
      (portfolioLayout.readSlotBytes fW.data idxW.toNat).entryK) := UInt64.not_lt.mpr hNonLoss
  refine ⟨c2, d2, m2, fW2, hTr1.trans hStepW, hc2, hSlot1, hd2, hm2, hfW2,
    by simpa only [rd1, rm1] using rd2, hM2, ?_, by simpa only [rm1] using hEqCap,
    by simpa only [rm1] using hEqDir, hPnl0⟩
  rw [hM2]
  simp [realizeM, markedM, hNotLt, hRecW.live.active]

#print axioms permissionless_live_realize_open_winner_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerOpenSeq."

end Percolator.Verify.TypedLiveWinnerOpenSeq
