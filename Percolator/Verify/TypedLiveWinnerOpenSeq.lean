import Percolator.Verify.TypedLiveWinnerSeq
import Percolator.Verify.TypedLiveWinnerOpen
import LeanSVM.Verify.Hygiene

/-!
Permissionless live-market realization sequences for an open winner leg (`entryK ≤ kSide`),
retaining exact `CompiledTxSeq` dispatches (`signers = []`, `op = IxOp.refreshLeg`) and deriving
the `AT` trace corollary.

The generic theorems below are conditional on `funded1 : PoolOrFrontFunded (markedM H L M1)`
holding after refreshing the specified solvent losers (which permits `losers = []` or `pp = 0`
when the pool is already sufficient). `permissionless_live_realize_open_winner_pos_profit_seq`
explicitly isolates the strictly positive-profit (`0 < pp.toNat`) case with strict equity increase
(and strict free-capital increase when locked maintenance margin is unchanged).
-/

namespace Percolator.Verify.TypedLiveWinnerOpenSeq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerOpen
open Percolator.Verify.TypedLiveWinnerSeq Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- Bundled preconditions for the open-winner permissionless Op 10 realization sequence.
Funding (`funded1`) is conditioned on the post-loser-refresh marked market `markedM H L M1`. -/
structure OpenWinnerSeqPre (pid dexKey mktKey winKey : Pubkey) (c : Chain) (d m fW : ChainAcct)
    (D1 : Dex) (M1 : Market) (losers : List (Pubkey × UInt64)) (idxW : UInt64) : Prop where
  hdm : dexKey ≠ mktKey
  hWNeD : winKey ≠ dexKey
  hWNeM : winKey ≠ mktKey
  hWNotL : winKey ∉ losers.map Prod.fst
  hLosers : SolventLosersReady pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data)
    losers D1 M1
  hc : ChainDataBounded c
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  hfW : c.accts winKey = some fW
  owner : d.owner = pid ∧ m.owner = pid ∧ fW.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
    fW.data.size = portfolioLayout.totalSize.toNat
  hRecW : RefreshRecords dexKey mktKey D1 M1 fW idxW
  hNonLoss : (portfolioLayout.readSlotBytes fW.data idxW.toNat).entryK ≤
    kSideOf (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1
  funded1 : PoolOrFrontFunded (markedM (PortfolioHeader.readBytes fW.data)
    (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
  hSync : SyncFits { markedL (PortfolioHeader.readBytes fW.data)
      (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1 with posPnl := 0 }
    (realizeM (markedM (PortfolioHeader.readBytes fW.data)
      (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
      (markedPnl (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1))
    (realizeH (PortfolioHeader.readBytes fW.data)
      (markedPnl (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1))

/-- Structured permissionless live-market realization sequence for an open winner leg
(`entryK ≤ kSide`): retains the exact `CompiledTxSeq` of Op 10 (`RefreshLeg`, `signers = []`)
dispatches over `losers` followed by `winKey`, conditional on `pre.funded1`. -/
theorem permissionless_live_realize_open_winner_exact_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {pid dexKey mktKey winKey : Pubkey} {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market}
    {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : OpenWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pp := L.posPnl + winGain L M1
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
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
    refresh_losers_exact_trace pid dexKey mktKey pre.hdm pre.hLosers pre.hc pre.hd pre.hm
      ⟨pre.owner.1, pre.owner.2.1⟩ ⟨pre.size.1, pre.size.2.1⟩ rfl rfl
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey pre.hWNeD pre.hWNeM pre.hWNotL).trans pre.hfW
  have hDistW : [dexKey, mktKey, winKey].Nodup := by simp [pre.hdm, pre.hWNeD.symm, pre.hWNeM.symm]
  have hBW : AgaveTxBounds c1 (op17Metas dexKey mktKey winKey) [] refreshIx :=
    bounds_of_cdb c1 _ _ hc1 (by simp [op17Metas]) (by decide)
  obtain ⟨tW, hDispW, ⟨d2, m2, fW2, hd2, hm2, hfW2, _, _, _, sd2, sm2, sfW2,
      rd2, rm2, hEqCap, hEqDir, hPnl0, _, _, _⟩, hFr2⟩ :=
    op10_refreshWinner_open_funded_constructive c1 pid dexKey mktKey winKey d1 m1 fW hBW hDistW
      hd1 hm1 hfW1 ⟨od1, om1, pre.owner.2.2⟩ ⟨sd1, sm1, pre.size.2.2⟩ idxW
      (pre.hRecW.toAccounts rd1 rm1) (rm1 ▸ pre.hNonLoss) (rm1 ▸ pre.funded1) (rm1 ▸ pre.hSync)
  let c2 := commitTx c1 (op17Metas dexKey mktKey winKey) [] tW
  have hStepW := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.refreshLeg) hBW hDispW rfl (by decide) (by decide)
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hM2 : Market.readBytes m2.data =
      realizeM (markedM (PortfolioHeader.readBytes fW.data)
        (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1)
        ((portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl +
          winGain (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1) := by
    simpa only [rm1] using rm2
  have hNotLt : ¬ (kSideOf (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1 <
      (portfolioLayout.readSlotBytes fW.data idxW.toNat).entryK) := UInt64.not_lt.mpr pre.hNonLoss
  refine ⟨c2, d2, m2, fW2, hTr1.append (.cons hStepW (.nil c2)), hc2, hSlot1, hd2, hm2, hfW2,
    by simpa only [rd1, rm1] using rd2, hM2, ?_, by simpa only [rm1] using hEqCap,
    by simpa only [rm1] using hEqDir, hPnl0⟩
  rw [hM2]
  simp [realizeM, markedM, hNotLt, pre.hRecW.live.active]

/-- `AT` corollary of `permissionless_live_realize_open_winner_exact_seq` (conditional on
`funded1 : PoolOrFrontFunded (markedM H L M1)`, allowing `pp = 0` or `losers = []`). -/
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
  obtain ⟨cFinal, d', m', fW', hSeq, rest⟩ :=
    permissionless_live_realize_open_winner_exact_seq
      ⟨hdm, hWNeD, hWNeM, hWNotL, hLosers, hc, hd, hm, hfW, owner, size, hRecW, hNonLoss,
        funded1, hSync⟩
  exact ⟨cFinal, d', m', fW', hSeq.toAT, rest⟩

/-- Positive-profit corollary (`0 < pp.toNat` where `pp = L.posPnl + winGain L M1`):
the permissionless Op 10 sequence strictly increases the open winner's portfolio equity
(`capital + totalLockedMm`), and when `newMarginNat L M1 M1.mmBps = L.lockedMm.toNat` strictly
increases free `capital`, conditional on `pre.funded1`. -/
theorem permissionless_live_realize_open_winner_pos_profit_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {pid dexKey mktKey winKey : Pubkey} {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market}
    {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : OpenWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW)
    (hPos : let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
      0 < (L.posPnl + winGain L M1).toNat) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      H.capital.toNat + H.totalLockedMm.toNat <
        (PortfolioHeader.readBytes fW'.data).capital.toNat +
          (PortfolioHeader.readBytes fW'.data).totalLockedMm.toNat ∧
      (newMarginNat L M1 M1.mmBps = L.lockedMm.toNat →
        H.capital.toNat < (PortfolioHeader.readBytes fW'.data).capital.toNat) ∧
      (portfolioLayout.readSlotBytes fW'.data idxW.toNat).posPnl = 0 := by
  obtain ⟨cFinal, d', m', fW', hSeq, _, _, hd', hm', hfW', _, _, hAct, hEq, hDir, hPnl0⟩ :=
    permissionless_live_realize_open_winner_exact_seq pre
  refine ⟨cFinal, d', m', fW', hSeq, hd', hm', hfW', hAct, by omega, fun hLock => ?_, hPnl0⟩
  have hCapEq := hDir hLock
  have hCapFit : (PortfolioHeader.readBytes fW.data).capital.toNat +
      ((portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl +
        winGain (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1).toNat < 2 ^ 64 := by
    have hF := pre.hRecW.fits.payout
    have hNL : ¬ (kSideOf (portfolioLayout.readSlotBytes fW.data idxW.toNat) M1 <
        (portfolioLayout.readSlotBytes fW.data idxW.toNat).entryK) := UInt64.not_lt.mpr pre.hNonLoss
    simpa [markedPnl, markedH, markedL, hNL] using hF.capital
  rw [hCapEq, u64_add_toNat_noWrap hCapFit]
  omega

#print axioms permissionless_live_realize_open_winner_exact_seq
#print axioms permissionless_live_realize_open_winner_seq
#print axioms permissionless_live_realize_open_winner_pos_profit_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerOpenSeq."

end Percolator.Verify.TypedLiveWinnerOpenSeq
