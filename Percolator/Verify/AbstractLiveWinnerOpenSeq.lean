import Percolator.Verify.AbstractLiveWinnerSeq
import Percolator.Verify.AbstractLiveWinnerOpen
import LeanSVM.Verify.Hygiene
/-!
Permissionless live-market realization sequences for an open winner leg (`entryK ≤ kSide`),
retaining exact `CompiledTxSeq` dispatches (`signers = []`, `op = IxOp.refreshLeg`) and deriving
the `AT` trace and positive-profit corollaries.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractLiveWinnerOpenSeq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiFinalA
  Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractLiveRefresh
  Percolator.Verify.AbstractLiveWinnerRealize Percolator.Verify.AbstractLiveWinnerOpen
  Percolator.Verify.AbstractLiveWinnerSeq Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
local notation "pHdr" => PortfolioHeader.readBytes
local notation "pSlot" => portfolioLayout.readSlotBytes
structure OpenWinnerSeqPre (pid dexKey mktKey winKey : Pubkey) (c : Chain) (d m fW : ChainAcct)
    (D1 : Dex) (M1 : Market) (losers : List (Pubkey × UInt64)) (idxW : UInt64) : Prop where
  (hdm : dexKey ≠ mktKey) (hWNeD : winKey ≠ dexKey) (hWNeM : winKey ≠ mktKey)
  (hWNotL : winKey ∉ losers.map Prod.fst)
  hLosers : SolventLosersReady pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data) losers D1 M1
  (hc : ChainDataBounded c) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
  (hfW : c.accts winKey = some fW) (owner : d.owner = pid ∧ m.owner = pid ∧ fW.owner = pid)
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ fW.data.size = portfolioLayout.totalSize.toNat
  hRecW : RefreshRecords dexKey mktKey D1 M1 fW idxW
  hNonLoss : (pSlot fW.data idxW.toNat).entryK ≤ kSideOf (pSlot fW.data idxW.toNat) M1
  funded1 : PoolOrFrontFunded (markedM (pHdr fW.data) (pSlot fW.data idxW.toNat) M1)
  hSync : SyncFits { markedL (pHdr fW.data) (pSlot fW.data idxW.toNat) M1 with posPnl := 0 }
    (realizeM (markedM (pHdr fW.data) (pSlot fW.data idxW.toNat) M1) (markedPnl (pSlot fW.data idxW.toNat) M1))
    (realizeH (pHdr fW.data) (markedPnl (pSlot fW.data idxW.toNat) M1))
theorem permissionless_live_realize_open_winner_exact_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {pid dexKey mktKey winKey : Pubkey} {c : Chain}
    {d m fW : ChainAcct} {D1 : Dex} {M1 : Market} {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : OpenWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW) :
    let H := pHdr fW.data
    let L := pSlot fW.data idxW.toNat
    let pp := L.posPnl + winGain L M1
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
      ChainDataBounded cFinal ∧ cFinal.slot = c.slot ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = realizeD D1 (markedM H L M1) pp ∧
      Market.readBytes m'.data = realizeM (markedM H L M1) pp ∧ (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (pHdr fW'.data).capital.toNat + (pHdr fW'.data).totalLockedMm.toNat =
        H.capital.toNat + H.totalLockedMm.toNat + pp.toNat ∧
      (newMarginNat L M1 M1.mmBps = L.lockedMm.toNat → (pHdr fW'.data).capital = H.capital + pp) ∧
      (pSlot fW'.data idxW.toNat).posPnl = 0 := by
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
  have hM2 : Market.readBytes m2.data =
      realizeM (markedM (pHdr fW.data) (pSlot fW.data idxW.toNat) M1)
        ((pSlot fW.data idxW.toNat).posPnl + winGain (pSlot fW.data idxW.toNat) M1) := by simpa only [rm1] using rm2
  have hNotLt : ¬ (kSideOf (pSlot fW.data idxW.toNat) M1 < (pSlot fW.data idxW.toNat).entryK) :=
    UInt64.not_lt.mpr pre.hNonLoss
  refine ⟨c2, d2, m2, fW2, hTr1.append (.cons hStepW (.nil c2)),
    cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2, hSlot1, hd2, hm2, hfW2,
    by simpa only [rd1, rm1] using rd2, hM2, ?_, by simpa only [rm1] using hEqCap,
    by simpa only [rm1] using hEqDir, hPnl0⟩
  rw [hM2]
  simp [realizeM, markedM, hNotLt, pre.hRecW.live.active]
theorem permissionless_live_realize_open_winner_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} (pid dexKey mktKey winKey : Pubkey)
    (hdm : dexKey ≠ mktKey) (hWNeD : winKey ≠ dexKey) (hWNeM : winKey ≠ mktKey)
    {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market} {losers : List (Pubkey × UInt64)}
    (hWNotL : winKey ∉ losers.map Prod.fst)
    (hLosers : SolventLosersReady pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data) losers D1 M1)
    (hc : ChainDataBounded c) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfW : c.accts winKey = some fW) (owner : d.owner = pid ∧ m.owner = pid ∧ fW.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fW.data.size = portfolioLayout.totalSize.toNat)
    (idxW : UInt64) (hRecW : RefreshRecords dexKey mktKey D1 M1 fW idxW)
    (hNonLoss : (pSlot fW.data idxW.toNat).entryK ≤ kSideOf (pSlot fW.data idxW.toNat) M1)
    (funded1 : PoolOrFrontFunded (markedM (pHdr fW.data) (pSlot fW.data idxW.toNat) M1))
    (hSync : SyncFits { markedL (pHdr fW.data) (pSlot fW.data idxW.toNat) M1 with posPnl := 0 }
      (realizeM (markedM (pHdr fW.data) (pSlot fW.data idxW.toNat) M1) (markedPnl (pSlot fW.data idxW.toNat) M1))
      (realizeH (pHdr fW.data) (markedPnl (pSlot fW.data idxW.toNat) M1))) :
    let H := pHdr fW.data
    let L := pSlot fW.data idxW.toNat
    let pp := L.posPnl + winGain L M1
    ∃ cFinal d' m' fW',
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      ChainDataBounded cFinal ∧ cFinal.slot = c.slot ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = realizeD D1 (markedM H L M1) pp ∧
      Market.readBytes m'.data = realizeM (markedM H L M1) pp ∧ (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (pHdr fW'.data).capital.toNat + (pHdr fW'.data).totalLockedMm.toNat =
        H.capital.toNat + H.totalLockedMm.toNat + pp.toNat ∧
      (newMarginNat L M1 M1.mmBps = L.lockedMm.toNat → (pHdr fW'.data).capital = H.capital + pp) ∧
      (pSlot fW'.data idxW.toNat).posPnl = 0 := by
  obtain ⟨cFinal, d', m', fW', hSeq, rest⟩ := permissionless_live_realize_open_winner_exact_seq
    ⟨hdm, hWNeD, hWNeM, hWNotL, hLosers, hc, hd, hm, hfW, owner, size, hRecW, hNonLoss, funded1, hSync⟩
  exact ⟨cFinal, d', m', fW', hSeq.toAT, rest⟩
theorem permissionless_live_realize_open_winner_pos_profit_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {pid dexKey mktKey winKey : Pubkey} {c : Chain}
    {d m fW : ChainAcct} {D1 : Dex} {M1 : Market} {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : OpenWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW)
    (hPos : let L := pSlot fW.data idxW.toNat
      0 < (L.posPnl + winGain L M1).toNat) :
    let H := pHdr fW.data
    let L := pSlot fW.data idxW.toNat
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      H.capital.toNat + H.totalLockedMm.toNat <
        (pHdr fW'.data).capital.toNat + (pHdr fW'.data).totalLockedMm.toNat ∧
      (newMarginNat L M1 M1.mmBps = L.lockedMm.toNat → H.capital.toNat < (pHdr fW'.data).capital.toNat) ∧
      (pSlot fW'.data idxW.toNat).posPnl = 0 := by
  obtain ⟨cFinal, d', m', fW', hSeq, _, _, hd', hm', hfW', _, _, hAct, hEq, hDir, hPnl0⟩ :=
    permissionless_live_realize_open_winner_exact_seq pre
  refine ⟨cFinal, d', m', fW', hSeq, hd', hm', hfW', hAct, by omega, fun hLock => ?_, hPnl0⟩
  have hCapFit : (pHdr fW.data).capital.toNat +
      ((pSlot fW.data idxW.toNat).posPnl + winGain (pSlot fW.data idxW.toNat) M1).toNat < 2 ^ 64 := by
    have hNL : ¬ (kSideOf (pSlot fW.data idxW.toNat) M1 < (pSlot fW.data idxW.toNat).entryK) :=
      UInt64.not_lt.mpr pre.hNonLoss
    simpa [markedPnl, markedH, markedL, hNL] using pre.hRecW.fits.payout.capital
  rw [hDir hLock, u64_add_toNat_noWrap hCapFit]
  omega
end Percolator.Verify.AbstractLiveWinnerOpenSeq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerOpenSeq."
