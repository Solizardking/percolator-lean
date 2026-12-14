import Percolator.Verify.TypedLiveWinnerLosersSeq
import Percolator.Verify.TypedLiveWinnerFlat
import LeanSVM.Verify.Hygiene

/-!
Permissionless multi-transaction live-market realization sequences on `AccountDb`
(`CompiledTxSeq` and `ProgramAgaveTrace` over compiled `Core.dispatch` Op 10 `RefreshLeg`,
with every step explicitly recording `signers = []`).

The generic theorems below are conditional on `funded1 : PoolOrFrontFunded M1` holding at the
post-loser-refresh state `M1` (which permits `losers = []` or `L.posPnl = 0` when the pool is
already sufficient). Guaranteed funding from solvent losers is established end-to-end in
`TypedWinnerPayoutChain`, and `permissionless_live_realize_flat_winner_pos_profit_seq` isolates
the strictly positive-profit (`0 < L.posPnl.toNat`) case with strict capital increase.
-/

namespace Percolator.Verify.TypedLiveWinnerSeq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerLoser
open Percolator.Verify.TypedLiveWinnerFlat Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedLiveWinnerLosersSeq
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

export Percolator.Verify.TypedLiveWinnerLosersSeq
  (RefreshRecords SolventLosersReady refreshStepSpec refreshLosersSteps
   refresh_losers_exact_trace refresh_losers_trace_exists)

/-- Bundled preconditions for the flat-winner permissionless Op 10 realization sequence.
Funding (`funded1 : PoolOrFrontFunded M1`) is conditioned on the post-loser-refresh market `M1`. -/
structure FlatWinnerSeqPre (pid dexKey mktKey winKey : Pubkey) (c : Chain) (d m fW : ChainAcct)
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
  magic : D1.magic = MAGIC_DEX ∧ M1.magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO
  linked : M1.dex = dexKey ∧ (PortfolioHeader.readBytes fW.data).dex = dexKey
  active1 : M1.status = STATUS_ACTIVE
  idxLt : idxW.toNat < 8
  first : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes fW.data j).marketId ≠ M1.marketId
  target : let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    L.active ≠ 0 ∧ L.marketId = M1.marketId ∧ L.market = mktKey ∧
    L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0
  funded1 : PoolOrFrontFunded M1
  fits1 : PayoutFits D1 M1 (PortfolioHeader.readBytes fW.data)
    (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl

/-- Structured permissionless live-market realization sequence for a flat winner: retains the
exact `CompiledTxSeq` of Op 10 (`RefreshLeg`, `signers = []`) dispatches over `losers` followed by
`winKey`, conditional on `pre.funded1 : PoolOrFrontFunded M1`. -/
theorem permissionless_live_realize_flat_winner_exact_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {pid dexKey mktKey winKey : Pubkey} {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market}
    {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : FlatWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
      ChainDataBounded cFinal ∧ cFinal.slot = c.slot ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      d'.owner = pid ∧ m'.owner = pid ∧ fW'.owner = pid ∧
      d'.data.size = Dex.size.toNat ∧ m'.data.size = Market.size.toNat ∧
      fW'.data.size = portfolioLayout.totalSize.toNat ∧
      Dex.readBytes d'.data = realizeD D1 M1 L.posPnl ∧
      Market.readBytes m'.data = realizeM M1 L.posPnl ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      PortfolioHeader.readBytes fW'.data = { H with capital := H.capital + L.posPnl } ∧
      portfolioLayout.readSlotBytes fW'.data idxW.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ idxW.toNat →
        portfolioLayout.readSlotBytes fW'.data j = portfolioLayout.readSlotBytes fW.data j) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ winKey → k ∉ losers.map Prod.fst →
        cFinal.accts k = c.accts k := by
  obtain ⟨c1, d1, m1, hTr1, hc1, hSlot1, hd1, hm1, od1, om1, sd1, sm1, rd1, rm1, hFr1⟩ :=
    refresh_losers_exact_trace pid dexKey mktKey pre.hdm pre.hLosers pre.hc pre.hd pre.hm
      ⟨pre.owner.1, pre.owner.2.1⟩ ⟨pre.size.1, pre.size.2.1⟩ rfl rfl
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey pre.hWNeD pre.hWNeM pre.hWNotL).trans pre.hfW
  have hDistW : [dexKey, mktKey, winKey].Nodup := by simp [pre.hdm, pre.hWNeD.symm, pre.hWNeM.symm]
  have hBW : AgaveTxBounds c1 (op17Metas dexKey mktKey winKey) [] refreshIx :=
    bounds_of_cdb c1 _ _ hc1 (by simp [op17Metas]) (by decide)
  obtain ⟨tW, hDispW, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, om2, ofW2, sd2, sm2, sfW2,
      rd2, rm2, rh2, rl2, ro2⟩, hFr2⟩ :=
    op10_refreshWinner_flat_funded_constructive c1 pid dexKey mktKey winKey d1 m1 fW hBW hDistW
      hd1 hm1 hfW1 ⟨od1, om1, pre.owner.2.2⟩ ⟨sd1, sm1, pre.size.2.2⟩
      ⟨(congrArg Dex.magic rd1).trans pre.magic.1, (congrArg Market.magic rm1).trans pre.magic.2.1,
        pre.magic.2.2⟩ ⟨(congrArg Market.dex rm1).trans pre.linked.1, pre.linked.2⟩
      ((congrArg Market.status rm1).trans pre.active1) idxW pre.idxLt (rm1 ▸ pre.first)
      (rm1 ▸ pre.target) (rm1 ▸ pre.funded1) (rd1 ▸ rm1 ▸ pre.fits1)
  let c2 := commitTx c1 (op17Metas dexKey mktKey winKey) [] tW
  have hStepW := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.refreshLeg) hBW hDispW rfl (by decide) (by decide)
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hM2 : Market.readBytes m2.data =
      realizeM M1 (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl := by
    simpa only [rm1] using rm2
  exact ⟨c2, d2, m2, fW2, hTr1.append (.cons hStepW (.nil c2)), hc2, hSlot1, hd2, hm2, hfW2,
    od2, om2, ofW2, sd2.trans sd1, sm2.trans sm1, sfW2.trans pre.size.2.2,
    by simpa only [rd1, rm1] using rd2, hM2, hM2.symm ▸ pre.active1, rh2, rl2, ro2,
    fun k hkD hkM hkW hkL => (hFr2 k hkD hkM hkW).trans (hFr1 k hkD hkM hkL)⟩

/-- `AT` corollary of `permissionless_live_realize_flat_winner_exact_seq` (conditional on
`funded1 : PoolOrFrontFunded M1`, allowing `L.posPnl = 0` or `losers = []`). -/
theorem permissionless_live_realize_flat_winner_seq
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
    (magic : D1.magic = MAGIC_DEX ∧ M1.magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO)
    (linked : M1.dex = dexKey ∧ (PortfolioHeader.readBytes fW.data).dex = dexKey)
    (active1 : M1.status = STATUS_ACTIVE)
    (idxW : UInt64) (idxLt : idxW.toNat < 8)
    (first : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW.data j).marketId ≠ M1.marketId)
    (target : let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
      L.active ≠ 0 ∧ L.marketId = M1.marketId ∧ L.market = mktKey ∧
      L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0)
    (funded1 : PoolOrFrontFunded M1)
    (fits1 : PayoutFits D1 M1 (PortfolioHeader.readBytes fW.data)
      (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    ∃ cFinal d' m' fW',
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      ChainDataBounded cFinal ∧ cFinal.slot = c.slot ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      d'.owner = pid ∧ m'.owner = pid ∧ fW'.owner = pid ∧
      d'.data.size = Dex.size.toNat ∧ m'.data.size = Market.size.toNat ∧
      fW'.data.size = portfolioLayout.totalSize.toNat ∧
      Dex.readBytes d'.data = realizeD D1 M1 L.posPnl ∧
      Market.readBytes m'.data = realizeM M1 L.posPnl ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      PortfolioHeader.readBytes fW'.data = { H with capital := H.capital + L.posPnl } ∧
      portfolioLayout.readSlotBytes fW'.data idxW.toNat = zeroLeg ∧
      (∀ j, j < 8 → j ≠ idxW.toNat →
        portfolioLayout.readSlotBytes fW'.data j = portfolioLayout.readSlotBytes fW.data j) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ winKey → k ∉ losers.map Prod.fst →
        cFinal.accts k = c.accts k := by
  obtain ⟨cFinal, d', m', fW', hSeq, rest⟩ :=
    permissionless_live_realize_flat_winner_exact_seq
      ⟨hdm, hWNeD, hWNeM, hWNotL, hLosers, hc, hd, hm, hfW, owner, size, magic, linked,
        active1, idxLt, first, target, funded1, fits1⟩
  exact ⟨cFinal, d', m', fW', hSeq.toAT, rest⟩

/-- Positive-profit corollary (`0 < L.posPnl.toNat`): the permissionless Op 10 sequence strictly
increases the flat winner's free `capital` (`H.capital.toNat < H'.capital.toNat`) and frees the
slot to `zeroLeg`, conditional on `pre.funded1 : PoolOrFrontFunded M1`. -/
theorem permissionless_live_realize_flat_winner_pos_profit_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {pid dexKey mktKey winKey : Pubkey} {c : Chain} {d m fW : ChainAcct} {D1 : Dex} {M1 : Market}
    {losers : List (Pubkey × UInt64)} {idxW : UInt64}
    (pre : FlatWinnerSeqPre pid dexKey mktKey winKey c d m fW D1 M1 losers idxW)
    (hPos : 0 < (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl.toNat) :
    let H := PortfolioHeader.readBytes fW.data
    let L := portfolioLayout.readSlotBytes fW.data idxW.toNat
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers ++ [refreshStepSpec dexKey mktKey winKey]) c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      PortfolioHeader.readBytes fW'.data = { H with capital := H.capital + L.posPnl } ∧
      H.capital.toNat < (PortfolioHeader.readBytes fW'.data).capital.toNat ∧
      portfolioLayout.readSlotBytes fW'.data idxW.toNat = zeroLeg := by
  obtain ⟨cFinal, d', m', fW', hSeq, _, _, hd', hm', hfW', _, _, _, _, _, _, _, _, hAct,
      hH, hL, _, _⟩ := permissionless_live_realize_flat_winner_exact_seq pre
  refine ⟨cFinal, d', m', fW', hSeq, hd', hm', hfW', hAct, hH, ?_, hL⟩
  rw [hH]
  change (PortfolioHeader.readBytes fW.data).capital.toNat <
    ((PortfolioHeader.readBytes fW.data).capital +
      (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl).toNat
  rw [u64_add_toNat_noWrap pre.fits1.capital]
  omega

#print axioms refresh_losers_exact_trace
#print axioms refresh_losers_trace_exists
#print axioms permissionless_live_realize_flat_winner_exact_seq
#print axioms permissionless_live_realize_flat_winner_seq
#print axioms permissionless_live_realize_flat_winner_pos_profit_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerSeq."

end Percolator.Verify.TypedLiveWinnerSeq
