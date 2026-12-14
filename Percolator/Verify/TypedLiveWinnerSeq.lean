import Percolator.Verify.TypedLiveWinnerLoser
import Percolator.Verify.TypedLiveWinnerFlat
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Permissionless multi-transaction live-market realization sequences on `AccountDb`
(`ProgramAgaveTrace` over compiled `Core.dispatch` Op 10 `RefreshLeg`, `signers = []`).

Starting from a `STATUS_ACTIVE` state where a winner's `posPnl > 0` may initially be deferred
(`realizedPool + frontAvail < totalPosPnl`), refreshing the solvent losing leg(s) funds
`realizedPool`, after which refreshing the winner's leg realizes full `posPnl` into `capital`.
-/

namespace Percolator.Verify.TypedLiveWinnerSeq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerLoser
open Percolator.Verify.TypedLiveWinnerFlat
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3 agaveStep_of_dispatch_ok)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- Pure record-level counterpart of `RefreshAccounts`, parameterized directly by `(D, M)`. -/
structure RefreshRecords (dexKey mktKey : Pubkey) (D : Dex) (M : Market) (f : ChainAcct)
    (i : UInt64) : Prop where
  magic : D.magic = MAGIC_DEX ∧ M.magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : M.dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  index : i.toNat < 8
  first : ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ M.marketId
  target : (portfolioLayout.readSlotBytes f.data i.toNat).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).marketId = M.marketId ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).market = mktKey
  side : (portfolioLayout.readSlotBytes f.data i.toNat).side ≠ SIDE_FLAT
  risk : 0 < (portfolioLayout.readSlotBytes f.data i.toNat).rawBasis.toNat
  live : LiveMarket M (portfolioLayout.readSlotBytes f.data i.toNat)
  nonbankrupt : legShortfallNat (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) M = 0
  fits : LiveFits D M (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat)

theorem RefreshRecords.toAccounts {dexKey mktKey : Pubkey} {d m f : ChainAcct} {i : UInt64}
    {D : Dex} {M : Market} (hD : Dex.readBytes d.data = D) (hM : Market.readBytes m.data = M)
    (h : RefreshRecords dexKey mktKey D M f i) : RefreshAccounts dexKey mktKey d m f i := by
  subst hD
  subst hM
  exact ⟨h.magic, h.linked, h.index, h.first, h.target, h.side, h.risk, h.live, h.nonbankrupt, h.fits⟩

/-- Inductive specification of a finite list of distinct solvent losing portfolios on `c`,
recording the exact post-refresh `(D_end, M_end)` after settling all of them into `R_m`. -/
inductive SolventLosersReady (pid dexKey mktKey : Pubkey) (c : Chain) :
    Dex → Market → List (Pubkey × UInt64) → Dex → Market → Prop where
  | nil (D : Dex) (M : Market) : SolventLosersReady pid dexKey mktKey c D M [] D M
  | cons {D Dend : Dex} {Mcur Mfin : Market} {pflKey : Pubkey} {idx : UInt64}
      {f : ChainAcct} {rest : List (Pubkey × UInt64)}
      (hNeD : pflKey ≠ dexKey) (hNeM : pflKey ≠ mktKey) (hFresh : pflKey ∉ rest.map Prod.fst)
      (hLookup : c.accts pflKey = some f)
      (hOwn : f.owner = pid) (hSz : f.data.size = portfolioLayout.totalSize.toNat)
      (hRec : RefreshRecords dexKey mktKey D Mcur f idx)
      (hLoss : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) Mcur <
        (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
      (hBurnAll : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
        legLossNat (portfolioLayout.readSlotBytes f.data idx.toNat) Mcur)
      (hTail : SolventLosersReady pid dexKey mktKey c
        (solventD D (PortfolioHeader.readBytes f.data)
          (portfolioLayout.readSlotBytes f.data idx.toNat) Mcur)
        (solventM (PortfolioHeader.readBytes f.data)
          (portfolioLayout.readSlotBytes f.data idx.toNat) Mcur)
        rest Dend Mfin) :
      SolventLosersReady pid dexKey mktKey c D Mcur ((pflKey, idx) :: rest) Dend Mfin

private theorem SolventLosersReady.congr_chain {pid dexKey mktKey : Pubkey} {c c' : Chain}
    {D Dend : Dex} {M Mend : Market} {losers : List (Pubkey × UInt64)}
    (h : SolventLosersReady pid dexKey mktKey c D M losers Dend Mend)
    (hEq : ∀ k ∈ losers.map Prod.fst, c'.accts k = c.accts k) :
    SolventLosersReady pid dexKey mktKey c' D M losers Dend Mend := by
  induction h with
  | nil D M => exact .nil D M
  | cons hNeD hNeM hFresh hLookup hOwn hSz hRec hLoss hBurnAll _ ih =>
    have hHead : c'.accts _ = some _ := (hEq _ (by simp)).trans hLookup
    exact .cons hNeD hNeM hFresh hHead hOwn hSz hRec hLoss hBurnAll
      (ih fun k hk => hEq k (by simp [hk]))

/-- Permissionless Op 10 (`RefreshLeg`, `signers = []`) trace over an arbitrary finite list
of distinct solvent losing legs, accumulating their losses into `R_m` while keeping
`status = STATUS_ACTIVE` and leaving all non-loser accounts untouched. -/
theorem refresh_losers_trace_exists
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (pid dexKey mktKey : Pubkey) (hdm : dexKey ≠ mktKey)
    {c : Chain} {d m : ChainAcct} {D Dend : Dex} {M Mend : Market}
    {losers : List (Pubkey × UInt64)}
    (hReady : SolventLosersReady pid dexKey mktKey c D M losers Dend Mend)
    (hc : ChainDataBounded c) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (owner : d.owner = pid ∧ m.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat)
    (hD : Dex.readBytes d.data = D) (hM : Market.readBytes m.data = M) :
    ∃ c' d' m', AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' ∧
      ChainDataBounded c' ∧ c'.slot = c.slot ∧
      c'.accts dexKey = some d' ∧ c'.accts mktKey = some m' ∧
      d'.owner = pid ∧ m'.owner = pid ∧
      d'.data.size = Dex.size.toNat ∧ m'.data.size = Market.size.toNat ∧
      Dex.readBytes d'.data = Dend ∧ Market.readBytes m'.data = Mend ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ losers.map Prod.fst → c'.accts k = c.accts k := by
  induction losers generalizing c d m D M with
  | nil =>
    cases hReady with
    | nil =>
      exact ⟨c, d, m, .refl c, hc, rfl, hd, hm, owner.1, owner.2, size.1, size.2, hD, hM,
        fun _ _ _ _ => rfl⟩
  | cons entry rest ih =>
    rcases hReady with _ | ⟨hNeD, hNeM, hFresh, hLookup, hOwn, hSz, hRec, hLoss, hBurnAll, hTail⟩
    rename_i pflKey idx f
    have hDist : [dexKey, mktKey, pflKey].Nodup := by
      simp [hdm, hNeD.symm, hNeM.symm]
    have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx :=
      bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
    have hAcc := hRec.toAccounts hD hM
    obtain ⟨t, hDisp, ⟨d1, m1, f1, hd1, hm1, hf1, od1, om1, _, sd1, sm1, sf1, rd1, rm1, _, _, _, _⟩,
        hFr1⟩ :=
      op10_refreshLoser_solvent_constructive c pid dexKey mktKey pflKey d m f hB hDist hd hm hLookup
        ⟨owner.1, owner.2, hOwn⟩ ⟨size.1, size.2, hSz⟩ idx hAcc (hM.symm ▸ hLoss) (hM.symm ▸ hBurnAll)
    obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 = commitTx c (op17Metas dexKey mktKey pflKey) [] t := ⟨_, rfl⟩
    rw [← hc1Eq] at hd1 hm1 hf1 hFr1
    have hStep1 : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c1 :=
      .single (hc1Eq ▸ agaveStep_of_dispatch_ok hB hDisp (by simp))
    have hc1 : ChainDataBounded c1 := cdb_update3 hc hd hm hLookup hd1 hm1 hf1 sd1 sm1 sf1 hFr1
    have hTail1 := hTail.congr_chain fun k hk =>
      hFr1 k (by
        intro eq
        subst eq
        exact hTail_ne_dex hTail hk) (by
        intro eq
        subst eq
        exact hTail_ne_mkt hTail hk) (fun eq => hFresh (eq ▸ hk))
    have hD1 : Dex.readBytes d1.data =
        solventD D (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx.toNat) M := by
      simpa only [hD, hM] using rd1
    have hM1 : Market.readBytes m1.data =
        solventM (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx.toNat) M := by
      simpa only [hM] using rm1
    obtain ⟨c2, d2, m2, hTr2, hc2, hSlot2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2, hFr2⟩ :=
      ih hTail1 hc1 hd1 hm1 ⟨od1, om1⟩ ⟨sd1.trans size.1, sm1.trans size.2⟩ hD1 hM1
    refine ⟨c2, d2, m2, hStep1.trans hTr2, hc2, hSlot2.trans (hc1Eq ▸ rfl), hd2, hm2, od2, om2,
      sd2, sm2, rd2, rm2, ?_⟩
    intro k hkD hkM hkL
    have hkP : k ≠ pflKey := fun eq => hkL (by simp [eq])
    have hkR : k ∉ rest.map Prod.fst := fun hm' => hkL (by simp [hm'])
    exact (hFr2 k hkD hkM hkR).trans (hFr1 k hkD hkM hkP)
where
  hTail_ne_dex {pid dexKey mktKey : Pubkey} {c : Chain} {D Dend : Dex} {M Mend : Market}
      {ls : List (Pubkey × UInt64)} (h : SolventLosersReady pid dexKey mktKey c D M ls Dend Mend) :
      dexKey ∉ ls.map Prod.fst := by
    induction h with
    | nil => simp
    | cons hNeD _ _ _ _ _ _ _ _ _ ih =>
      simp [Ne.symm hNeD, ih]
  hTail_ne_mkt {pid dexKey mktKey : Pubkey} {c : Chain} {D Dend : Dex} {M Mend : Market}
      {ls : List (Pubkey × UInt64)} (h : SolventLosersReady pid dexKey mktKey c D M ls Dend Mend) :
      mktKey ∉ ls.map Prod.fst := by
    induction h with
    | nil => simp
    | cons _ hNeM _ _ _ _ _ _ _ _ ih =>
      simp [Ne.symm hNeM, ih]

/-- Permissionless live-market realization sequence for a flat winner (`posPnl > 0`),
even when initially deferred (`M0.realizedPool + frontAvail M0 < M0.totalPosPnl`):
refreshing all solvent losing legs via compiled Op 10 (`RefreshLeg`) funds `R_m`, and
refreshing the winner via compiled Op 10 turns `posPnl` into `capital' = capital + posPnl`
on `STATUS_ACTIVE` and frees the winner's leg slot to `zeroLeg`. -/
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
  obtain ⟨c1, d1, m1, hTr1, hc1, hSlot1, hd1, hm1, od1, om1, sd1, sm1, rd1, rm1, hFr1⟩ :=
    refresh_losers_trace_exists pid dexKey mktKey hdm hLosers hc hd hm ⟨owner.1, owner.2.1⟩
      ⟨size.1, size.2.1⟩ rfl rfl
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey hWNeD hWNeM hWNotL).trans hfW
  have hDistW : [dexKey, mktKey, winKey].Nodup := by simp [hdm, hWNeD.symm, hWNeM.symm]
  have hBW : AgaveTxBounds c1 (op17Metas dexKey mktKey winKey) [] refreshIx :=
    bounds_of_cdb c1 _ _ hc1 (by simp [op17Metas]) (by decide)
  obtain ⟨tW, hDispW, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, om2, ofW2, sd2, sm2, sfW2,
      rd2, rm2, rh2, rl2, ro2⟩, hFr2⟩ :=
    op10_refreshWinner_flat_funded_constructive c1 pid dexKey mktKey winKey d1 m1 fW hBW hDistW
      hd1 hm1 hfW1 ⟨od1, om1, owner.2.2⟩ ⟨sd1, sm1, size.2.2⟩
      ⟨(congrArg Dex.magic rd1).trans magic.1, (congrArg Market.magic rm1).trans magic.2.1, magic.2.2⟩
      ⟨(congrArg Market.dex rm1).trans linked.1, linked.2⟩
      ((congrArg Market.status rm1).trans active1) idxW idxLt (rm1 ▸ first) (rm1 ▸ target)
      (rm1 ▸ funded1) (rd1 ▸ rm1 ▸ fits1)
  let c2 := commitTx c1 (op17Metas dexKey mktKey winKey) [] tW
  have hStepW : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 :=
    .single (agaveStep_of_dispatch_ok hBW hDispW (by simp))
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hM2 : Market.readBytes m2.data = realizeM M1 (portfolioLayout.readSlotBytes fW.data idxW.toNat).posPnl := by
    simpa only [rm1] using rm2
  refine ⟨c2, d2, m2, fW2, hTr1.trans hStepW, hc2, hSlot1, hd2, hm2, hfW2, od2, om2, ofW2,
    sd2.trans sd1, sm2.trans sm1, sfW2.trans size.2.2, by simpa only [rd1, rm1] using rd2, hM2,
    hM2.symm ▸ active1, rh2, rl2, ro2, ?_⟩
  intro k hkD hkM hkW hkL
  exact (hFr2 k hkD hkM hkW).trans (hFr1 k hkD hkM hkL)

#print axioms refresh_losers_trace_exists
#print axioms permissionless_live_realize_flat_winner_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerSeq."

end Percolator.Verify.TypedLiveWinnerSeq
