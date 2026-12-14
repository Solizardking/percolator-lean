import Percolator.Verify.TypedLiveWinnerLoser
import Percolator.Verify.TypedExactTrace
import LeanSVM.Verify.Hygiene

/-!
Inductive solvent-loser batch specification (`SolventLosersReady`) and permissionless compiled
Op 10 (`RefreshLeg`, `signers = []`) trace lemmas (`refresh_losers_exact_trace` retaining exact
`CompiledTxSeq` dispatches, opcodes, commits, and empty signer lists, plus `AT` corollary).
-/

namespace Percolator.Verify.TypedLiveWinnerLosersSeq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedLiveWinnerLoser
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3)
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

/-- Descriptor for one permissionless compiled Op 10 `RefreshLeg` transaction (`signers = []`). -/
def refreshStepSpec (dexKey mktKey pflKey : Pubkey) :
    List TxAccMeta × List Pubkey × ByteArray × UInt8 :=
  (op17Metas dexKey mktKey pflKey, [], refreshIx, IxOp.refreshLeg)

/-- Ordered list of permissionless Op 10 descriptors for refreshing `losers`. -/
def refreshLosersSteps (dexKey mktKey : Pubkey) (losers : List (Pubkey × UInt64)) :
    List (List TxAccMeta × List Pubkey × ByteArray × UInt8) :=
  losers.map fun p => refreshStepSpec dexKey mktKey p.1

/-- Structured permissionless Op 10 (`RefreshLeg`, `signers = []`) trace over an arbitrary finite
list of distinct solvent losing legs, retaining exact `Core.dispatch` equations, opcodes,
`commitTx` intermediate states, and `signers = []` for every transaction. -/
theorem refresh_losers_exact_trace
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
    ∃ c' d' m',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (refreshLosersSteps dexKey mktKey losers) c c' ∧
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
      exact ⟨c, d, m, .nil c, hc, rfl, hd, hm, owner.1, owner.2, size.1, size.2, hD, hM,
        fun _ _ _ _ => rfl⟩
  | cons entry rest ih =>
    rcases hReady with _ | ⟨hNeD, hNeM, hFresh, hLookup, hOwn, hSz, hRec, hLoss, hBurnAll, hTail⟩
    rename_i pflKey idx f
    have hDist : [dexKey, mktKey, pflKey].Nodup := by simp [hdm, hNeD.symm, hNeM.symm]
    have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx :=
      bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
    obtain ⟨t, hDisp, ⟨d1, m1, f1, hd1, hm1, hf1, od1, om1, _, sd1, sm1, sf1, rd1, rm1, _, _, _, _⟩,
        hFr1⟩ :=
      op10_refreshLoser_solvent_constructive c pid dexKey mktKey pflKey d m f hB hDist hd hm hLookup
        ⟨owner.1, owner.2, hOwn⟩ ⟨size.1, size.2, hSz⟩ idx (hRec.toAccounts hD hM)
        (hM.symm ▸ hLoss) (hM.symm ▸ hBurnAll)
    obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 = commitTx c (op17Metas dexKey mktKey pflKey) [] t := ⟨_, rfl⟩
    rw [← hc1Eq] at hd1 hm1 hf1 hFr1
    have hStep1 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) (op := IxOp.refreshLeg)
      hB hDisp hc1Eq (by decide) (by decide)
    have hc1 : ChainDataBounded c1 := cdb_update3 hc hd hm hLookup hd1 hm1 hf1 sd1 sm1 sf1 hFr1
    have hTail1 := hTail.congr_chain fun k hk =>
      hFr1 k (fun eq => hTail_ne_dex hTail (eq ▸ hk)) (fun eq => hTail_ne_mkt hTail (eq ▸ hk))
        (fun eq => hFresh (eq ▸ hk))
    obtain ⟨c2, d2, m2, hTr2, hc2, hSlot2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2, hFr2⟩ :=
      ih hTail1 hc1 hd1 hm1 ⟨od1, om1⟩ ⟨sd1.trans size.1, sm1.trans size.2⟩
        (by simpa only [hD, hM] using rd1) (by simpa only [hM] using rm1)
    refine ⟨c2, d2, m2, .cons hStep1 hTr2, hc2, hSlot2.trans (hc1Eq ▸ rfl), hd2, hm2, od2, om2,
      sd2, sm2, rd2, rm2, fun k hkD hkM hkL =>
      (hFr2 k hkD hkM (fun hm' => hkL (by simp [hm']))).trans
        (hFr1 k hkD hkM (fun eq => hkL (by simp [eq])))⟩
where
  hTail_ne_dex {pid dexKey mktKey : Pubkey} {c : Chain} {D Dend : Dex} {M Mend : Market}
      {ls : List (Pubkey × UInt64)} (h : SolventLosersReady pid dexKey mktKey c D M ls Dend Mend) :
      dexKey ∉ ls.map Prod.fst := by
    induction h with
    | nil => simp
    | cons hNeD _ _ _ _ _ _ _ _ _ ih => simp [Ne.symm hNeD, ih]
  hTail_ne_mkt {pid dexKey mktKey : Pubkey} {c : Chain} {D Dend : Dex} {M Mend : Market}
      {ls : List (Pubkey × UInt64)} (h : SolventLosersReady pid dexKey mktKey c D M ls Dend Mend) :
      mktKey ∉ ls.map Prod.fst := by
    induction h with
    | nil => simp
    | cons _ hNeM _ _ _ _ _ _ _ _ ih => simp [Ne.symm hNeM, ih]

/-- Permissionless Op 10 (`RefreshLeg`, `signers = []`) `AT` trace corollary over an arbitrary
finite list of distinct solvent losing legs. -/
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
  obtain ⟨c', d', m', hSeq, rest⟩ :=
    refresh_losers_exact_trace pid dexKey mktKey hdm hReady hc hd hm owner size hD hM
  exact ⟨c', d', m', hSeq.toAT, rest⟩

#print axioms refresh_losers_exact_trace
#print axioms refresh_losers_trace_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerLosersSeq."

end Percolator.Verify.TypedLiveWinnerLosersSeq
