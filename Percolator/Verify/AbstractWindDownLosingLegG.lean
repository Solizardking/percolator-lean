import Percolator.Verify.AbstractWindDownLosingLegF

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for a small-loss open leg whose loss
    is fully absorbed by `posPnl + capital + lockedMm` (`shortfallOf = 0`). -/
theorem op10_refreshLeg_winddown_zero_shortfall_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
    (hsf0 : shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0)
    (hPbLe : (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl).toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
        (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
        minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
        (PortfolioHeader.readBytes f.data).capital)
      (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hCapDebLe : (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)).toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hTIns : (Dex.readBytes d.data).totalInsurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hPool : (Market.readBytes m.data).realizedPool.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hRes : (Dex.readBytes d.data).totalResidual.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    let loss := lossOf L0 M0
    let pb := minU loss L0.posPnl
    let fd := minU (loss - pb) H0.capital
    let ld := minU ((loss - pb) - fd) L0.lockedMm
    let capDeb := capDebOf L0 M0 H0
    let H1 := { H0 with capital := H0.capital - fd, totalLockedMm := H0.totalLockedMm - ld }
    let L1 := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl - pb } with
      lockedMm := L0.lockedMm - ld }
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = waterfallD D0 M0 pb 0 capDeb ∧
        Market.readBytes m'.data = waterfallM M0 pb 0 capDeb ∧
        PortfolioHeader.readBytes f'.data = syncH H1 L1 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL L1 M0.lastOracleSlot H1 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  have hBuf0 : bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0 := by simp [bufChargeOf, hsf0, minU]
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm, hlock, hcap⟩ := syncFits
  refine op10_refreshLeg_wd_core bounds distinct hd hm hf owner size magic linked winddown idxLt first
    ⟨active, marketId, marketKey⟩ _ _ (fun nM nI => syncH _ _ nM nI)
    (fun nM nI => syncL _ (Market.readBytes m.data).lastOracleSlot _ c.slot nM nI)
    fun _ _ _ pf clk c0 room => ?_
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_losing_win_run pf idxLt c.slot false c0 room winddown openLeg positive hLt
      (fun h => absurd hsf0 h) hPbLe hLdLe hCapDebLe (by simp [hBuf0])
      (by simpa [hBuf0] using hIns) (by simpa [hBuf0] using hTIns)
      (by simpa [hBuf0] using hPool) (by simpa [hBuf0] using hRes)
      hE1 hQm hDm hQi hDi hMm hIm hlock hcap
  exact ⟨sFin, nM, nI, hsf0 ▸ hSettle, hnM, hnI, hBuf0 ▸ cFin, by simpa only [syncL] using openLeg⟩

/-- Constructive `RefreshLeg(optFlag = 2, probeBankrupt)` in `STATUS_WINDDOWN`: marks the losing
    bankrupt leg (`bankruptMark := 1`, `lastRefreshSlot := c.slot`) via `Core.dispatch` without mutating
    dex, market, header, or sibling slots. -/
theorem op10_probeBankrupt_winddown_constructive (E : Pr) {dexKey mktKey pflKey : Pubkey}
    {c : Chain} {d m f : ChainAcct} {idx : UInt64}
    (cdb : ChainDataBounded c) (nd : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (da : Acc E.pid dexKey d f) (ma : MAcc E.pid dexKey m)
    (_winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data) (VW f) idx) :
    ∃ c' d' m' f', StpOp E IxOp.refreshLeg c c' ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts mktKey = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Market.readBytes m.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → c'.accts k = c.accts k :=
by
  obtain ⟨c', d', m', f', st, rest⟩ := op10_probeBankrupt_marks_leg E cdb nd hd hm hf da ma po
  exact ⟨c', d', m', f', st.1, rest⟩

/-- One solvent sibling leg refresh target for `RefreshLeg(optFlag = 0)`. -/
structure RefreshSol where
  mkt : Pubkey
  macct : ChainAcct
  idx : UInt64

/-- Header update after `RefreshLeg(optFlag = 0)` on `L` against `M`. -/
def nextSolH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  syncH H L (UInt64.ofNat (newMarginNat L M M.mmBps)) (UInt64.ofNat (newMarginNat L M M.imBps))

/-- Single-step preconditions for refreshing a non-losing solvent sibling leg in `STATUS_WINDDOWN`. -/
structure SolOk (pid dexKey : Pubkey) (c : Chain) (H : PortfolioHeader) (f : ChainAcct)
    (sol : RefreshSol) : Prop where
  hm : c.accts sol.mkt = some sol.macct
  ma : MAcc pid dexKey sol.macct
  wind : (Market.readBytes sol.macct.data).status = STATUS_WINDDOWN
  lt : sol.idx.toNat < 8
  first : ∀ j < sol.idx.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes sol.macct.data).marketId
  target : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.active ≠ 0 ∧ L.marketId = M.marketId ∧ L.market = sol.mkt ∧ L.side ≠ SIDE_FLAT ∧
      0 < L.rawBasis.toNat
  notLosing : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.entryK ≤ kSideOf L M
  fits : SyncFits (portfolioLayout.readSlotBytes f.data sol.idx.toNat) (Market.readBytes sol.macct.data) H

/-- Recursive preconditions over a sequence of solvent sibling `RefreshLeg(optFlag = 0)` steps. -/
def SolAllFit (pid dexKey : Pubkey) (c : Chain) (f : ChainAcct) : List RefreshSol → PortfolioHeader → Prop
  | [], _ => True
  | s :: ss, H =>
    SolOk pid dexKey c H f s ∧
      SolAllFit pid dexKey c f ss (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
        (Market.readBytes s.macct.data))

/-- Deterministic portfolio header after refreshing `sols` sequentially. -/
def foldSolH (f : ChainAcct) (H : PortfolioHeader) : List RefreshSol → PortfolioHeader
  | [] => H
  | s :: ss => foldSolH f (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
      (Market.readBytes s.macct.data)) ss

theorem stepsNOp_slot_eq {E : Pr} {op : UInt8} :
    ∀ {k : Nat} {a b : Chain}, StepsNOp E op k a b → b.slot = a.slot
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨_, h1, h2⟩ =>
    (stepsNOp_slot_eq h2).trans (by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h1
      rfl)

theorem stepsN_append (E : Pr) (op : UInt8) :
    ∀ n m a b c, StepsNOp E op n a b → StepsNOp E op m b c → StepsNOp E op (n + m) a c
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | n + 1, m, _, _, _, ⟨x, hx, h1⟩, h2 => by
    rw [Nat.add_right_comm]
    exact ⟨x, hx, stepsN_append E op n m x _ _ h1 h2⟩

/-- One `RefreshLeg(optFlag = 0)` step on a non-losing solvent sibling leg. -/
theorem refresh_sol_step (E : Pr) {dexKey pflKey : Pubkey} {c : Chain} {d f : ChainAcct}
    (sol : RefreshSol) (cdb : ChainDataBounded c) (nd : [dexKey, sol.mkt, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hs : SolOk E.pid dexKey c (PortfolioHeader.readBytes f.data) f sol) :
    let M0 := Market.readBytes sol.macct.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    ∃ c' d' m' f', (StpOp E IxOp.refreshLeg c c' ∧
      ExactTx E (op17Metas dexKey sol.mkt pflKey) refreshSolIx c c') ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts sol.mkt = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧
      Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
      PortfolioHeader.readBytes f'.data = nextSolH H0 L0 M0 ∧
      (∃ nM nI : UInt64, nM.toNat = newMarginNat L0 M0 M0.mmBps ∧
        nI.toNat = newMarginNat L0 M0 M0.imBps ∧
        portfolioLayout.readSlotBytes f'.data sol.idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI) ∧
      (∀ j, j < 8 → j ≠ sol.idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ sol.mkt → k ≠ pflKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (op17Metas dexKey sol.mkt pflKey) [] refreshSolIx :=
    bounds_of_cdb _ _ _ cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, nM, nI, ok, disp, hnM, hnI,
      ⟨d', m', f', hd', hm', hf', od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    op10_refreshLeg_winddown_nonlosing_constructive c E.pid dexKey sol.mkt pflKey d sol.macct f bd nd
      hd hs.hm hf ⟨da.dOwn, hs.ma.own, da.fOwn⟩ ⟨da.dSize, hs.ma.size, da.fSize⟩
      ⟨da.dMagic, hs.ma.magic, da.fMagic⟩ ⟨hs.ma.dex, da.fDex⟩ hs.wind sol.idx hs.lt hs.first
      hs.target hs.notLosing hs.fits
  have eNm : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).mmBps) = nM :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnM ▸ nM.toNat_lt), hnM])
  have eNi : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).imBps) = nI :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnI ▸ nI.toNat_lt), hnI])
  refine ⟨_, d', m', f', ⟨⟨agaveStep_of_dispatch_ok bd disp (by simp), _, _, t, bd, by decide, by decide,
      disp, rfl⟩, ⟨t, bd, disp, rfl⟩⟩, cdb_update3 cdb hd hs.hm hf hd' hm' hf' sd sm sf fr, hd', hm', hf',
    ⟨od, ofp, sd.trans da.dSize, sf.trans da.fSize, rd ▸ da.dMagic, rh ▸ da.fMagic, rh ▸ da.fDex⟩,
    ⟨om, sm.trans hs.ma.size, rm ▸ hs.ma.magic, rm ▸ hs.ma.dex, rm ▸ hs.wind ▸ Or.inr rfl⟩,
    rd, rm, ?_, ⟨nM, nI, hnM, hnI, rs⟩, sib, rfl, fr⟩
  rw [rh, nextSolH, eNm, eNi]

private theorem SolOk.congr {pid dexKey : Pubkey} {c c' : Chain} {H : PortfolioHeader} {f f' : ChainAcct}
    {sol : RefreshSol} (hs : SolOk pid dexKey c H f sol) (hm : c'.accts sol.mkt = c.accts sol.mkt)
    (hsame : portfolioLayout.readSlotBytes f'.data sol.idx.toNat = portfolioLayout.readSlotBytes f.data sol.idx.toNat)
    (hact : ∀ j < 8,
        (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) :
    SolOk pid dexKey c' H f' sol :=
  ⟨hm.trans hs.hm, hs.ma, hs.wind, hs.lt, fun j hj =>
      (hs.first j hj).elim (fun h0 => Or.inl ((hact j (Nat.lt_trans hj hs.lt)).1.trans h0))
        (fun hne => Or.inr ((hact j (Nat.lt_trans hj hs.lt)).2.symm ▸ hne)),
    by simpa only [hsame] using hs.target, by simpa only [hsame] using hs.notLosing,
    by simpa only [hsame] using hs.fits⟩

theorem SolAllFit.lt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H → ∀ s ∈ sols, s.idx.toNat < 8
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: _ss, _, ⟨h0, hRest⟩, s', hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h0.lt) (SolAllFit.lt_of_mem hRest s')

theorem SolAllFit.hm_mkt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H →
      ∀ s ∈ sols, c.accts s.mkt = some s.macct ∧
        (portfolioLayout.readSlotBytes f.data s.idx.toNat).market = s.mkt
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: _ss, _, ⟨h0, hRest⟩, s', hm =>
    (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨h0.hm, h0.target.2.2.1⟩) (SolAllFit.hm_mkt_of_mem hRest s')

theorem SolAllFit.congr {pid dexKey : Pubkey} {c c' : Chain} {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      SolAllFit pid dexKey c f sols H →
      (∀ s ∈ sols, s.idx.toNat < 8 →
        c'.accts s.mkt = c.accts s.mkt ∧
        portfolioLayout.readSlotBytes f'.data s.idx.toNat = portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      (∀ j < 8, (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) →
      SolAllFit pid dexKey c' f' sols H
  | [], _, _, _, _ => trivial
  | s :: ss, _, ⟨h0, hRest⟩, hMems, hAct => by
    have hPair := hMems s (List.mem_cons_self ..) h0.lt
    refine ⟨SolOk.congr h0 hPair.1 hPair.2 hAct, ?_⟩
    rw [hPair.2]
    exact SolAllFit.congr ss _ hRest (fun s' hs' => hMems s' (List.mem_cons_of_mem _ hs')) hAct

theorem foldSolH_congr {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      (∀ s ∈ sols, portfolioLayout.readSlotBytes f'.data s.idx.toNat =
        portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      foldSolH f' H sols = foldSolH f H sols
  | [], _, _ => rfl
  | s :: ss, _, hSame => by
    dsimp only [foldSolH]
    rw [hSame s (List.mem_cons_self ..)]
    exact foldSolH_congr ss _ (fun s' hs' => hSame s' (List.mem_cons_of_mem _ hs'))

theorem nodup_cons3_head {α : Type} {a b c : α} {xs : List α} (h : (a :: b :: c :: xs).Nodup) :
    [a, c, b].Nodup ∧ (a :: b :: xs).Nodup ∧ c ≠ a ∧ c ≠ b ∧ c ∉ xs := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at h ⊢
  rcases h with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
  exact ⟨⟨⟨h2, h1⟩, Ne.symm h4, trivial, List.nodup_nil⟩, ⟨⟨h1, h3⟩, h5, h7⟩, Ne.symm h2, Ne.symm h4, h6⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
