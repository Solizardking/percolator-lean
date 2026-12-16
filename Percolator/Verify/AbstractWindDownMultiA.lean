/-
  Percolator.Verify.AbstractWindDownMulti -- wind-down Part 2 over the compiled permissionless `Core.dispatch`:
  (1) final-claimant `ClaimResolved` sweep and all-claimants exit (`Σ claim ≤ totalPosPnl`),
  (2) `RefreshLeg` `probeBankrupt` (`optFlag = 2`, opcode `IxOp.refreshLeg = 10`) marks a bankrupt leg and a `k`-step
  sequence marks every bankrupt leg of a portfolio, so multi-bankrupt portfolios cannot deadlock during the
  permissionless probe sequence.
-/
import Percolator.Verify.AbstractWindDownComplete
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedSequentialShortfall
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownMulti
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts TxBuilderAuto
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open Percolator.Core.Kernels.Specs TypedSequentialShortfall
/-- Leg view ignoring the two fields a `probeBankrupt` stamp writes. -/
def LegV (l : Leg) : Leg := { l with bankruptMark := 0, lastRefreshSlot := 0 }
/-- Per-probe preconditions on a leg view `V`: first-match scan, target leg and the bankruptcy loss bound. -/
structure Pk (mktKey : Pubkey) (M : Market) (H : PortfolioHeader) (V : Nat → Leg) (idx : UInt64) : Prop where
  lt : idx.toNat < 8
  first : ∀ j < idx.toNat, (V j).active = 0 ∨ (V j).marketId ≠ M.marketId
  target : (V idx.toNat).active ≠ 0 ∧ (V idx.toNat).marketId = M.marketId ∧ (V idx.toNat).market = mktKey ∧
    (V idx.toNat).side ≠ SIDE_FLAT ∧ 0 < (V idx.toNat).rawBasis
  loss : let l := V idx.toNat
    let k := if l.side == SIDE_LONG then M.kLong else M.kShort
    k < l.entryK ∧ l.posPnl.toNat + H.capital.toNat + l.lockedMm.toNat <
      min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat)
theorem Pk.raw {mktKey : Pubkey} {M : Market} {H : PortfolioHeader} {idx : UInt64} (S : Nat → Leg)
    (p : Pk mktKey M H (fun j => LegV (S j)) idx) : Pk mktKey M H S idx := ⟨p.lt, p.first, p.target, p.loss⟩
theorem LegV_stamp (l : Leg) (a : UInt8) (b : UInt64) :
    LegV { l with bankruptMark := a, lastRefreshSlot := b } = LegV l := rfl
theorem Pk.congr {mktKey : Pubkey} {M : Market} {H H' : PortfolioHeader} {V V' : Nat → Leg} {idx : UInt64}
    (p : Pk mktKey M H V idx) (hv : ∀ j < 8, V' j = V j) (hh : H' = H) : Pk mktKey M H' V' idx := by
  subst hh
  refine ⟨p.lt, fun j hj => ?_, ?_, ?_⟩
  · have := p.lt
    rw [hv j (by omega)]
    exact p.first j hj
  · rw [hv _ p.lt]
    exact p.target
  · rw [hv _ p.lt]
    exact p.loss
/-- Strong compiled `probeBankrupt` (`RefreshLeg`, `optFlag = 2`): stamps only the target leg's `bankruptMark` and
`lastRefreshSlot`, while dex, market, portfolio header and every sibling slot are unchanged in all decoded fields. -/
theorem probe_strong (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data) idx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) = .ok () t ∧
      let post := commitTx c (probeMetas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = Market.readBytes m.data ∧
        PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = { portfolioLayout.readSlotBytes f.data idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot } ∧
        ∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨idxLt, first, target, loss⟩ := po
  let S := exitSetup (ix := probeIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  let lp := Core.Kernels.legPtrAt (S.slots.dataPtr 2) idx
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  obtain ⟨clk, clock, clockFrame, spr⟩ := clock_sample S.slots
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨lossV, ls, runLoss, hLoss, lossFrame⟩ := ceil_sat_run (a := L.rawBasis) (b := L.entryK - k)
    (d := POS_SCALE * K_SCALE) (by decide) (show 8 ≤ clk.stackSp.toNat ∧ _ from spr ▸ by decide)
  obtain ⟨cL, _⟩ := rd ls (clockFrame.trans_same lossFrame)
  have available : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLoss.symm ▸ loss.2
  have enough1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans available lossV.toNat_lt)
  have enough2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 :=
    u64_add_toNat_noWrap enough1 ▸ Nat.lt_trans available lossV.toNat_lt
  have greater : L.posPnl + H.capital + L.lockedMm < lossV := UInt64.lt_iff_toNat_lt.mpr
    (u64_add_toNat_noWrap enough2 ▸ u64_add_toNat_noWrap enough1 ▸ available)
  have opt : loadU8 (ixSlice S.slots).ptr 1 clk = .ok 2 clk := (loadU8_ok_iff ..).mpr
    ⟨((clockFrame.readU8_outside S.slots.ixSpanValid (S.slots.ixSlice_len_toNat ▸ by decide) (by simp)).trans
      (S.ixByte 1 (by decide))).symm, rfl⟩
  let sMark := ls.writeU8 (lp + Leg.bankruptMarkOff) 1
  let sStamp := sMark.writeU64 (lp + Leg.lastRefreshSlotOff) c.slot
  have kTail : (Leg.get_entryK lp >>= fun entryK => do
      SolanaM.require (decide (entryK > k)) PErr.positionHealthy
      let loss ← Core.Kernels.mulDiv64CeilSat L.rawBasis (entryK - k) (POS_SCALE * K_SCALE)
      let __do_lift ← Leg.get_posPnl lp
      let __do_lift_1 ← PortfolioHeader.get_capital (S.slots.dataPtr 2)
      let avail1 ← checkedAdd64 __do_lift __do_lift_1
      let __do_lift ← Leg.get_lockedMm lp
      let availTot ← checkedAdd64 avail1 __do_lift
      SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
      Leg.set_bankruptMark lp 1
      Leg.set_lastRefreshSlot lp c.slot) clk = .ok () sStamp :=
    bind_step (fieldRun Leg.entryK c0.rl) <| bind_step (guard (decide_eq_true loss.1)) <| bind_step runLoss <|
    bind_step (fieldRun Leg.posPnl cL.rl) <| bind_step (fieldRun PortfolioHeader.capital cL.rh) <|
    bind_step (checkedAdd64_succeeds L.posPnl H.capital ls enough1) <| bind_step (fieldRun Leg.lockedMm cL.rl) <|
    bind_step (checkedAdd64_succeeds _ _ ls enough2) (bind_step (guard (decide_eq_true greater)) rfl)
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () sStamp := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) <|
      bind_step clock <| scan _ _ ?_
    refine bind_step opt <| bind_step (fieldRun Leg.side c0.rl) <| bind_step (fieldRun Leg.rawBasis c0.rl) <|
      bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1, decide_eq_true target.2.2.2.2⟩)) ?_
    by_cases hs : (L.side == SIDE_LONG) = true
    · rw [ite_eq_left hs]
      exact bind_step ((Market.get_kLong_ok_iff ..).mpr
        ⟨(ite_eq_left hs : k = _).trans (congrArg Market.kLong c0.rm.symm), rfl⟩) kTail
    · rw [ite_eq_right hs]
      exact bind_step ((Market.get_kShort_ok_iff ..).mpr
        ⟨(ite_eq_right hs : k = _).trans (congrArg Market.kShort c0.rm.symm), rfl⟩) kTail
  obtain ⟨readMark, writeMark⟩ := Leg.read_after_set_bankruptMark lp 1 ls sMark (pf.leg idxLt).vl rfl
  obtain ⟨readStamp, writeStamp⟩ := Leg.read_after_set_lastRefreshSlot lp c.slot sMark sStamp (pf.leg idxLt).vl rfl
  have c3 := (cL.wL (pf.leg idxLt) (by decide) (by decide) (show Leg.read sMark lp = { L with bankruptMark := 1 } by
    rw [readMark]
    exact congrArg (fun l => { l with bankruptMark := 1 }) cL.rl) writeMark).wL (pf.leg idxLt) (by decide) (by decide)
    (show Leg.read sStamp lp = { L with bankruptMark := 1, lastRefreshSlot := c.slot } by
      rw [readStamp, readMark]
      exact congrArg (fun l => { l with bankruptMark := 1, lastRefreshSlot := c.slot }) cL.rl) writeStamp
  refine ⟨sStamp, (route_serialized bounds (by decide)).trans hrun,
    epi ls sStamp (clockFrame.trans_same lossFrame) (op17_wall_of_ctx (pf.leg idxLt) c3) fun _ _ _ eD eM eH eL eO => ?_⟩
  exact ⟨eD.trans c3.rd, eM.trans c3.rm, eH.trans c3.rh, eL.trans c3.rl, eO⟩
/-- A loss greater than PnL, free capital and isolated margin stamps an open
leg's bankruptcy mark and refresh slot. The checked sums fit by the loss bound. -/
theorem op10_probeBankrupt_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis) (loss : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let r := Market.readBytes m.data
      let k := if l.side == SIDE_LONG then r.kLong else r.kShort
      k < l.entryK ∧ l.posPnl.toNat + (PortfolioHeader.readBytes f.data).capital.toNat + l.lockedMm.toNat <
        min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
          (POS_SCALE * K_SCALE).toNat)) :
    ∃ t f', Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) = .ok () t ∧
      (commitTx c (probeMetas dexKey mktKey pflKey) [] t).accts pflKey = some f' ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } := by
  obtain ⟨t, run, ⟨_, _, f', _, _, hf', _, _, _, _, _, _, _, _, _, slot, _⟩, _⟩ := probe_strong c pid dexKey mktKey
    pflKey d m f bounds distinct hd hm hf owner size magic linked live idx ⟨idxLt, first, target, loss⟩
  exact ⟨t, f', run, hf', slot⟩
/-- Dex and portfolio account facts a probe needs. -/
structure Acc (pid dexKey : Pubkey) (d f : ChainAcct) : Prop where
  dOwn : d.owner = pid
  fOwn : f.owner = pid
  dSize : d.data.size = Dex.size.toNat
  fSize : f.data.size = portfolioLayout.totalSize.toNat
  dMagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  fMagic : (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  fDex : (PortfolioHeader.readBytes f.data).dex = dexKey
/-- Market account facts a probe needs (live market linked to the dex). -/
structure MAcc (pid dexKey : Pubkey) (m : ChainAcct) : Prop where
  own : m.owner = pid
  size : m.data.size = Market.size.toNat
  magic : (Market.readBytes m.data).magic = MAGIC_MARKET
  dex : (Market.readBytes m.data).dex = dexKey
  live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN
/-- Stamp-invariant view of a portfolio's slots. -/
abbrev VW (f : ChainAcct) (j : Nat) : Leg := LegV (portfolioLayout.readSlotBytes f.data j)
/-- Successful permissionless dispatch with the exact account metas and instruction bytes. -/
def ExactTx (E : Pr) (metas : List TxAccMeta) (ix : ByteArray) (a b : Chain) : Prop :=
  ∃ t, AgaveTxBounds a metas [] ix ∧
    Core.dispatch ACC_MEM_LO (serializeTx a metas [] ix E.pid) = .ok () t ∧ b = commitTx a metas [] t

/-- Ordered transactions, retaining the exact metas and bytes of every dispatch. -/
def ExactTxs (E : Pr) : List (List TxAccMeta × ByteArray) → Chain → Chain → Prop
  | [], a, b => a = b
  | (metas, ix) :: xs, a, b => ∃ c, ExactTx E metas ix a c ∧ ExactTxs E xs c b

theorem exactTxs_append (E : Pr) : ∀ xs ys a b c,
    ExactTxs E xs a b → ExactTxs E ys b c → ExactTxs E (xs ++ ys) a c
  | [], _, _, _, _, rfl, h => h
  | _ :: _, _, _, _, _, ⟨x, hx, ht⟩, h => ⟨x, hx, exactTxs_append E _ _ _ _ _ ht h⟩

/-- **Op 10 `probeBankrupt` (`optFlag = 2`)**: one compiled permissionless `Core.dispatch` marks the bankrupt leg
`bankruptMark = 1` (stamping `lastRefreshSlot`), leaving the dex, market, header and all sibling slots untouched. -/
theorem op10_probeBankrupt_marks_leg (E : Pr) {dexKey mktKey pflKey : Pubkey} {c : Chain} {d m f : ChainAcct}
    {idx : UInt64} (cdb : ChainDataBounded c) (nd : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (ma : MAcc E.pid dexKey m) (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (VW f) idx) :
    ∃ c' d' m' f', (StpOp E IxOp.refreshLeg c c' ∧
      ExactTx E (probeMetas dexKey mktKey pflKey) probeIx c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts mktKey = some m' ∧ c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Market.readBytes m.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat = { portfolioLayout.readSlotBytes f.data idx.toNat with
        bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx :=
    bounds_of_cdb _ _ _ cdb (by simp [probeMetas]) (by decide)
  obtain ⟨t, ok, ⟨d', m', f', hd', hm', hf', od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    probe_strong c E.pid dexKey mktKey pflKey d m f bd nd hd hm hf ⟨da.dOwn, ma.own, da.fOwn⟩
      ⟨da.dSize, ma.size, da.fSize⟩ ⟨da.dMagic, ma.magic, da.fMagic⟩ ⟨ma.dex, da.fDex⟩ ma.live idx
      (Pk.raw _ po)
  exact ⟨_, d', m', f', ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩,
    cdb_update3 cdb hd hm hf hd' hm' hf' sd sm sf fr, hd', hm', hf',
    ⟨od, ofp, sd.trans da.dSize, sf.trans da.fSize, rd ▸ da.dMagic, rh ▸ da.fMagic, rh ▸ da.fDex⟩,
    ⟨om, sm.trans ma.size, rm ▸ ma.magic, rm ▸ ma.dex, rm ▸ ma.live⟩, rd, rm, rh, rs, sib, rfl, fr⟩
/-- One market's probe: the market account, its leg slot index and the leg's stamp-invariant preconditions. -/
structure Pb where
  mkt : Pubkey
  macct : ChainAcct
  idx : UInt64
end Percolator.Verify.AbstractWindDownMulti
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownMulti."
