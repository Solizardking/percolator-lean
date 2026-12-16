/-
  Percolator.Verify.AbstractWindDownLosingComplete -- Issue #102 Part 2:
  inductive mixed losing / bankrupt-marked + solvent-winning `ClearDeadLeg` OI-to-zero drain over the compiled
  `Core.dispatch` (`(probeBankrupt + solvent RefreshLeg)^* -> ClearDeadLeg`), its composition with
  `AbstractWindDownComplete` (`ResolveMarket` -> `ClaimResolved`), and a concrete 3-leg regression witness.
-/
import Percolator.Verify.AbstractWindDownLosingLeg
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownLosingComplete
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs AbstractWindDownLosingLeg
/-! ### 1. Step bundles -/

/-- All preconditions of `probe_and_clear_losing_step` for one losing target leg `j` with bankrupt siblings
    `bs`, solvent siblings `sols` and trailing markets `trailing`. -/
structure LPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (bs : List Pb)
    (sols : List RefreshSol) (trailing : List Pubkey) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  ndTrail : (dexKey :: mktKey :: j.key :: trailing).Nodup
  ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup
  hj : c.accts j.key = some j.acct
  hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup
  hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ trailing
  hsol : SolAllFit E.pid dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ trailing
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat,
      (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧
      j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  trLen : trailing.length ≤ 8
  hTr : ∀ k ∈ trailing, TrailMktInfo E.pid c k
  hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧
      ((∃ b ∈ bs, b.idx.toNat = i) ∨
        (∃ s ∈ sols, s.idx.toNat = i) ∨
        SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols) li)
  hBsCap : ∀ b ∈ bs,
      let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
      let Mb := Market.readBytes b.macct.data
      kSideOf Lb Mb < Lb.entryK ∧
      Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat
  hSolFits : ∀ s ∈ sols,
      let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
      let Ms := Market.readBytes s.macct.data
      (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
        adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
          (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64
  hPostBounds :
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H1 := foldSolH j.acct j.hdr sols
      kSideOf j.leg M0 < j.leg.entryK ∧
      0 < (shortfallOf j.leg M0 H1).toNat ∧
      j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
      0 < M0.activeLegs.toNat ∧
      j.leg.posPnl.toNat ≤ M0.totalPosPnl.toNat ∧
      j.leg.lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 ∧
      (j.leg.posPnl.toNat ≤ (lossOf j.leg M0).toNat ∧ (H1.capital + j.leg.lockedMm).toNat ≤ D0.totalCapital.toNat) ∧
      (bufChargeOf j.leg M0 H1).toNat ≤ D0.totalBuffer.toNat ∧
      M0.insurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalInsurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      M0.realizedPool.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalResidual.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      (effNat j.leg M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H1.totalMm ≥ j.leg.cachedMm then H1.totalMm - j.leg.cachedMm else 0).toNat +
        newMarginNat j.leg M0 M0.mmBps < 2 ^ 64 ∧
      (if H1.totalIm ≥ j.leg.cachedIm then H1.totalIm - j.leg.cachedIm else 0).toNat +
        newMarginNat j.leg M0 M0.imBps < 2 ^ 64

/-- Post-state of one `probe_and_clear_losing_step` (after the `ClearDeadLeg`). -/
def LPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (bs : List Pb)
    (sols : List RefreshSol) (c₂ : Chain) (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧
  Dex.readBytes d₂.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data) j.leg
    (foldSolH j.acct j.hdr sols) ∧
  Market.readBytes m₂.data = losingClearedM (Market.readBytes m.data) j.leg (foldSolH j.acct j.hdr sols) ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = losingClearedH (foldSolH j.acct j.hdr sols) j.leg ∧
    portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
  c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
    c₂.accts k = c.accts k

theorem LPre.run {E : Pr} {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} {j : Jb} {bs : List Pb}
    {sols : List RefreshSol} {trailing : List Pubkey} (pre : LPre E dexKey mktKey c d m j bs sols trailing) :
    ∃ c₁ c₂ d₂ m₂, (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
      ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
        (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
      ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) ∧
      LPost E dexKey mktKey c d m j bs sols c₂ d₂ m₂ := by
  obtain ⟨c₁, c₂, d₂, m₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := probe_and_clear_losing_step E j bs sols trailing
    pre.en pre.ndTrail pre.ndRef pre.hj pre.hidx pre.hb pre.hsol pre.own pre.size pre.magic pre.linked pre.idxLt
    pre.first pre.target pre.trLen pre.hTr pre.hSibPre pre.hBsCap pre.hSolFits pre.hPostBounds
  exact ⟨c₁, c₂, d₂, m₂, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Market with the winner's gain credited to `totalPosPnl`. -/
def solventPre (M : Market) (L : Leg) : Market := { M with totalPosPnl := M.totalPosPnl + winGain L M }

/-- Market after a solvent (non-losing) wind-down `ClearDeadLeg`. -/
def solventM (M : Market) (L : Leg) : Market :=
  { closeWdM (solventPre M L) L.side L.rawBasis with activeLegs := M.activeLegs - 1 }

/-- Portfolio header after a solvent wind-down `ClearDeadLeg`. -/
def solventH (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with
    totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    capital := H.capital + L.lockedMm
    totalLockedMm := H.totalLockedMm - L.lockedMm }

/-- Preconditions of one solvent / winning `ClearDeadLeg` (no sibling freshness needed: `sf = 0`). -/
structure NPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  distinct : [dexKey, mktKey, j.key].Nodup
  hj : c.accts j.key = some j.acct
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  stale : (Market.readBytes m.data).lastOracleSlot.toNat + (Market.readBytes m.data).maxStaleness.toNat <
    c.slot.toNat
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  liveOi : 0 < (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).oiLong
    else (Market.readBytes m.data).oiShort).toNat
  notLosing : j.leg.entryK ≤ kSideOf j.leg (Market.readBytes m.data)
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
    else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  marginFits : let l := j.leg
    let M := Market.readBytes m.data
    let h := j.hdr
    (effNat l M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat + newMarginNat l M M.mmBps < 2 ^ 64 ∧
    (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat + newMarginNat l M M.imBps < 2 ^ 64
  lockFits : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  capFits : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64

theorem solventM_fields (M : Market) (L : Leg) :
    (solventM M L).magic = M.magic ∧ (solventM M L).status = M.status ∧ (solventM M L).dex = M.dex := by
  have cw := closeWdM_unchanged_fields (solventPre M L) L.side L.rawBasis
  exact ⟨cw.1, cw.2.1, cw.2.2.2.1⟩

/-- Post-state of one solvent `ClearDeadLeg`, with the cleared slot readback. -/
def _root_.Percolator.Verify.AbstractWindDownClearClaim.NPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain)
    (d m : ChainAcct) (j : Jb) (c₂ : Chain) (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧ Dex.readBytes d₂.data = Dex.readBytes d.data ∧
  Market.readBytes m₂.data = solventM (Market.readBytes m.data) j.leg ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = solventH j.hdr j.leg ∧
    (j.leg.posPnl + winGain j.leg (Market.readBytes m.data) = 0 →
      portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
    (j.leg.posPnl + winGain j.leg (Market.readBytes m.data) ≠ 0 →
      portfolioLayout.readSlotBytes f'.data j.idx.toNat =
        flatLeg { { j.leg with entryK := kSideOf j.leg (Market.readBytes m.data) } with
          posPnl := j.leg.posPnl + winGain j.leg (Market.readBytes m.data) } c.slot
          (Market.readBytes m.data) 0) ∧
    ∀ i, i < 8 → i ≠ j.idx.toNat →
      portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i) ∧ c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c₂.accts k = c.accts k

/-- Chain step for `ClearDeadLeg` on one solvent / winning leg with nonzero side OI, with slot readback. -/
theorem _root_.Percolator.Verify.AbstractWindDownClearClaim.solvent_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain}
    {d m : ChainAcct} (j : Jb)
    (pre : NPre E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧
      AbstractWindDownClearClaim.NPost E dexKey mktKey c d m j c₂ d₂ m₂ := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, ok, okd, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rz, rf, sib⟩, fr⟩ :=
    op13_clearDeadLeg_winddown_nonzero_oi c E.pid dexKey mktKey j.key d m j.acct bd pre.distinct en.hd en.hm
      pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩ ⟨en.dmagic, en.mmagic, pre.magic⟩
      ⟨en.mdex, pre.linked⟩ en.winddown pre.stale j.idx pre.idxLt pre.first pre.target pre.liveOi
      pre.notLosing pre.rawFits pre.legsLeft pre.marginFits pre.lockFits pre.capFits
  have cw := solventM_fields (Market.readBytes m.data) j.leg
  have rm2 : Market.readBytes m'.data = solventM (Market.readBytes m.data) j.leg := rm'
  have e1 : (Market.readBytes m'.data).magic = (Market.readBytes m.data).magic := by
    rw [rm2]
    exact cw.1
  have e2 : (Market.readBytes m'.data).dex = (Market.readBytes m.data).dex := by
    rw [rm2]
    exact cw.2.2
  have e3 : (Market.readBytes m'.data).status = (Market.readBytes m.data).status := by
    rw [rm2]
    exact cw.2.1
  have hcdb' : ChainDataBounded (commitTx c (op17Metas dexKey mktKey j.key) [] t) :=
    cdb_update3 en.cdb en.hd en.hm pre.hj hd' hm' hf' sd' sm' sf' fr
  refine ⟨commitTx c (op17Metas dexKey mktKey j.key) [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd okd (by simp), op17Metas dexKey mktKey j.key, clearDeadIx, t, bd,
      by decide, by decide, okd, rfl⟩, ⟨t, bd, okd, rfl⟩⟩,
    ⟨hcdb', hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, e1.trans en.mmagic,
      e2.trans en.mdex, e3.trans en.winddown⟩, rd', rm2, ⟨f', hf', of', sf', rh', rz, rf, sib⟩, rfl, fr⟩

/-- Post-state of one solvent `ClearDeadLeg`. -/
def NPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (c₂ : Chain)
    (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧ Dex.readBytes d₂.data = Dex.readBytes d.data ∧
  Market.readBytes m₂.data = solventM (Market.readBytes m.data) j.leg ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = solventH j.hdr j.leg) ∧ c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c₂.accts k = c.accts k

/-- Chain step for `ClearDeadLeg` on one solvent / winning leg with nonzero side OI. -/
theorem solvent_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} (j : Jb)
    (pre : NPre E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧ NPost E dexKey mktKey c d m j c₂ d₂ m₂ :=
  let ⟨c₂, d₂, m₂, st, en, rd, rm, ⟨f', a, b, c', d', _⟩, sl, fr⟩ := AbstractWindDownClearClaim.solvent_step E j pre
  ⟨c₂, d₂, m₂, st, en, rd, rm, ⟨f', a, b, c', d'⟩, sl, fr⟩

/-! ### 2. Mixed drain plan, trace and OI invariant -/

/-- One drain action on the market: a losing leg with its probe / refresh siblings, or a solvent winner. -/
inductive DrainStep where
  | losing (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
  | solvent (j : Jb)

/-- Inductive mixed chain trace: each losing action is `(probeBankrupt + solvent refresh)^* -> ClearDeadLeg`,
    each solvent action a single `ClearDeadLeg`. Exact dispatch witnesses bind every transaction to the
    planned dex, market, portfolio, ordered siblings and trailing metas. `probeIx` fixes `optFlag = 2`,
    while `refreshSolIx` fixes `optFlag = 0`. -/
inductive DrainTrace (E : Pr) (dexKey mktKey : Pubkey) : List DrainStep → Chain → Chain → Prop where
  | nil (c : Chain) : DrainTrace E dexKey mktKey [] c c
  | losing {c c₁ c₂ c₃ : Chain} (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
      (ss : List DrainStep) :
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
        ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) →
      DrainTrace E dexKey mktKey ss c₂ c₃ → DrainTrace E dexKey mktKey (DrainStep.losing j bs sols trailing :: ss) c c₃
  | solvent {c c₂ c₃ : Chain} (j : Jb) (ss : List DrainStep) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧
        ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) →
      DrainTrace E dexKey mktKey ss c₂ c₃ → DrainTrace E dexKey mktKey (DrainStep.solvent j :: ss) c c₃

/-- Recursive drain plan. Each step's preconditions are stated at the chain reached by the previous steps,
    the tail is quantified over every post-state satisfying the previous step's exact conclusion. The empty
    plan demands that all raw basis and active legs are drained. -/
def Plan (E : Pr) (dexKey mktKey : Pubkey) : List DrainStep → Chain → ChainAcct → ChainAcct → Prop
  | [], _, _, m => (Market.readBytes m.data).rawBasisLong = 0 ∧ (Market.readBytes m.data).rawBasisShort = 0 ∧
      (Market.readBytes m.data).activeLegs = 0
  | DrainStep.losing j bs sols trailing :: ss, c, d, m =>
      LPre E dexKey mktKey c d m j bs sols trailing ∧
      ∀ c₂ d₂ m₂, LPost E dexKey mktKey c d m j bs sols c₂ d₂ m₂ → Plan E dexKey mktKey ss c₂ d₂ m₂
  | DrainStep.solvent j :: ss, c, d, m =>
      NPre E dexKey mktKey c d m j ∧
      ∀ c₂ d₂ m₂, NPost E dexKey mktKey c d m j c₂ d₂ m₂ → Plan E dexKey mktKey ss c₂ d₂ m₂

/-- A side with zero raw basis has zero open interest. -/
def RawOi (M : Market) : Prop :=
  (M.rawBasisLong = 0 → M.oiLong = 0) ∧ (M.rawBasisShort = 0 → M.oiShort = 0)
end Percolator.Verify.AbstractWindDownLosingComplete
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingComplete."
