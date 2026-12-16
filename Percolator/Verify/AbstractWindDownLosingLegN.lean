import Percolator.Verify.AbstractWindDownLosingLegM

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Strict OI & rawBasis reduction plus explicit waterfall accounting for losing `ClearDeadLeg`. -/
losing_op13_theorem op13_clearDeadLeg_losing_waterfall_oi_reduction
    (oiPos : 0 < (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).oiLong else (Market.readBytes m.data).oiShort).toNat)
    (oiStrict : let L := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let r := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      L.rawBasis = r ∨ r.toNat ≤ L.rawBasis.toNat * oi.toNat) :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      ∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧ Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).side = SIDE_FLAT ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).rawBasis = 0 ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
          else (Market.readBytes m'.data).oiShort).toNat <
          (if L0.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort).toNat <
          (if L0.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
        ((if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort) = 0 →
          (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
            else (Market.readBytes m'.data).oiShort) = 0) := by
  obtain ⟨t, hRun, hDisp, ⟨d', m', f', hd', hm', hf', _, _, _, _, _, _, eD, eM, eH, eL, -⟩, -⟩ :=
    op13_clearDeadLeg_losing_constructive c pid dexKey mktKey pflKey trailing d m f bounds distinct htrLen
      hd hm hf owner size magic linked winddown idx idxLt first target hTr hSib hLt hSf rawFits legsLeft
      hPbLe hLock hCap hCapDebLe hTBuf hIns hTIns hPool hRes marginFits
  refine ⟨t, hRun, hDisp, d', m', f', hd', hm', hf', eD, eM, eH, by
    rw [eL]
    rfl, by
    rw [eL]
    rfl,
    eM.symm ▸ losingClearedM_oi_lt oiPos target.2.2.2.2 rawFits oiStrict,
    eM.symm ▸ losingClearedM_rawBasis_lt target.2.2.2.2 rawFits, fun hz => ?_⟩
  rw [eM] at hz ⊢
  exact losingClearedM_oi_zero_of_raw_zero target.2.2.2.2 rawFits hz

/-- Minimal chain invariant for wind-down exit across losing and non-losing steps. -/
structure WdEnv (pid dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) : Prop where
  cdb : ChainDataBounded c
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  od : d.owner = pid
  om : m.owner = pid
  sd : d.data.size = Dex.size.toNat
  sm : m.data.size = Market.size.toNat
  dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  mmagic : (Market.readBytes m.data).magic = MAGIC_MARKET
  mdex : (Market.readBytes m.data).dex = dexKey
  winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN

/-- `WdEnv` yields `AbstractWindDownComplete.Env` once OI is drained. -/
theorem WdEnv.toEnv {pid dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (en : WdEnv pid dexKey mktKey c d m) :
    Env pid dexKey mktKey (Market.readBytes m.data) c d m :=
  ⟨en.cdb, en.hd, en.hm, en.od, en.om, en.sd, en.sm, en.dmagic, en.mmagic,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Bundled losing-leg preconditions for one `ClearDeadLeg` step with trailing markets. -/
structure LosingOk (pid dexKey mktKey : Pubkey) (c : Chain) (D : Dex) (M : Market)
    (j : Jb) (trailing : List Pubkey) : Prop where
  own : j.acct.owner = pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ M.marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = M.marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  trLen : trailing.length ≤ 8
  hTr : ∀ k ∈ trailing, TrailMktInfo pid c k
  hSib : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
    let li := portfolioLayout.readSlotBytes j.acct.data i
    li.active ≠ 0 → li.side ≠ SIDE_FLAT →
    0 < li.rawBasis.toNat ∧ SiblingFresh c mktKey trailing j.hdr li
  hLt : kSideOf j.leg M < j.leg.entryK
  hSf : 0 < (shortfallOf j.leg M j.hdr).toNat
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  legsLeft : 0 < M.activeLegs.toNat
  hPbLe : j.leg.posPnl.toNat ≤ M.totalPosPnl.toNat
  hLock : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  hCap : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64
  hCapDebLe : j.leg.posPnl.toNat ≤ (lossOf j.leg M).toNat ∧
    (j.hdr.capital + j.leg.lockedMm).toNat ≤ D.totalCapital.toNat
  hTBuf : (bufChargeOf j.leg M j.hdr).toNat ≤ D.totalBuffer.toNat
  hIns : M.insurance.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hTIns : D.totalInsurance.toNat + (bufChargeOf j.leg M j.hdr).toNat +
    (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hPool : M.realizedPool.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hRes : D.totalResidual.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  marginFits : (effNat j.leg M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0).toNat +
      newMarginNat j.leg M M.mmBps < 2 ^ 64 ∧
    (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0).toNat +
      newMarginNat j.leg M M.imBps < 2 ^ 64

/-- Chain step for `ClearDeadLeg` on one losing leg (`sf > 0`). -/
theorem clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (trailing : List Pubkey) (en : WdEnv E.pid dexKey mktKey c d m)
    (nd : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (hj : c.accts j.key = some j.acct)
    (lo : LosingOk E.pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data) j trailing) :
    ∃ c' d' m', (StpOp E IxOp.clearDeadLeg c c' ∧
      ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c c') ∧ WdEnv E.pid dexKey mktKey c' d' m' ∧
      Dex.readBytes d'.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data) j.leg j.hdr ∧
      Market.readBytes m'.data = losingClearedM (Market.readBytes m.data) j.leg j.hdr ∧
      (∃ f', c'.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH j.hdr j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ i, i < 8 → i ≠ j.idx.toNat →
          portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  let metas := trailMetas dexKey mktKey j.key trailing
  have bd : AgaveTxBounds c metas [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by
      simp [metas, trailMetas_length]
      have := lo.trLen
      omega) (by decide)
  obtain ⟨t, -, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rl', rsib⟩, fr⟩ :=
    op13_clearDeadLeg_losing_constructive c E.pid dexKey mktKey j.key trailing d m j.acct bd nd lo.trLen
      en.hd en.hm hj ⟨en.od, en.om, lo.own⟩ ⟨en.sd, en.sm, lo.size⟩ ⟨en.dmagic, en.mmagic, lo.magic⟩
      ⟨en.mdex, lo.linked⟩ en.winddown j.idx lo.idxLt lo.first lo.target lo.hTr lo.hSib lo.hLt lo.hSf
      lo.rawFits lo.legsLeft lo.hPbLe lo.hLock lo.hCap lo.hCapDebLe lo.hTBuf lo.hIns lo.hTIns lo.hPool lo.hRes
      lo.marginFits
  have lc := losingClearedM_unchanged_fields (Market.readBytes m.data) j.leg j.hdr
  refine ⟨commitTx c metas [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), metas, clearDeadIx, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm' sf' fr, hd', hm', od', om',
      sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic,
      (congrArg Market.magic rm').trans (lc.1.trans en.mmagic),
      (congrArg Market.dex rm').trans (lc.2.1.trans en.mdex),
      (congrArg Market.status rm').trans (lc.2.2.trans en.winddown)⟩,
    rd', rm', ⟨f', hf', of', sf', rh', rl', rsib⟩, rfl, fr⟩

theorem sib_sol_refresh_kind {L0 L1 : Leg} {M0 M1 : Market} {slot0 slot1 dp : UInt64}
    (hM : M1 = { M0 with totalPosPnl := dp }) (hSlot : slot1 = slot0)
    (hSide : L1.side = L0.side) (hRaw : L1.rawBasis = L0.rawBasis) (hBk : L1.bankruptMark = 0)
    (hEk : L1.entryK = kSideOf L0 M0) (hPo : L1.postOracle = (if (M0.lastOracleSlot == slot0) = true then 1 else 0))
    (hCm : L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps)
    (hE1 : (effNat L0 M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hDm : marginReqNat (effNat L0 M0) M0.markPrice.toNat M0.mmBps.toNat +
      adlDustNat (effNat L0 M0) (if L0.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
        (if L0.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64) :
    L1.bankruptMark = 0 ∧ L1.entryK = kSideOf L1 M1 ∧ (M1.lastOracleSlot ≠ slot1 ∨ L1.postOracle = 1) ∧
    L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps ∧
    (effNat L1 M1 * M1.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat L1 M1) M1.markPrice.toNat M1.mmBps.toNat +
      adlDustNat (effNat L1 M1) (if L1.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
        (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat < 2 ^ 64 := by
  subst hM hSlot
  have heff : effNat L1 { M0 with totalPosPnl := dp } = effNat L0 M0 := by simp only [effNat, hRaw, hSide]
  refine ⟨hBk, by simp only [TypedGeneralLiveness.kSideOf, hEk, hSide],
    (Classical.em (M0.lastOracleSlot = slot1)).elim (fun hOr => Or.inr (by simp [hPo, hOr])) Or.inl,
    by
      rw [hCm]
      unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat
      rw [heff, hRaw, hSide],
    heff.symm ▸ hE1, by simpa only [heff, hSide] using hDm⟩

theorem ProbeRefPost.trail_acct {E : Pr} {dexKey pflKey : Pubkey} {bs : List Pb}
    {sols : List RefreshSol} {c : Chain} {d f : ChainAcct} {c1 : Chain} {d1 f1 : ChainAcct}
    (R : ProbeRefPost E dexKey pflKey bs sols c d f c1 d1 f1)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct)
    (hs : ∀ s ∈ sols, c.accts s.mkt = some s.macct)
    {k : Pubkey} (hk1 : k ≠ dexKey) (hk2 : k ≠ pflKey) (hTr : TrailMktInfo E.pid c k) :
    ∃ a', c1.accts k = some a' ∧ a'.owner = E.pid ∧ a'.data.size = Market.size.toNat ∧
      (Market.readBytes a'.data).magic = MAGIC_MARKET ∧
      ∃ a0, c.accts k = some a0 ∧
        (Market.readBytes a'.data = Market.readBytes a0.data ∨
         ∃ s ∈ sols, s.mkt = k ∧ Market.readBytes a'.data =
          { Market.readBytes a0.data with totalPosPnl := ((Market.readBytes a0.data).totalPosPnl +
            winGain (portfolioLayout.readSlotBytes f.data s.idx.toNat) (Market.readBytes a0.data)) }) := by
  by_cases hB : k ∈ bs.map Pb.mkt
  · obtain ⟨b, hbM, rfl⟩ := List.mem_map.mp hB
    obtain ⟨m', hm1', hma', hmRd⟩ := R.rmk' b hbM
    exact ⟨m', hm1', hma'.own, hma'.size, hma'.magic, b.macct, hb b hbM, Or.inl hmRd⟩
  · by_cases hS : k ∈ sols.map RefreshSol.mkt
    · obtain ⟨s, hsM, rfl⟩ := List.mem_map.mp hS
      obtain ⟨m', hm1', hma', hmRd, -⟩ := R.hSols' s hsM
      exact ⟨m', hm1', hma'.own, hma'.size, hma'.magic, s.macct, hs s hsM, Or.inr ⟨s, hsM, rfl, hmRd⟩⟩
    · obtain ⟨a, ha, haOwn, haSz, haMag⟩ := hTr.acct
      exact ⟨a, (R.fr' k hk1 hk2 hB hS).trans ha, haOwn, haSz, haMag, a, ha, Or.inl rfl⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
