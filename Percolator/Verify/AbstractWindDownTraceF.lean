import Percolator.Verify.AbstractWindDownTraceE

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
section Op13
open Percolator.Core.Kernels.Specs
theorem op13_clearDeadLeg_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0) (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat) (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data =
          { closeM (Market.readBytes m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm, totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := clearDeadIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample S.slots
  obtain ⟨pre, -⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have f0 := pf.leg idxLt
  have room : MathSpecs.StackRoom clk 40 := ⟨sp ▸ by decide, sp ▸ by decide⟩
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  have hc : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using target.2.2.2
  obtain ⟨s1, c1, sp1, hset⟩ := settle_pre pf idxLt c.slot c0 hc settled.1 settled.2
  obtain ⟨s2, nM, nI, hsync, sp2, a1, a2, -, c2, ⟨f1, f2⟩⟩ := sync_run pf idxLt c.slot c1
    ⟨sp1 ▸ room.1, sp1 ▸ room.2⟩ (Or.inr (Or.inr zeroOi)) mmFits imFits lockFits capFits
  generalize lockRebal L0.lockedMm nM H0.capital H0.totalLockedMm = R at *
  obtain ⟨_, s3, h3, sp3, c3⟩ := close_run f0 c2 L0.side L0.rawBasis (M0.status == STATUS_WINDDOWN) zeroOi rawFits
  obtain ⟨s4, h4, sp4, c4⟩ := ctx_set_Leg_side f0 c3 SIDE_FLAT
  obtain ⟨s5, h5, sp5, c5⟩ := ctx_set_Leg_rawBasis f0 c4 0
  obtain ⟨_, s6, h6, sp6, c6⟩ := ctx_sub_Market_activeLegs f0 c5 1
    ((closeM_fix M0 L0.side L0.rawBasis).1.symm ▸ legsLeft)
  have e1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have e2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  have sp6' : s6.stackSp = clk.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  obtain ⟨s7, nM2, nI2, hsync2, -, -, -, hflat, c7, ⟨g1, g2⟩⟩ := sync_run pf idxLt c.slot c6
    ⟨sp6' ▸ room.1, sp6' ▸ room.2⟩ (Or.inl rfl) (by simpa only [e1, (closeM_fix ..).2] using mmFits)
    (by simpa only [e2, (closeM_fix ..).2] using imFits) (show R.1.toNat ≤ R.2.2.toNat by omega)
    (show R.2.1.toNat + R.2.2.toNat < 2 ^ 64 by omega)
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s8, hfree⟩ := op17_freeLeg_total (S.slots.dataPtr 2) idx s7
  obtain ⟨w8, z8, -, -, hh8, dd8, mm8⟩ := freeLegIfEmpty_spec pf idx idxLt _ s8 hfree
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok () s8 := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) <|
      bind_step clock <| scan _ _ <| bind_step (fieldRun Leg.side c0.rl) <|
      bind_step (fieldRun Leg.rawBasis c0.rl) <| bind_step (guard hc) <| bind_step (hset _ hsync) ?_
    by_cases hb : (L0.side == SIDE_LONG) = true
    all_goals simp only [hb, ↓reduceIte, Bool.false_eq_true] at h3 ⊢
    all_goals exact bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 (bind_step hsync2 hfree))))
  refine ⟨s8, (route_serialized bounds (by decide)).trans hrun, epi clk s8 clockFrame
    ((op17_wall_of_ctx f0 c7).trans_same (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr
      (inFieldSpans_inSpan f0.vl (by decide) h)))) w8)) fun _ _ _ eD eM eH eL eO => ⟨eD.trans (dd8.trans c7.rd), ?_,
        ?_, eL.trans (z8 (c7.rl ▸ ⟨target.1, rfl, rfl, settled.2, lockRebal_zero_fst _ _ _⟩)), eO⟩⟩
  · rw [eM, mm8, c7.rm, (closeM_fix ..).1]
  · rw [eH, hh8, c7.rh]
    simp only [e1, e2, u64_add_0, lockRebal_zero_fst, UInt64.toNat_zero] at g1 g2 ⊢
    congr 1
    all_goals apply UInt64.toNat_inj.mp
    all_goals simp only [UInt64.toNat_add, UInt64.toNat_sub]
    all_goals omega
end Op13
section Op2
open LeanSVM.Math
abbrev zeroMarket' := Market.readBytes ByteArray.empty
theorem mw {mp : Ptr} {s0 s s' : SvmState} {R : Market} {off w : UInt64} (g : Market → Market)
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (fit : off.toNat + w.toNat ≤ Market.size.toNat)
    (h : Market.read s' mp = g (Market.read s mp) ∧ StructMemWrites mp [⟨off, w⟩] s s') :
    Market.read s' mp = g R ∧ MemStackOr s0 s' (inSpan mp Market.size) :=
  ⟨I.1 ▸ h.1, I.2.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h.2)⟩
theorem mclock {mp : Ptr} {s0 s s' : SvmState} {R : Market}
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (hsp : s.stackSp = s'.stackSp) (room : StackRoom s' 48) (al : s'.stackSp.toNat % 8 = 0) {sl : UInt64}
    (hsl : s.slot = sl) : ∃ t, Core.Kernels.getClockSlot s = .ok sl t ∧
      Market.read t mp = R ∧ MemStackOr s0 t (inSpan mp Market.size) := by
  obtain ⟨t, hClk, -, -, -, -, -, -, -, hMem⟩ := op7_clock s (hsp ▸ room.1) (hsp ▸ room.2) (hsp ▸ al)
  have hFr : MemStackOr s t (fun _ => False) := fun x hx =>
    hMem x (Nat.le_of_not_gt fun h => hx (Or.inl h))
  exact ⟨t, hsl ▸ hClk, (Market.read_eq_of_memStackOr hv hFr fun _ _ h => h).trans I.1,
    I.2.trans_same (hFr.weaken fun _ h => h.elim)⟩
set_option hygiene false in
local macro "mset " f:ident v:term:max : tactic => do
  let rd := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ f.getId.toString))
  `(tactic| have I := mw (fun r => {r with $f:ident := $v}) I hvm (by decide) ($rd _ $v _ _ hvm rfl))
def cmMetas (dexKey mktKey mintKey oracleKey : Pubkey) : List TxAccMeta :=
  mkMetas [(dexKey, true), (mktKey, true), (mintKey, false), (oracleKey, false)]
/-- Validity of the CreateMarket parameters, mirroring the handler guards (trade fee 0,
no optional trailing instruction data). -/
def MarketParamsOk (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64) : Prop :=
  0 < minMm ∧ (0 < initPrice ∧ initPrice ≤ MAX_PRICE) ∧ (1 ≤ maxStaleness ∧ maxStaleness ≤ MAX_STALENESS) ∧
  (0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN) ∧ (liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500) ∧
  (let k5 := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
   let liq := liqFeeBps + (liqFeeBps * k5 + 9999) / 10000
   k5.toNat + liq.toNat < 2 ^ 64 ∧ k5 + liq ≤ mmBps ∧
   mmBps.toNat + maxMoveBps.toNat < 2 ^ 64 ∧ mmBps + maxMoveBps ≤ imBps) ∧ (0 < maxOi ∧ maxOi ≤ MAX_OI) ∧
  (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
end Op2
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
