import Percolator.Verify.AbstractLiqMultiCompleteA

namespace Percolator.Verify.AbstractLiqMultiCompleteB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB TypedChainComposition AbstractLiqMultiExistsA AbstractLiqMultiExistsC AbstractLiqMultiExistsD
  AbstractLiqMultiExistsF AbstractLiqMultiExistsG AbstractLiqMultiExistsH AbstractLiqMultiExistsJ AbstractLiqMultiCoverA
  AbstractLiqMultiFinalA AbstractLiqMultiFinalB AbstractLiqMultiFinalD AbstractLiqMultiFinalE AbstractLiqMultiFinalF
  AbstractLiqMultiMode1A AbstractLiqMultiCompleteA TypedLiqChainCommit

/-- Construct the compiled fee arithmetic, real SPL transfer, and takeover tail. -/
theorem mode1_postFresh_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {b : SvmState} {ctx : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx h.sIn b h.d h.m h.p (legPtrAt h.p h.i) D M H L) (room : StackRoom b 1500)
    (breach : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat)
    (traceMm : H.totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat + L.cachedMm.toNat)
    (oldPos : 0 < h.L.cachedMm.toNat) (oldLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat)
    (r : AbstractLiqMultiCompleteA.Mode1PostFreshResources h b ctx D M H L) :
    ∃ t, TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
        (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
          h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t ∧
      (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.p < activeLegCount h.sIn h.p := by
  obtain ⟨w, u, bw, trace, feeRun, cu, glue⟩ := mode1_postFresh_prefix h c room breach r.notionalFit r.feeBps r.fee
  obtain ⟨⟨tr, ctxEq⟩⟩ := r.takeover w u bw trace feeRun cu
  obtain ⟨t, tail, -, raw, -, count, exactMm, -⟩ := mode1_takeover_exists_exact tr.resources
  have tailRun : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i u = .ok () t := by
    simpa only [tr.dex, tr.mkt, tr.victim, tr.tokProg, tr.pid, tr.nAcc, tr.index, tr.slot,
      tr.marketId, tr.side, tr.raw, ctxEq] using tail
  refine ⟨t, glue t tailRun, by simpa only [TakeoverResources.pT, tr.victim, tr.index, tr.raw] using raw,
    takeover_mm_drop tr cu.rh cu.rl traceMm oldPos oldLe exactMm, ?_⟩
  simp only [TakeoverResources.pT, tr.victim] at count
  change activeLegCount t h.p + 1 = activeLegCount u h.p at count
  rw [tr.count] at count
  omega

structure Mode1MtmConditions (input : Ptr) (s : SvmState) where
  wire : Mode1MtmWire input s
  settlement : SolventSettlementResources wire.D wire.M wire.H wire.L
  continuation : ∀ t D M H L,
    settleAndRefreshLeg wire.d wire.m wire.p wire.i wire.slot false wire.sIn = .ok 0 t →
    Ctx wire.sIn t wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
    Nonempty {r : Mode1FreshResources wire t H L //
      ∀ b, checkAllLegsFreshLoop wire.p (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp wire.slot 0 false
          (freshSetupState wire.mkt wire.pid r.trailStart (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t) = .ok () b →
        Ctx wire.sIn b wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
        Nonempty (AbstractLiqMultiCompleteA.Mode1PostFreshResources wire b (freshSetupState wire.mkt wire.pid
          r.trailStart (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}

/-- Constructive Mode 1 liquidation over opcode 12, with full solvent settlement, the derived
MTM guard, the actual fee transfer, and the actual keeper takeover. -/
theorem multiLeg_mode1_mtm_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmConditions input s)
    (bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat ∧
      activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p := by
  let w := h.wire
  let r := h.settlement
  have solvent := (shortfall_zero_iff_solvent w.H w.L w.M).mp zero
  obtain ⟨t, D, M, H, L, settle, ct, breach, -, traceMm⟩ := AbstractLiqMultiCompleteA.mode1_mtm_settle_guard w.frame
    w.idx w.slot w.reads (w.room.mono (by omega)) r.side r.risk r.active solvent r.posLeTot r.lockLe r.debitLe
    r.insFit r.totalInsFit r.poolFit r.resFit r.fits r.totPool r.pnlTot r.pnlPool r.pnlRes r.capFit r.dexCapFit
    r.syncFits r.totWinPool r.totLossPool r.pnlWinFit r.pnlMidRes r.gainCapFit r.gainDexCapFit bundle r.fresh
  obtain ⟨⟨fresh, postFresh⟩⟩ := h.continuation t D M H L settle ct
  have st : StackStep w.sIn t 56 :=
    ((AbstractTradeWire1.settle_idk w.frame w.idx w.slot false).run (fun _ => w.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st.room_after (w.room.mono (by omega))
  let a := freshSetupState w.mkt w.pid fresh.trailStart (if w.nAcc > 9 then w.nAcc - 9 else 0) t
  have setup : multiLegMode1Setup w.mkt w.pid w.tokProg w.nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := fresh.ko) (kp := fresh.kp) (roomT.mono (by omega)) w.nine fresh.cursors
  obtain ⟨b, freshRun, cb, -, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists w.frame w.idx ct
    (op17_wall_of_ctx (w.frame.leg w.idx) ct) (roomT.mono (by omega)) (rem := 1500) fresh.stamp fresh.supplied
    fresh.siblings fresh.sameMarket fresh.trailFit fresh.mktHdr fresh.mktHdrValid
  obtain ⟨afterFresh⟩ := postFresh b freshRun cb
  obtain ⟨f, suffix, raw, mm, count⟩ := mode1_postFresh_constructive w cb roomB breach traceMm
    bundle.cachedPositive (by
      have bound := (coherent_single_le_totals bundle.coherent w.idx).2.1
      rwa [w.reads.rl, w.reads.rh] at bound) afterFresh
  have next : mode1MtmNext w H L t = .ok () f := by
    unfold mode1MtmNext
    exact bind_step setup (bind_step freshRun suffix)
  refine ⟨f, ?_, raw, mm, count⟩
  rw [TypedChainComposition.dispatch_eq_route w.parse w.ixLen, w.opcode]
  exact mode1_mtm_wire_prefix w settle ct next

/-- Reuse the established serialized Mode 0 fixture without any sibling-cover premise in the new API. -/
def mode0ConditionsOfCovered {input : Ptr} {s : SvmState}
    (h : AbstractLiqMultiExistsH.MultiLegMode0Conditions input s) :
    AbstractLiqMultiCompleteA.MultiLegMode0Conditions input s := by
  have eligible : h.H.capital.toNat + h.L.lockedMm.toNat + h.L.posPnl.toNat < h.L.cachedMm.toNat := by
    obtain ⟨-, -, target⟩ := target_mtm_breach_of_sibling_cover h.coherent h.idx h.sibCovered 0 (by
      simpa only [Nat.add_zero] using h.equityBreach)
    rw [h.reads.rh, h.reads.rl] at target
    omega
  have shortfall : 0 < legShortfallNat h.H h.L h.M := by
    have loss := h.lossCoversMm
    unfold legShortfallNat
    omega
  exact { h.toMultiLegMode0Wire with cachedPositive := (by omega), shortfall := shortfall }

/-- Wire, arithmetic, freshness, SPL and keeper data for the selected target and branch.
The solvent branch includes gain-aware eligibility because settlement can credit a winning leg. -/
structure CompleteResources (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64) (M : Market) (H : PortfolioHeader)
    (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : AbstractLiqMultiCompleteA.MultiLegMode0Conditions input s //
      h.sIn = sIn ∧ AccountView.dataPtr h.victim = p ∧ h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditions input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧ h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}
  targetMtm : legShortfallNat H L M = 0 →
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps

/-- Closes #103: select a deficient leg of any synced coherent portfolio and execute opcode 12.
Positive bad debt selects Mode 0 regardless of its size relative to maintenance. Zero bad debt
selects Mode 1, allowing refreshed target MM to increase before the exact close subtraction.
Every open deficient leg has its own instruction resources, supplied before any target is selected.
Account validity, freshness, bucket bounds, fee and keeper resources remain explicit. -/
theorem multiLeg_equity_below_mm_liquidation_complete {p : Ptr} {sIn : SvmState}
    (coherent : PortfolioMarginCoherent sIn p) (synced : PortfolioSynced sIn p)
    (breach : portfolioEquityNat sIn p < portfolioMmNat sIn p) (markets : UInt64 → Market)
    (resources : ∀ i : UInt64, i.toNat < 8 → legIsOpen (Leg.read sIn (legPtrAt p i)) = true →
      (PortfolioHeader.read sIn p).capital.toNat + (Leg.read sIn (legPtrAt p i)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt p i)).posPnl.toNat < (Leg.read sIn (legPtrAt p i)).cachedMm.toNat →
      ∃ (input : Ptr) (s : SvmState), Nonempty (CompleteResources input s sIn p i
        (markets i) (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)))) :
    ∃ (i : UInt64) (mode : UInt8) (input : Ptr) (s t : SvmState), i.toNat < 8 ∧
      ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i)) ∨
        (mode = 1 ∧ legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i) = 0)) ∧
      Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read sIn (legPtrAt p i)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read sIn p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount sIn p := by
  obtain ⟨i, hi, openLeg, eligible⟩ := select_target coherent synced breach
  obtain ⟨input, s, ⟨r⟩⟩ := resources i hi openLeg eligible
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i)
  · obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode0 positive
    obtain ⟨t, -, run, -, -, count, -, -, -, mm, -, raw, -⟩ := AbstractLiqMultiCompleteA.multiLeg_mode0_constructive h
    refine ⟨i, 0, input, s, t, hi, Or.inl ⟨rfl, positive⟩, run, ?_⟩
    have drop : activeLegCount t (AccountView.dataPtr h.victim) <
        activeLegCount h.sIn (AccountView.dataPtr h.victim) := by omega
    simpa only [hs, hp, idx, hh, hl] using And.intro raw (And.intro mm drop)
  · have zero : legShortfallNat (PortfolioHeader.read sIn p) (Leg.read sIn (legPtrAt p i)) (markets i) = 0 := by omega
    obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode1 zero
    have bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L := by
      rw [hs, hp, idx, hm, hh, hl]
      exact ⟨coherent, rfl, rfl, by omega, Nat.lt_of_lt_of_le (r.targetMtm zero) (Nat.le_add_right _ _)⟩
    obtain ⟨t, run, raw, mm, count⟩ := multiLeg_mode1_mtm_constructive h bundle (by simpa only [hh, hl, hm] using zero)
    refine ⟨i, 1, input, s, t, hi, Or.inr ⟨rfl, zero⟩, run, ?_⟩
    simpa only [hs, hp, idx, hh, hl] using And.intro raw (And.intro mm count)

namespace CoverageWitness

def mode0Runtime : SvmState := serializeTx witChain witMetas [] liqMode0Ix ⟨10, 0, 0, 0⟩

abbrev p0 : Ptr := ACC_MEM_LO + 21368
abbrev l0 : Ptr := legPtrAt p0 0
abbrev m0 : Ptr := ACC_MEM_LO + 10568
abbrev p1 : Ptr := p0
abbrev l1 : Ptr := legPtrAt p1 0
abbrev m1 : Ptr := m0

/-- Sparse serialized memory, packed into a balanced tree of little-endian 64-bit words. -/
inductive FixtureWords where
  | empty
  | branch (off : Nat) (value : UInt64) (lo hi : FixtureWords)

def FixtureWords.set : FixtureWords → Nat → UInt64 → FixtureWords
  | .empty, k, v => .branch k v .empty .empty
  | .branch off value lo hi, k, v =>
    if k < off then .branch off value (lo.set k v) hi
    else if k = off then .branch off v lo hi
    else .branch off value lo (hi.set k v)

private def readFixture : FixtureWords → Nat → UInt64
  | .empty, _ => 0
  | .branch off value lo hi, addr =>
    if addr < off then readFixture lo addr
    else if addr = off then value
    else readFixture hi addr

def fixtureMem (words : FixtureWords) (addr : UInt64) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let rel := addr.toNat - ACC_MEM_LO.toNat
    u64Byte (readFixture words (rel / 8)) (rel % 8)

end CoverageWitness

end Percolator.Verify.AbstractLiqMultiCompleteB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCompleteB."
