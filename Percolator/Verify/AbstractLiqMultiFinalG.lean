import Percolator.Verify.AbstractLiqMultiFinalF
namespace Percolator.Verify.AbstractLiqMultiFinalG
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiExistsC AbstractLiqMultiExistsH AbstractLiqMultiExistsI
  AbstractLiqMultiExistsJ AbstractLiqMultiExistsL AbstractLiqForwardHelpers AbstractWindDownAndLiveness
  LeanSVM.Verify.TxForward AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiMode1A
  AbstractLiqMultiFinalA AbstractLiqMultiFinalB AbstractLiqMultiFinalC AbstractLiqMultiFinalD AbstractLiqMultiFinalE
  AbstractLiqMultiFinalF
/-- Construct the compiled fee arithmetic, real SPL transfer, and takeover tail. -/
theorem mode1_postFresh_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {b : SvmState} {ctx : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx h.sIn b h.d h.m h.p (legPtrAt h.p h.i) D M H L) (room : StackRoom b 1500)
    (breach : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat)
    (r : AbstractLiqMultiFinalF.Mode1PostFreshResources h b ctx D M H L) :
    ∃ t, TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
        (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
          h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t ∧
      (Leg.read t (legPtrAt h.p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.p).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.p < activeLegCount h.sIn h.p := by
  obtain ⟨w, u, bw, trace, feeRun, cu, glue⟩ := mode1_postFresh_prefix h c room breach r.notionalFit r.feeBps r.fee
  obtain ⟨⟨tr, ctxEq⟩⟩ := r.takeover w u bw trace feeRun cu
  obtain ⟨t, tail, -, raw, mm, count, -⟩ := mode1_takeover_exists tr.resources
  have tailRun : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i u = .ok () t := by
    simpa only [tr.dex, tr.mkt, tr.victim, tr.tokProg, tr.pid, tr.nAcc, tr.index, tr.slot, tr.marketId, tr.side,
      tr.raw, ctxEq] using tail
  simp only [TakeoverResources.pT, tr.victim] at mm count
  exact ⟨t, glue t tailRun, by simpa only [TakeoverResources.pT, tr.victim, tr.index, tr.raw] using raw,
    Nat.lt_of_lt_of_le mm tr.mmBound, Nat.lt_of_succ_le (Nat.le_of_eq (count.trans tr.count))⟩
/-- Continuation resources are data about the constructed settlement and fee states.
The maintenance guard is deliberately absent and is derived from the common MTM bundle. -/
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
        Nonempty (AbstractLiqMultiFinalF.Mode1PostFreshResources wire b (freshSetupState wire.mkt wire.pid
          r.trailStart (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}
/-- Constructive Mode 1 liquidation over opcode 12, with full solvent settlement, the derived
MTM guard, the actual fee transfer, and the actual keeper takeover. -/
theorem multiLeg_mode1_mtm_constructive {input : Ptr} {s : SvmState} (h : Mode1MtmConditions input s)
    (bundle : MultiLegBreachLiqBundle h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat ∧
      activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p := by
  let w := h.wire
  let r := h.settlement
  have solvent := (shortfall_zero_iff_solvent w.H w.L w.M).mp zero
  obtain ⟨t, D, M, H, L, settle, ct, breach, -⟩ := AbstractLiqMultiFinalB.mode1_mtm_settle_guard w.frame w.idx w.slot
    w.reads (w.room.mono (by omega)) r.side r.risk r.active solvent r.posLeTot r.lockLe r.debitLe r.insFit
    r.totalInsFit r.poolFit r.resFit r.fits r.totPool r.pnlTot r.pnlPool r.pnlRes r.capFit r.dexCapFit r.syncFits
    r.totWinPool r.totLossPool r.pnlWinFit r.pnlMidRes r.gainCapFit r.gainDexCapFit bundle r.fresh
  obtain ⟨⟨fresh, postFresh⟩⟩ := h.continuation t D M H L settle ct
  have roomT : StackRoom t 1992 := ((AbstractTradeWire1.settle_idk w.frame w.idx w.slot false).run
    (fun _ => w.room.mono (by omega)) settle).1.room_after (w.room.mono (by omega))
  let a := freshSetupState w.mkt w.pid fresh.trailStart (if w.nAcc > 9 then w.nAcc - 9 else 0) t
  have setup : multiLegMode1Setup w.mkt w.pid w.tokProg w.nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := fresh.ko) (kp := fresh.kp) (roomT.mono (by omega)) w.nine fresh.cursors
  obtain ⟨b, freshRun, cb, -, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists w.frame w.idx ct
    (op17_wall_of_ctx (w.frame.leg w.idx) ct) (roomT.mono (by omega)) (rem := 1500) fresh.stamp fresh.supplied
    fresh.siblings fresh.sameMarket fresh.trailFit fresh.mktHdr fresh.mktHdrValid
  obtain ⟨afterFresh⟩ := postFresh b freshRun cb
  obtain ⟨f, suffix, raw, mm, count⟩ := mode1_postFresh_constructive w cb roomB breach afterFresh
  refine ⟨f, ?_, raw, mm, count⟩
  rw [TypedChainComposition.dispatch_eq_route w.parse w.ixLen, w.opcode]
  exact mode1_mtm_wire_prefix w settle ct (bind_step setup (bind_step freshRun suffix))
/-- Both branches use the one target in `bundle`. The wire/resource preconditions are requested
only for the branch selected by the computed shortfall, without a solvency premise on the bundle. -/
structure MultiLegLiquidationResources {sIn : SvmState} {pfl : Ptr} {idx : UInt64} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (input : Ptr) (s : SvmState) (bundle : MultiLegBreachLiqBundle sIn pfl idx M H L) where
  mode0 : 0 < legShortfallNat H L M → Nonempty {h : MultiLegMode0Conditions input s //
    h.sIn = sIn ∧ AccountView.dataPtr h.victim = pfl ∧ h.i = idx ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 → Nonempty {h : Mode1MtmConditions input s //
    h.wire.sIn = sIn ∧ h.wire.p = pfl ∧ h.wire.i = idx ∧ h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}
/-- A single maintenance-breach cover: choose Mode 0 for positive shortfall and Mode 1 for zero
shortfall. Both dispatches clear the same target and strictly reduce all three risk measures. -/
theorem multiLeg_underMaintenance_liquidation_cover {input : Ptr} {s sIn : SvmState}
    {pfl : Ptr} {idx : UInt64} {M : Market} {H : PortfolioHeader} {L : Leg}
    (bundle : MultiLegBreachLiqBundle sIn pfl idx M H L) (resources : MultiLegLiquidationResources input s bundle) :
    ∃ (mode : UInt8) (t : SvmState),
      ((mode = 0 ∧ 0 < legShortfallNat H L M) ∨ (mode = 1 ∧ legShortfallNat H L M = 0)) ∧
      Core.dispatch input s = .ok () t ∧
      (Leg.read t (legPtrAt pfl idx)).rawBasis.toNat < L.rawBasis.toNat ∧
      (PortfolioHeader.read t pfl).totalMm.toNat < H.totalMm.toNat ∧
      activeLegCount t pfl < activeLegCount sIn pfl := by
  by_cases positive : 0 < legShortfallNat H L M
  · obtain ⟨⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := resources.mode0 positive
    obtain ⟨-, t, run, rest⟩ := multiLeg_mode0_common_target h bundle
    exact ⟨0, t, Or.inl ⟨rfl, positive⟩, run, rest⟩
  · have zero : legShortfallNat H L M = 0 := by omega
    obtain ⟨⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := resources.mode1 zero
    obtain ⟨t, rest⟩ := multiLeg_mode1_mtm_constructive h bundle zero
    exact ⟨1, t, Or.inr ⟨rfl, zero⟩, rest⟩
/-- The existing kernel-checked two-leg fixture instantiates the unified cover at its actual target. -/
theorem multiLeg_mode0_cover_witness :
    ∃ h : MultiLegMode0Conditions ACC_MEM_LO witSetup.slots.sPre,
      ∃ bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L,
        Nonempty (MultiLegLiquidationResources ACC_MEM_LO witSetup.slots.sPre bundle) ∧
        0 < legShortfallNat h.H h.L h.M ∧
        activeLegCount h.sIn (AccountView.dataPtr h.victim) = 2 ∧
        ∃ t, Core.dispatch ACC_MEM_LO witSetup.slots.sPre = .ok () t ∧
          (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
          (PortfolioHeader.read t (AccountView.dataPtr h.victim)).totalMm.toNat < h.H.totalMm.toNat ∧
          activeLegCount t (AccountView.dataPtr h.victim) < activeLegCount h.sIn (AccountView.dataPtr h.victim) := by
  obtain ⟨h⟩ := multiLeg_two_leg_mode0_witness.1
  obtain ⟨clk, oldPost, clock, count, _⟩ := multiLeg_two_leg_mode0_witness.2
  let b := witSetup.slots
  have unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        LeanSVM.Verify.TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => witSetup.nonDup j)).run rfl
  have victim : h.victim = b.slotPtr 2 :=
    congrArg (fun x => x.2.2.1) (SvmStep.ok.inj (h.unpack.symm.trans unpack)).1
  have sampled : h.sIn = clk := (SvmStep.ok.inj (h.clock.symm.trans clock)).2
  have two : activeLegCount h.sIn (AccountView.dataPtr h.victim) = 2 := by
    simpa only [victim, sampled, b, TxSlotBundle.dataPtr] using count
  have gainZero : legGainNat h.L h.M = 0 := by
    unfold legGainNat winGain
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt h.loss))]
    rfl
  let bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L :=
    ⟨h.coherent, h.idx, by omega, h.reads.rh, h.reads.rl, by simpa only [gainZero, Nat.add_zero] using h.equityBreach,
      h.sibCovered⟩
  have target := (bundle_target_breach bundle).2.2
  have loss := h.lossCoversMm
  have positive : 0 < legShortfallNat h.H h.L h.M := by
    unfold legShortfallNat
    omega
  let resources : MultiLegLiquidationResources ACC_MEM_LO witSetup.slots.sPre bundle :=
    ⟨fun _ => ⟨⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun zero => False.elim (Nat.ne_of_gt positive zero)⟩
  obtain ⟨mode, t, -, rest⟩ := multiLeg_underMaintenance_liquidation_cover bundle resources
  exact ⟨h, bundle, ⟨resources⟩, positive, two, t, rest⟩
end Percolator.Verify.AbstractLiqMultiFinalG
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalG."
