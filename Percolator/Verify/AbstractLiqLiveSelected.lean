import Percolator.Verify.AbstractLiqMultiCompleteD
import LeanSVM.Verify.Hygiene

/-! # Selected-Target & Live-Breach Liquidation Theorems (Issues #129, #143, #171)

Quantifies resources ONLY over the selected target leg, derives `posPnl = 0` from solvent
settlement, drops `PortfolioSynced`, and covers live post-settlement breaches at mark `M`. -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractLiqLiveSelected

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiExistsD AbstractLiqMultiExistsF
open Percolator.Verify.AbstractKernelInvPfl AbstractLiqMultiCoverA AbstractLiqMultiCoverC AbstractLiqMultiFinalA
open AbstractLiqMultiFinalB AbstractLiqMultiFinalD AbstractLiqMultiFinalE AbstractLiqMultiFinalF
open AbstractLiqMultiCompleteA AbstractLiqMultiCompleteB Percolator.Verify.AbstractLiqForwardHelpers

/-- Any zero-shortfall `settleAndRefreshLeg` under `SolventSettlementResources` leaves
`posPnl = 0` on the target leg, discharging `TakeoverResources.pnl`. -/
theorem solvent_pnl_zero {x : Ptr} {s t : SvmState} (w : Mode1MtmWire x s)
    (r : SolventSettlementResources w.D w.M w.H w.L) (zero : legShortfallNat w.H w.L w.M = 0)
    (run : settleAndRefreshLeg w.d w.m w.p w.i w.slot false w.sIn = .ok 0 t) :
    (Leg.read t (legPtrAt w.p w.i)).posPnl = 0 := by
  have room : StackRoom w.sIn 56 := w.room.mono (by omega)
  by_cases lossLe : legLossNat w.L w.M ≤ w.L.posPnl.toNat
  · obtain ⟨t', _, _, run', _, _, ct, _, _⟩ :=
      settle_general_exists w.frame w.idx w.slot w.reads room r.side r.risk r.active r.syncFits lossLe
        r.posLeTot r.totWinPool r.totLossPool r.pnlWinFit r.pnlMidRes r.gainCapFit r.gainDexCapFit
    injection run.symm.trans run' with _ ht
    subst ht
    rw [ct.rl]
    rfl
  · have losing : kSideOf w.L w.M < w.L.entryK := by
      by_cases hk : kSideOf w.L w.M < w.L.entryK
      · exact hk
      · exact False.elim (lossLe ((by rw [legLossNat, ite_eq_right hk] : legLossNat w.L w.M = 0) ▸ Nat.zero_le _))
    have solvent : legLossNat w.L w.M ≤ w.L.posPnl.toNat + w.H.capital.toNat + w.L.lockedMm.toNat := by
      unfold legShortfallNat at zero
      omega
    obtain ⟨t', _, _, _, _, run', ct, _, _, hPnl, _, _, _⟩ :=
      AbstractLiqMultiFinalB.settle_solvent_loss_exists_mm w.frame w.idx w.slot w.reads room r.side r.risk r.active
        losing solvent r.posLeTot r.lockLe r.debitLe r.insFit r.totalInsFit r.poolFit r.resFit r.fits r.totPool
        r.pnlTot r.pnlPool r.pnlRes r.capFit r.dexCapFit
    injection run.symm.trans run' with _ ht
    subst ht
    rw [ct.rl]
    exact hPnl

/-- Mode 1 conditions without a caller-supplied `posPnl = 0` assumption on the takeover leg. -/
structure Mode1MtmConditionsNoPnl (input : Ptr) (s : SvmState) where
  wire : Mode1MtmWire input s
  settlement : SolventSettlementResources wire.D wire.M wire.H wire.L
  continuation : ∀ t D M H L,
    settleAndRefreshLeg wire.d wire.m wire.p wire.i wire.slot false wire.sIn = .ok 0 t →
    Ctx wire.sIn t wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L → L.posPnl = 0 →
    Nonempty {r : Mode1FreshResources wire t H L //
      ∀ b, checkAllLegsFreshLoop wire.p
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp wire.slot 0 false
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t) = .ok () b →
        Ctx wire.sIn b wire.d wire.m wire.p (legPtrAt wire.p wire.i) D M H L →
        Nonempty (AbstractLiqMultiCompleteA.Mode1PostFreshResources wire b
          (freshSetupState wire.mkt wire.pid r.trailStart
            (if wire.nAcc > 9 then wire.nAcc - 9 else 0) t).stackSp D M H L)}

/-- Settlement establishes zero PnL, discharging `Mode1MtmConditions` from `Mode1MtmConditionsNoPnl`. -/
def Mode1MtmConditionsNoPnl.withPnl {x : Ptr} {s : SvmState} (h : Mode1MtmConditionsNoPnl x s)
    (zero : legShortfallNat h.wire.H h.wire.L h.wire.M = 0) :
    AbstractLiqMultiCompleteB.Mode1MtmConditions x s where
  wire := h.wire
  settlement := h.settlement
  continuation := fun t D M H L settle ct =>
    h.continuation t D M H L settle ct (ct.rl ▸ solvent_pnl_zero h.wire h.settlement zero settle)

/-- Target-only resources for selected underfunded liquidation. -/
structure CompleteResourcesSelected (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : AbstractLiqMultiCompleteA.MultiLegMode0Conditions input s //
      activeLegCount h.sIn p = activeLegCount sIn p ∧ AccountView.dataPtr h.victim = p ∧
      h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditionsNoPnl input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧ h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}
  targetMtm : legShortfallNat H L M = 0 →
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps

/-- A target leg `i` is open and individually underfunded relative to its cached maintenance margin. -/
def Underfunded (u : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  legIsOpen (Leg.read u (legPtrAt p i)) = true ∧
  (PortfolioHeader.read u p).capital.toNat + (Leg.read u (legPtrAt p i)).lockedMm.toNat +
    (Leg.read u (legPtrAt p i)).posPnl.toNat < (Leg.read u (legPtrAt p i)).cachedMm.toNat

/-- Strict liquidation progress on the selected leg `i` via real compiled `Core.dispatch`. -/
def Progress (x : Ptr) (s u : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Prop :=
  ∃ (mode : UInt8) (t : SvmState),
    ((mode = 0 ∧ 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M) ∨
      (mode = 1 ∧ legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M = 0)) ∧
    Core.dispatch x s = .ok () t ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat < (Leg.read u (legPtrAt p i)).rawBasis.toNat ∧
    (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read u p).totalMm.toNat ∧
    activeLegCount t p < activeLegCount u p

private theorem mode0_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (positive : 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M)
    (r : Nonempty {h : AbstractLiqMultiCompleteA.MultiLegMode0Conditions x s //
      activeLegCount h.sIn p = activeLegCount u p ∧ AccountView.dataPtr h.victim = p ∧
      h.i = i ∧ h.M = M ∧ h.H = PortfolioHeader.read u p ∧ h.L = Leg.read u (legPtrAt p i)}) :
    Progress x s u p i M := by
  obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r
  obtain ⟨t, -, run, post⟩ := multiLeg_mode0_constructive h
  obtain ⟨-, -, count, -, -, -, mm, -, raw, -⟩ := post
  refine ⟨0, t, Or.inl ⟨rfl, positive⟩, run, ?_⟩
  have drop : activeLegCount t (AccountView.dataPtr h.victim) <
      activeLegCount h.sIn (AccountView.dataPtr h.victim) := by omega
  rw [hp, hs] at drop
  simpa only [hp, idx, hh, hl] using And.intro raw (And.intro mm drop)

private theorem mode1_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (zero : legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M = 0)
    (r : Nonempty {h : Mode1MtmConditionsNoPnl x s //
      h.wire.sIn = u ∧ h.wire.p = p ∧ h.wire.i = i ∧
      h.wire.M = M ∧ h.wire.H = PortfolioHeader.read u p ∧ h.wire.L = Leg.read u (legPtrAt p i)})
    (mkBreach : ∀ {h : Mode1MtmConditionsNoPnl x s}, h.wire.sIn = u → h.wire.p = p → h.wire.i = i →
      h.wire.M = M → h.wire.H = PortfolioHeader.read u p → h.wire.L = Leg.read u (legPtrAt p i) →
      TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L) :
    Progress x s u p i M := by
  obtain ⟨⟨h, hs, hp, hi, hm, hh, hl⟩⟩ := r
  have bundle := mkBreach hs hp hi hm hh hl
  have hz : legShortfallNat h.wire.H h.wire.L h.wire.M = 0 := by simpa only [hh, hl, hm] using zero
  obtain ⟨t, run, raw, mm, count⟩ := multiLeg_mode1_mtm_constructive (h.withPnl hz) bundle hz
  change (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat at raw
  change (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat at mm
  change activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p at count
  refine ⟨1, t, Or.inr ⟨rfl, zero⟩, run, ?_⟩
  simpa only [hs, hp, hi, hh, hl] using And.intro raw (And.intro mm count)

/-- Selected-target multi-leg liquidation theorem: quantifies resources only over the chosen
underfunded target leg `i`, dropping `PortfolioSynced`. -/
theorem liquidate_selected {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (coh : PortfolioMarginCoherent u p) (hi : i.toNat < 8) (under : Underfunded u p i)
    (r : CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  have _ := hi
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M
  · exact mode0_progress positive (r.mode0 positive)
  · have zero : legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M = 0 := by omega
    exact mode1_progress zero (r.mode1 zero) fun hs hp idx hm hh hl => by
      rw [hs, hp, idx, hm, hh, hl]
      have hPos : 0 < (Leg.read u (legPtrAt p i)).cachedMm.toNat := by
        have := under.2
        omega
      exact ⟨coh, rfl, rfl, hPos, Nat.lt_of_lt_of_le (r.targetMtm zero) (Nat.le_add_right _ _)⟩

/-- Clean selected-target API with no caller-supplied takeover PnL or portfolio synchronization. -/
theorem liquidate_selected_clean {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (coh : PortfolioMarginCoherent u p) (hi : i.toNat < 8) (under : Underfunded u p i)
    (r : CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := liquidate_selected coh hi under r

/-- Existential wrapper: whenever any coherent portfolio has an underfunded target leg `i`
with selected-target resources, real `Core.dispatch` achieves strict liquidation progress. -/
theorem liquidate_exists_selected {p : Ptr} {u : SvmState} (coh : PortfolioMarginCoherent u p)
    (hSel : ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market), i.toNat < 8 ∧ Underfunded u p i ∧
      Nonempty (CompleteResourcesSelected x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)))) :
    ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market), i.toNat < 8 ∧ Progress x s u p i M := by
  obtain ⟨i, x, s, M, hi, under, ⟨r⟩⟩ := hSel
  exact ⟨i, x, s, M, hi, liquidate_selected coh hi under r⟩

/-- Exact live post-settlement liquidation trigger at the current mark `M`. -/
def LiveBreach (H : PortfolioHeader) (L : Leg) (M : Market) : Prop :=
  0 < legShortfallNat H L M ∨
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
      newMarginNat L M M.mmBps + legLossNat L M

/-- Selected live target leg `i` at mark `M`, without requiring stored `Underfunded`. -/
structure LiveTarget (u : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Prop where
  coherent : PortfolioMarginCoherent u p
  idx : i.toNat < 8
  openLeg : legIsOpen (Leg.read u (legPtrAt p i)) = true
  cachedPositive : 0 < (Leg.read u (legPtrAt p i)).cachedMm.toNat
  breach : LiveBreach (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M

/-- Selected-target execution resources keyed only to the live shortfall split. -/
structure LiveSelectedResources (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : AbstractLiqMultiCompleteA.MultiLegMode0Conditions input s //
      activeLegCount h.sIn p = activeLegCount sIn p ∧ AccountView.dataPtr h.victim = p ∧
      h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditionsNoPnl input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧ h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}

theorem live_breach_of_issue_cond {H : PortfolioHeader} {L : Leg} {M : Market}
    (h : 0 < legShortfallNat H L M ∨
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M < newMarginNat L M M.mmBps) :
    LiveBreach H L M := h.elim Or.inl fun hlt => Or.inr (by omega)

theorem live_zero_target {H : PortfolioHeader} {L : Leg} {M : Market}
    (breach : LiveBreach H L M) (zero : legShortfallNat H L M = 0) :
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
      newMarginNat L M M.mmBps + legLossNat L M :=
  breach.elim (fun pos => by omega) id

theorem live_mode0_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (positive : 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := mode0_progress positive (r.mode0 positive)

theorem live_mode1_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market} (tgt : LiveTarget u p i M)
    (zero : legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M = 0)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M :=
  mode1_progress zero (r.mode1 zero) fun hs hp hi hm hh hl => by
    rw [hs, hp, hi, hm, hh, hl]
    exact ⟨tgt.coherent, rfl, rfl, tgt.cachedPositive, live_zero_target tgt.breach zero⟩

/-- Selected-target liquidation completeness keyed to the live post-settlement breach at `M`. -/
theorem liquidate_selected_live {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market} (tgt : LiveTarget u p i M)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M
  · exact live_mode0_progress positive r
  · exact live_mode1_progress tgt (by omega) r

/-- Existential wrapper: whenever any coherent portfolio has an open leg with a live breach at `M`
and selected-target resources, real `Core.dispatch` achieves strict progress. -/
theorem liquidate_exists_live {p : Ptr} {u : SvmState}
    (hSel : ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market), LiveTarget u p i M ∧
      Nonempty (LiveSelectedResources x s u p i M (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)))) :
    ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market), i.toNat < 8 ∧ Progress x s u p i M := by
  obtain ⟨i, x, s, M, tgt, ⟨r⟩⟩ := hSel
  exact ⟨i, x, s, M, tgt.idx, liquidate_selected_live tgt r⟩

end Percolator.Verify.AbstractLiqLiveSelected

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqLiveSelected."
