import Percolator.Verify.AbstractLiqMultiFinalH
import LeanSVM.Verify.Hygiene
/-! Live winner realization: the saturating front capacity, the three `Payout` outcomes and the constructive
`realizeFrontedPnl` / `realizeWinnerPnl` witnesses. -/
namespace Percolator.Verify.AbstractLiveRefresh
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiCoverA AbstractLiqMultiCoverB
open AbstractLiqMultiFinalA Percolator.Verify.AbstractWindDownAndLiveness
open AbstractLiqMultiExistsA
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiqForwardHelpers
/-- Saturating insurance NAV, exactly as in the runtime. -/
def frontNav (M : Market) : UInt64 :=
  if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
  else M.insurance + M.insFronted
def frontCap (M : Market) : UInt64 :=
  if M.maxFrontBps.toUInt64 == BPS_DEN then frontNav M
  else UInt64.ofNat ((frontNav M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat)
def frontAvail (M : Market) : UInt64 :=
  if frontCap M > M.insFronted then
    if frontCap M - M.insFronted < M.insurance then frontCap M - M.insFronted else M.insurance
  else 0
/-- Pure description of the three active-market winner outcomes. No execution premise. -/
inductive Payout (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64) :
    Dex → Market → PortfolioHeader → UInt64 → Prop
  | deferred : Payout D M H pp D M H pp
  | pool : Payout D M H pp
      { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
      { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } 0
  | fronted : Payout D M H pp
      { D with totalResidual := D.totalResidual - minU pp M.realizedPool, totalInsurance := D.totalInsurance - (pp -
        minU pp M.realizedPool), totalCapital := D.totalCapital + pp }
      { M with realizedPool := M.realizedPool - minU pp M.realizedPool, insurance := M.insurance - (pp - minU pp
        M.realizedPool), insFronted := M.insFronted + (pp - minU pp M.realizedPool), cumFronted := M.cumFronted + (pp -
        minU pp M.realizedPool), totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } 0
/-- Checked arithmetic obligations for realization. The funding test itself is unrestricted. -/
structure PayoutFits (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64) : Prop where
  posTot : pp.toNat ≤ M.totalPosPnl.toNat
  residual : (minU pp M.realizedPool).toNat ≤ D.totalResidual.toNat
  insurance : M.totalPosPnl ≤ M.realizedPool + frontAvail M → (pp - minU pp M.realizedPool).toNat ≤ M.insurance.toNat
  totalInsurance : M.totalPosPnl ≤ M.realizedPool + frontAvail M →
    (pp - minU pp M.realizedPool).toNat ≤ D.totalInsurance.toNat
  fronted : M.totalPosPnl ≤ M.realizedPool + frontAvail M →
    M.insFronted.toNat + (pp - minU pp M.realizedPool).toNat < 2 ^ 64
  capital : H.capital.toNat + pp.toNat < 2 ^ 64
  totalCapital : D.totalCapital.toNat + pp.toNat < 2 ^ 64
  available : M.realizedPool.toNat + (frontAvail M).toNat < 2 ^ 64
  cap : (frontNav M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat < 2 ^ 64
private theorem afterAction {α β : Type} {op : SolanaM α} {k : α → SolanaM β} {s : SvmState} {Q : β → SvmState → Prop}
    (run : ∃ a t, op s = .ok a t) (next : ∀ a t, (op >>= pure) s = .ok a t → ExecAuto.ExecOk (k a) t Q) :
    ExecAuto.ExecOk (op >>= k) s Q := by
  obtain ⟨a, t, h⟩ := run
  exact ExecAuto.ExecOk.bind_of_eq h (next a t (bind_step h rfl))
local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAction $run fun _ _ $h => ?_
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))
/-- Constructive fronting, including the insufficient-total-funding branch. -/
theorem fronted_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pp : UInt64) (fits : PayoutFits D M H pp) :
    ∃ r t D' M' H', realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M) s = .ok r t ∧
      Ctx s0 t d m p lp D' M' H' L ∧ Payout D M H pp D' M' H' r := by
  suffices ExecAuto.ExecOk (realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M)) s
      (fun r t => ∃ D' M' H', Ctx s0 t d m p lp D' M' H' L ∧ Payout D M H pp D' M' H' r) by
    obtain ⟨r, t, run, D', M', H', ct, pay⟩ := this
    exact ⟨r, t, D', M', H', run, ct, pay⟩
  unfold realizeFrontedPnl
  refine ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ s fits.available) ?_
  by_cases funded : (decide (M.realizedPool + frontAvail M ≥ M.totalPosPnl) &&
      decide (pp ≤ M.totalPosPnl)) = true
  · rw [ite_eq_left funded]
    have funding : M.totalPosPnl ≤ M.realizedPool + frontAvail M := by
      exact ((Bool.and_eq_true ..).mp funded).1 |> of_decide_eq_true
    have rLe : (minU pp M.realizedPool).toNat ≤ M.realizedPool.toNat := by
      rw [minU_toNat]
      exact Nat.min_le_right _ _
    dsimp only
    by_cases rpos : (if pp < M.realizedPool then pp else M.realizedPool) > 0
    case' pos =>
      rw [ite_eq_left rpos]
      live_act h op17_sub_ok (show _ ≤ (Market.read _ m).realizedPool.toNat from c.rm ▸ rLe)
      live_act h op17_sub_ok (show _ ≤ (Dex.read _ d).totalResidual.toNat from c.rd ▸ fits.residual)
    case' neg => rw [ite_eq_right rpos]
    all_goals
      by_cases ipos : pp - (if pp < M.realizedPool then pp else M.realizedPool) > 0
      case' pos =>
        rw [ite_eq_left ipos]
        live_act h op17_sub_ok (show _ ≤ (Market.read _ m).insurance.toNat from c.rm ▸ fits.insurance funding)
        live_act h op17_sub_ok (show _ ≤ (Dex.read _ d).totalInsurance.toNat from c.rd ▸ fits.totalInsurance funding)
        live_act h op17_add_ok (show (Market.read _ m).insFronted.toNat + _ < _ from c.rm ▸ fits.fronted funding)
        refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.cumFronted c.rm) ?_
        live_act h ⟨(), _, rfl⟩
      case' neg => rw [ite_eq_right ipos]
      all_goals
        live_act h op17_add_ok (show (PortfolioHeader.read _ p).capital.toNat + _ < _ from c.rh ▸ fits.capital)
        live_act h op17_add_ok (show (Dex.read _ d).totalCapital.toNat + _ < _ from c.rd ▸ fits.totalCapital)
        live_act h op17_sub_ok (show _ ≤ (Market.read _ m).totalPosPnl.toNat from c.rm ▸ fits.posTot)
        refine ⟨0, _, rfl, _, _, _, ?_, Payout.fronted⟩
        try have rz := u64_eq_zero_of_not_pos rpos
        try have iz := u64_eq_zero_of_not_pos ipos
        simp_all only [minU, UInt64.sub_zero, UInt64.add_zero]
  · rw [ite_eq_right funded]
    exact ⟨pp, s, rfl, D, M, H, c, Payout.deferred⟩
/-- Realized, fronted and deferred outcomes, without an oracle-age assumption. -/
theorem winner_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i)) {s0 s : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (active : M.status = STATUS_ACTIVE) (fits : PayoutFits D M H pp) :
    ∃ r t D' M' H', realizeWinnerPnl d m p pp s = .ok r t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧ Payout D M H pp D' M' H' r := by
  by_cases zero : pp = 0
  · subst zero
    exact ⟨0, s, D, M, H, rfl, c, Payout.deferred⟩
  by_cases pool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat
  · have ppool : pp.toNat ≤ M.realizedPool.toNat := Nat.le_trans fits.posTot pool
    have mn : minU pp M.realizedPool = pp := by
      apply UInt64.toNat_inj.mp
      rw [minU_toNat, Nat.min_eq_left ppool]
    obtain ⟨t, run, -, ct⟩ := realize_paid_exists f c pp active pool fits.posTot ppool
      (mn ▸ fits.residual) fits.capital fits.totalCapital
    exact ⟨0, t, _, _, _, run, ct, Payout.pool⟩
  suffices ExecAuto.ExecOk (realizeWinnerPnl d m p pp) s
      (fun r t => ∃ D' M' H', Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧
        Payout D M H pp D' M' H' r) by
    obtain ⟨r, t, run, D', M', H', ct, pay⟩ := this
    exact ⟨r, t, D', M', H', run, ct, pay⟩
  unfold realizeWinnerPnl
  rw [ite_eq_right (by simpa using zero)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.realizedPool c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.totalPosPnl c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.status c.rm) ?_
  rw [ite_eq_right (by simp [active]), ite_eq_right (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact fun h => pool h.1)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.maxFrontBps c.rm) ?_
  split
  · refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insurance c.rm) ?_
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insFronted c.rm) ?_
    change ExecAuto.ExecOk (do
      let cap ← if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
        else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN
      realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl
        (if cap > M.insFronted then
          if cap - M.insFronted < M.insurance then cap - M.insFronted else M.insurance else 0)) s _
    have capRun : ∃ a, (if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
        else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN) s = .ok (frontCap M) a ∧
        MemStackOr s a (fun _ => False) := by
      by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
      · exact ⟨s, by simp [full, frontCap], MemStackOr.refl _ _⟩
      · obtain ⟨q, a, run, val, -, -, mem, -⟩ := mulDiv64_succeeds_full
          (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN s (by decide) fits.cap room
        have eq : q = frontCap M := by
          apply UInt64.toNat_inj.mp
          simp only [frontCap, full, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.cap]
          exact val
        exact ⟨a, by simpa [full, eq] using run, memStackOr_false_of_stack mem⟩
    obtain ⟨a, run, mem⟩ := capRun
    by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals
      simp only [full, Bool.false_eq_true, ↓reduceIte] at run ⊢
      refine ExecAuto.ExecOk.bind_of_eq run ?_
      obtain ⟨r, t, D', M', H', run, ct, pay⟩ := fronted_exists f (c.stackOnly f mem) pp fits
      exact ⟨r, t, run, D', M', H', ct, pay⟩
  · exact ⟨pp, s, rfl, D, M, H, c, Payout.deferred⟩
end Percolator.Verify.AbstractLiveRefresh
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveRefresh."
