import Percolator.Verify.TypedLiveRefresh
import LeanSVM.Verify.Hygiene

/-!
Non-deferred live-market `realizeWinnerPnl` on any funded `STATUS_ACTIVE` market:
proves `realizeWinnerPnl` takes a full-payout branch (`Payout.pool` or `Payout.fronted`),
returning `0` and adding exact `pp` into `PortfolioHeader.capital`.
-/

namespace Percolator.Verify.TypedLiveWinnerRealize

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiveRefresh

/-- Market has enough realized pool or authorized insurance fronting to pay all pending PnL. -/
def PoolOrFrontFunded (M : Market) : Prop :=
  M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨
  (0 < M.maxFrontBps.toNat ∧ M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (frontAvail M).toNat)

/-- Unified post-realization `Dex` record for both pool-paid and fronted full payouts. -/
def realizeD (D : Dex) (M : Market) (pp : UInt64) : Dex :=
  let fromR := minU pp M.realizedPool
  let fromIns := pp - fromR
  { D with totalResidual := D.totalResidual - fromR,
           totalInsurance := D.totalInsurance - fromIns,
           totalCapital := D.totalCapital + pp }

/-- Unified post-realization `Market` record for both pool-paid and fronted full payouts. -/
def realizeM (M : Market) (pp : UInt64) : Market :=
  let fromR := minU pp M.realizedPool
  let fromIns := pp - fromR
  { M with realizedPool := M.realizedPool - fromR,
           insurance := M.insurance - fromIns,
           insFronted := M.insFronted + fromIns,
           cumFronted := M.cumFronted + fromIns,
           totalPosPnl := M.totalPosPnl - pp }

/-- Unified post-realization `PortfolioHeader` record: full `pp` is added to `capital`. -/
def realizeH (H : PortfolioHeader) (pp : UInt64) : PortfolioHeader :=
  { H with capital := H.capital + pp }

private theorem realize_pool_eq_unified (D : Dex) (M : Market) (pp : UInt64)
    (hLe : pp.toNat ≤ M.realizedPool.toNat) :
    { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp } =
      realizeD D M pp ∧
    { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp } =
      realizeM M pp := by
  have hMin : minU pp M.realizedPool = pp := by
    apply UInt64.toNat_inj.mp
    rw [minU_toNat, Nat.min_eq_left hLe]
  simp only [realizeD, realizeM, hMin, UInt64.sub_self, UInt64.sub_zero, UInt64.add_zero]
  exact ⟨trivial, trivial⟩

private theorem afterAction {α β : Type} {op : SolanaM α} {k : α → SolanaM β}
    {s : SvmState} {Q : β → SvmState → Prop}
    (run : ∃ a t, op s = .ok a t)
    (next : ∀ a t, (op >>= pure) s = .ok a t → ExecAuto.ExecOk (k a) t Q) :
    ExecAuto.ExecOk (op >>= k) s Q := by
  obtain ⟨a, t, h⟩ := run
  exact ExecAuto.ExecOk.bind_of_eq h (next a t (bind_step h rfl))

local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAction $run fun _ _ $h => ?_
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

private theorem fronted_funded_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pp : UInt64)
    (funded : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (frontAvail M).toNat)
    (fits : PayoutFits D M H pp) :
    ∃ t, realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M) s = .ok 0 t ∧
      Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H pp) L := by
  suffices ExecAuto.ExecOk (realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M)) s
      (fun r t => r = 0 ∧ Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H pp) L) by
    obtain ⟨r, t, run, rfl, ct⟩ := this
    exact ⟨t, run, ct⟩
  unfold realizeFrontedPnl
  refine ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ s fits.available) ?_
  have hCond : (decide (M.realizedPool + frontAvail M ≥ M.totalPosPnl) &&
      decide (pp ≤ M.totalPosPnl)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
      u64_add_toNat_noWrap fits.available]
    exact ⟨funded, fits.posTot⟩
  rw [ite_eq_left hCond]
  have funding : M.totalPosPnl ≤ M.realizedPool + frontAvail M :=
    of_decide_eq_true ((Bool.and_eq_true ..).mp hCond).1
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
      live_act h op17_sub_ok
        (show _ ≤ (Market.read _ m).insurance.toNat from c.rm ▸ fits.insurance funding)
      live_act h op17_sub_ok
        (show _ ≤ (Dex.read _ d).totalInsurance.toNat from c.rd ▸ fits.totalInsurance funding)
      live_act h op17_add_ok
        (show (Market.read _ m).insFronted.toNat + _ < _ from c.rm ▸ fits.fronted funding)
      refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.cumFronted c.rm) ?_
      live_act h ⟨(), _, rfl⟩
    case' neg => rw [ite_eq_right ipos]
    all_goals
      live_act h op17_add_ok
        (show (PortfolioHeader.read _ p).capital.toNat + _ < _ from c.rh ▸ fits.capital)
      live_act h op17_add_ok
        (show (Dex.read _ d).totalCapital.toNat + _ < _ from c.rd ▸ fits.totalCapital)
      live_act h op17_sub_ok
        (show _ ≤ (Market.read _ m).totalPosPnl.toNat from c.rm ▸ fits.posTot)
      refine ⟨0, _, rfl, rfl, ?_⟩
      try have rz := u64_eq_zero_of_not_pos rpos
      try have iz := u64_eq_zero_of_not_pos ipos
      simp_all only [realizeD, realizeM, realizeH, minU, UInt64.sub_zero, UInt64.add_zero]

/-- Non-deferred `realizeWinnerPnl` on any funded `STATUS_ACTIVE` market: returns `0` and
transfers exact `pp` into `PortfolioHeader.capital`. -/
theorem realizeWinnerPnl_funded_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (active : M.status = STATUS_ACTIVE) (funded : PoolOrFrontFunded M)
    (fits : PayoutFits D M H pp) :
    ∃ t, realizeWinnerPnl d m p pp s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) (realizeD D M pp) (realizeM M pp) (realizeH H pp) L := by
  by_cases zero : pp = 0
  · subst zero
    have ⟨hd, hm⟩ := realize_pool_eq_unified D M 0 (Nat.zero_le _)
    refine ⟨s, rfl, ?_⟩
    rw [← hd, ← hm]
    simpa only [realizeH, UInt64.sub_zero, UInt64.add_zero] using c
  have hPpPos : 0 < pp.toNat := Nat.pos_of_ne_zero fun h => zero (UInt64.toNat_inj.mp h)
  by_cases pool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat
  · have ppool : pp.toNat ≤ M.realizedPool.toNat := Nat.le_trans fits.posTot pool
    have mn : minU pp M.realizedPool = pp := UInt64.toNat_inj.mp (by rw [minU_toNat, Nat.min_eq_left ppool])
    obtain ⟨t, run, -, ct⟩ := realize_paid_exists f c pp active pool fits.posTot ppool
      (mn ▸ fits.residual) fits.capital fits.totalCapital
    have ⟨hd, hm⟩ := realize_pool_eq_unified D M pp ppool
    exact ⟨t, run, hd ▸ hm ▸ ct⟩
  have hFront : 0 < M.maxFrontBps.toNat ∧
      M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (frontAvail M).toNat :=
    funded.resolve_left pool
  have hTotPos : 0 < M.totalPosPnl.toNat := Nat.lt_of_lt_of_le hPpPos fits.posTot
  have hBps : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt16.lt_iff_toNat_lt,
      UInt64.lt_iff_toNat_lt, UInt16.toNat_zero, UInt64.toNat_zero]
    exact ⟨hFront.1, hTotPos⟩
  suffices ExecAuto.ExecOk (realizeWinnerPnl d m p pp) s
      (fun r t => r = 0 ∧ Ctx s0 t d m p (legPtrAt p i) (realizeD D M pp) (realizeM M pp)
        (realizeH H pp) L) by
    obtain ⟨r, t, run, rfl, ct⟩ := this
    exact ⟨t, run, ct⟩
  unfold realizeWinnerPnl
  rw [ite_eq_right (by simpa using zero)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.realizedPool c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.totalPosPnl c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.status c.rm) ?_
  rw [ite_eq_right (by simp [active]), ite_eq_right (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact fun h => pool h.1)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.maxFrontBps c.rm) ?_
  rw [ite_eq_left hBps]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insurance c.rm) ?_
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
      have eq : q = frontCap M := UInt64.toNat_inj.mp (by
        simp only [frontCap, full, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt fits.cap]
        exact val)
      exact ⟨a, by simpa [full, eq] using run, memStackOr_false_of_stack mem⟩
  obtain ⟨a, run, mem⟩ := capRun
  by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
  all_goals
    simp only [full, Bool.false_eq_true, ↓reduceIte] at run ⊢
    refine ExecAuto.ExecOk.bind_of_eq run ?_
    obtain ⟨t, hFRun, ct⟩ := fronted_funded_exists f (c.stackOnly f mem) pp hFront.2 fits
    exact ⟨0, t, hFRun, rfl, ct⟩

theorem free_of_side_ne {s : SvmState} {p i : Ptr}
    (side : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT) : freeLegIfEmpty p i s = .ok () s := by
  have hE : ¬ (s.readU8 (legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.lockedMmOff) == 0) = true := by
    simp [show s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT from side]
  by_cases hA : (s.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals
    obtain ⟨_, t, run, rfl⟩ : ExecAuto.ExecOk (freeLegIfEmpty p i) s (fun _ t => t = s) := by
      svm_fwd
    exact run

#print axioms realizeWinnerPnl_funded_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerRealize."

end Percolator.Verify.TypedLiveWinnerRealize
