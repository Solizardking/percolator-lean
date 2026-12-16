import Percolator.Verify.AbstractResolvedSweepHelpers
/-!
# General `sweepResolvedDust` for all authority combinations (Issue #146 P1 #2)

Covers all 4 combinations of `insuranceAuth = 0 / ≠ 0` and `bufferAuth = 0 / ≠ 0` (and both
`rewardRecipient = 0 / ≠ 0`) in `Core.Kernels.sweepResolvedDust` under `SweepFits`.
-/
namespace Percolator.Verify.AbstractResolvedSweepGeneral
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open AbstractWindDownMulti TypedGeneralLiveness AbstractWindDownZeroPnlSweep AbstractWindDownZeroPnlResolve
open AbstractResolvedSweepHelpers
/-- General `Core.Kernels.sweepResolvedDust` proof covering ALL 8 combinations of
    `(insuranceAuth = 0 / ≠ 0, bufferAuth = 0 / ≠ 0, rewardRecipient = 0 / ≠ 0)` under `SweepFits`. -/
theorem sweep_resolved_general {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED) (hf : SweepFits D M) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      (Dex.read s' d).magic = D.magic ∧
      (Market.read s' m).magic = M.magic ∧ (Market.read s' m).dex = M.dex ∧
      (Market.read s' m).status = STATUS_RESOLVED ∧ (Market.read s' m).totalPosPnl = 0 ∧
      (Market.read s' m).realizedPool = 0 ∧ (Market.read s' m).insFronted = 0 ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  subst hD hM
  suffices run : ExecOk (Core.Kernels.sweepResolvedDust d m) s (fun _ t => Step d m s t 0 ∧
      (Market.read t m).realizedPool = 0 ∧ (Market.read t m).insFronted = 0) by
    obtain ⟨⟨⟩, t, run, st, pool, fronted⟩ := run
    exact ⟨t, run, st.dmagic, st.keep.1, st.keep.2.1, st.keep.2.2.1.trans hSt, st.keep.2.2.2.trans hP, pool,
      fronted, st.mem⟩
  have done {t : SvmState} (st : Step d m s t 0) (pool : (Market.read t m).realizedPool = 0)
      (fronted : (Market.read t m).insFronted = 0) : ExecOk (pure ()) t (fun _ t => Step d m s t 0 ∧
        (Market.read t m).realizedPool = 0 ∧ (Market.read t m).insFronted = 0) := ⟨(), t, rfl, st, pool, fronted⟩
  unfold Core.Kernels.sweepResolvedDust
  refine .bind_of_eq (fieldRun Market.totalPosPnl (rfl : Market.read s m = _)) ?_
  rw [hP, ite_eq_left (by decide)]
  refine .bind_of_eq (pubkeyIsZero_eq _ _) (.bind_of_eq (pubkeyIsZero_eq _ _)
    (.bind_of_eq (fieldRun Market.realizedPool (rfl : Market.read s m = _)) ?_))
  dsimp only
  generalize decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero) = noIns
  generalize decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero) = noRew
  generalize tailEq : (Market.get_status m >>= _) = tail
  have finish {t : SvmState} (st : Step d m s t 0) (pool : (Market.read t m).realizedPool = 0) :
      ExecOk tail t (fun _ t => Step d m s t 0 ∧ (Market.read t m).realizedPool = 0 ∧
        (Market.read t m).insFronted = 0) := by
    subst tailEq
    refine .bind_of_eq (fieldRun Market.status (rfl : Market.read t m = _)) ?_
    rw [st.keep.2.2.1, hSt, ite_eq_left (by decide)]
    refine set_fronted dspan mspan disj st.carry fun t1 s1 fr => ?_
    generalize bufEq : (Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth m) >>= _) = buf
    have last {u : SvmState} (s2 : Step d m t1 u 0) : ExecOk buf u (fun _ t => Step d m s t 0 ∧
        (Market.read t m).realizedPool = 0 ∧ (Market.read t m).insFronted = 0) := by
      subst bufEq
      have close {v : SvmState} (s3 : Step d m u v 0) := done (((st.trans s1).trans s2).trans s3)
        (s3.zero.1 (s2.zero.1 (s1.zero.1 pool))) (s3.zero.2 (s2.zero.2 fr))
      refine .bind_of_eq (pubkeyIsZero_eq _ _) ?_
      split
      · refine .bind_of_eq (fieldRun Market.buffer (rfl : Market.read u m = _)) ?_
        split
        · split
          · exact take_buf dspan mspan disj s2.carry fun _ a => give_rew dspan mspan disj a.carry fun _ b =>
              close (a.trans b)
          · split
            · exact take_buf dspan mspan disj s2.carry fun _ a => give_ins dspan mspan disj a.carry fun _ b =>
                close (a.trans b)
            · exact close (.refl s2.carry)
        · exact close (.refl s2.carry)
      · exact close (.refl s2.carry)
    split
    · refine .bind_of_eq (fieldRun Market.insurance (rfl : Market.read t1 m = _)) ?_
      split
      · exact take_ins dspan mspan disj s1.carry fun _ a => give_rew dspan mspan disj a.carry fun _ b =>
          last (a.trans b)
      · exact last (.refl s1.carry)
    · exact last (.refl s1.carry)
  by_cases pos : (Market.read s m).realizedPool > 0
  · rw [ite_eq_left pos]
    refine take_pool dspan mspan disj hf.carry fun t a pz => ?_
    have fin {u : SvmState} (b : Step d m t u 0) := finish (a.trans b) (b.zero.1 pz)
    split
    · exact give_ins dspan mspan disj a.carry fun _ b => fin b
    · split
      · exact give_rew dspan mspan disj a.carry fun _ b => fin b
      · exact give_ins dspan mspan disj a.carry fun _ b => fin b
  · rw [ite_eq_right pos]
    exact finish (.refl hf.carry) (u64_zero_of_not_pos' pos)
end Percolator.Verify.AbstractResolvedSweepGeneral
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedSweepGeneral."
