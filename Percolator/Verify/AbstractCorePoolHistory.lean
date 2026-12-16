import Percolator.Verify.AbstractCorePoolHistoryExec
namespace Percolator.Verify.AbstractCorePoolHistory
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator InsuranceModule
open TypedChainComposition AbstractInsuranceSpecs TypedModuleMathAndIns
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveClaim
open AbstractCoreLiveTradeCore
open AbstractCorePoolNav
open TypedInsCpiNonVacuity
/-- Induction over committed transactions constructs the compiled trace, erasing only
stutters. The same induction derives `Good` and financial edge facts at every chain edge. -/
theorem history_projects_compiled_pool_trace {w : TypedWorld} {t : Tracking w}
    {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (history : CommittedPoolHistory t a log b) (initial : a.nav.Good) :
    ∃ projected, CompiledCorePoolTrace w t.key t.insPool t.bufPool t.cap a.nav projected b.nav ∧
      b.nav.Good ∧ ∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav) := by
  induction history with
  | refl => exact ⟨[], .refl _, initial, by simp⟩
  | @snoc mid last log history step ih =>
    obtain ⟨projected, trace, good, edges⟩ := ih
    have finish (lastGood : last.nav.Good)
        (facts : PoolNavEdgeFacts t.cap mid.nav last.nav ∨ last.nav = mid.nav) :
        ∀ edge ∈ log ++ [(mid, last)], edge.1.nav.Good ∧ edge.2.nav.Good ∧
          (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav) := by
      intro edge member
      rcases List.mem_append.mp member with old | new
      · exact edges edge old
      · exact List.mem_singleton.mp new ▸ ⟨good, lastGood, facts⟩
    rcases pool_projection_step_or_stutter step good with real | stutter
    · obtain ⟨real, lastGood, facts⟩ := real
      exact ⟨projected ++ [(mid.nav, last.nav)], trace.snoc real, lastGood,
        finish lastGood (Or.inl facts)⟩
    · have lastGood : last.nav.Good := stutter ▸ good
      exact ⟨projected, stutter.symm ▸ trace, lastGood, finish lastGood (Or.inr stutter)⟩
/-- End-to-end Insurance + Buffer NAV for committed chain histories.

Initialization must supply positive insurance and buffer shares and zero resolved fronting.
`Bound` pins initialized pool owner, magic, kind, market incarnation, authorities and exact
serialized shares/cash. Every Core call supplies `w.Inv` and the standard typed execution
premises, unsigned pool authorities and framed shares. Module calls execute compiled dispatch
on the serialized transaction, commit its output, use compiled Core CPIs with default SPL
semantics, and supply the explicit layout/cash contracts in `InsuranceExecution` or
`BufferExecution`. Withdrawals retain positive shares. The tracked market remains live and
bound across lifecycle changes. Unrelated steps frame all three tracked accounts and ghost
counters. Resolution's zero-fronting preservation and all later `Good` states are derived,
not assumed. See `live_market_laws_do_not_imply_resolved_fronting_zero` for why `w.Inv`
alone cannot replace initialization. Insurance share price is monotone before resolution.
Buffer losses are accounted exactly, with fair share price on every non-charge edge.
-/
theorem history_pool_nav {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    {log : List (Snapshot t × Snapshot t)} (history : CommittedPoolHistory t a log b)
    (zero : ResolvedFrontedZero a.nav.market)
    (positive : 0 < a.nav.insuranceShares) (bufferPositive : 0 < a.nav.buffer.totalShares) :
    InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧ BufferTrace a.nav.buffer b.nav.buffer ∧
      b.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) ∧
      (acctMktStatus a.nav.market ≠ STATUS_RESOLVED → acctMktStatus b.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat) *
            b.nav.insuranceShares ≤
          ((acctMktInsurance b.nav.market).toNat + (acctMktInsFronted b.nav.market).toNat) *
            a.nav.insuranceShares) ∧
      a.nav.buffer.cash + (b.nav.buffer.cumIn - a.nav.buffer.cumIn) =
        b.nav.buffer.cash + (b.nav.buffer.cumOut - a.nav.buffer.cumOut) +
          (b.nav.buffer.cumCharged - a.nav.buffer.cumCharged) := by
  obtain ⟨projected, trace, _, edges⟩ := history_projects_compiled_pool_trace history
    ⟨zero, a.bound.cash, positive, bufferPositive⟩
  obtain ⟨insurance, buffer, good, _, price, accounting⟩ :=
    compiled_core_and_pool_trace_nav trace zero a.bound.cash positive bufferPositive
  exact ⟨insurance, buffer, good, edges, price, accounting⟩
end Percolator.Verify.AbstractCorePoolHistory
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolHistory."
