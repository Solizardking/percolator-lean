import Percolator.Verify.TypedAgavePoolHistoryProjection
import Percolator.Verify.AbstractAuthenticModuleExec

/-!
Top-level Issue #133 unification (closing Astra 6.3 P1 findings #1, #2, #3):
- Explicit `Type`-valued `InterleavedPoolStep` and `InterleavedPoolTrace` (no proof irrelevance:
  the projected snapshot log has exact length `tr.length` and exact step-for-step chain endpoints
  `log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains`).
- Executes compiled `InsuranceModule.dispatch` in `.committed` CPI mode (`serializeLinkedCoreTx` +
  `AuthenticCpi w hCpi`) so BOTH Core DEX accounting AND SPL vault balances move atomically.
- ZERO assumed `hInvPost`, ZERO assumed post-snapshots, ZERO assumed readback equalities, and
  ZERO assumed unaffected-pool frames on any module or Core step.
-/
namespace Percolator.Verify.TypedAuthenticInterleavedPoolHistory

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.AbstractCoreLiveInsBuf
open Percolator.Verify.AbstractCoreLiveClaim Percolator.Verify.AbstractCoreLiveTradeCore
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAgavePoolHistoryProjection
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleExec

/-- One concrete step in an interleaved Agave/Core + compiled `InsuranceModule.dispatch` trace.
    Carries ONLY genuine transaction inputs, dispatch execution, and retained-share boundary:
    ZERO assumed post-invariants, ZERO assumed post-snapshots, ZERO assumed readbacks or frames. -/
inductive InterleavedPoolStep (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | agave {c1 c2 : AccountDb} (step : AgavePoolStep w t c1 c2) : InterleavedPoolStep w t c1 c2
  | insDeposit {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      InterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | bufDeposit {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      InterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | insWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
      (hRetain : ∀ p, c1.accts t.insPool = some p →
        (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      InterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | bufWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
      (hRetain : ∀ p, c1.accts t.bufPool = some p →
        (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      InterleavedPoolStep w t c1 (commitTx c1 metas sg post)

/-- Explicit `Type`-valued interleaved trace preserving exact length and intermediate `AccountDb`s. -/
inductive InterleavedPoolTrace (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : InterleavedPoolTrace w t c c
  | snoc {c0 c1 c2 : AccountDb}
      (pre : InterleavedPoolTrace w t c0 c1) (step : InterleavedPoolStep w t c1 c2) :
      InterleavedPoolTrace w t c0 c2

def InterleavedPoolTrace.length {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb} :
    InterleavedPoolTrace w t c0 cN → Nat
  | .refl _ => 0
  | .snoc pre _ => pre.length + 1

def InterleavedPoolTrace.chains {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb} :
    InterleavedPoolTrace w t c0 cN → List (AccountDb × AccountDb)
  | .refl _ => []
  | .snoc (c1 := c1) (c2 := c2) pre _ => pre.chains ++ [(c1, c2)]

private theorem bufferTrace_trans {a b c : BufferState}
    (h1 : BufferTrace a b) (h2 : BufferTrace b c) : BufferTrace a c := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact .step ih st

/-- Snapshot continuity of a projected edge log from `s0` to `sN`:
    empty log forces `s0 = sN`, and each edge `(a, b)` starts at the previous endpoint (`a = s0`)
    and hands off `b` to the remainder of the log. -/
def SnapLogContinuous {w : TypedWorld} {t : Tracking w} :
    Snapshot t → Snapshot t → List (Snapshot t × Snapshot t) → Prop
  | s0, sN, [] => s0 = sN
  | s0, sN, (a, b) :: rest => a = s0 ∧ SnapLogContinuous b sN rest

private theorem snapLogContinuous_append {w : TypedWorld} {t : Tracking w}
    {s0 s1 s2 : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (h : SnapLogContinuous s0 s1 log) :
    SnapLogContinuous s0 s2 (log ++ [(s1, s2)]) := by
  induction log generalizing s0 with
  | nil =>
    cases h
    exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases h with ⟨rfl, htl⟩
    exact ⟨rfl, ih htl⟩

/-- Lift one concrete `InterleavedPoolStep` to its post-snapshot, `w.Inv`, `Good`, and edge facts. -/
theorem interleaved_step_next {w : TypedWorld} {t : Tracking w} {s1 : Snapshot t} {c2 : AccountDb}
    (step : InterleavedPoolStep w t s1.chain c2) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) :
    ∃ s2 : Snapshot t, s2.chain = c2 ∧ w.Inv c2 ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ (PoolNavEdgeFacts t.cap s1.nav s2.nav ∨ s2.nav = s1.nav) := by
  cases step with
  | agave st =>
    obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next st env hInv hDex
    rcases pool_projection_step_or_stutter hCps hGood with ⟨_, hGood2, hFacts⟩ | hEq
    · exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
    · exact ⟨s2, hCh2, hInv2, hDex2, hEq ▸ hGood, Or.inr hEq⟩
  | insDeposit _ _ _ _ _ hB hAuth hLen hOp hPool0 hSign hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_insDeposit_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hSign hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | bufDeposit _ _ _ _ _ hB hAuth hLen hOp hPool0 hSign hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_bufDeposit_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hSign hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | insWithdraw _ _ _ _ _ hB hAuth hLen hOp hPool0 hRet hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_insWithdraw_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hRet hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | bufWithdraw _ _ _ _ _ hB hAuth hLen hOp hPool0 hRet hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_bufWithdraw_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hRet hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩

/-- Step-for-step projection of an explicit `InterleavedPoolTrace` preserving exact trace length,
    chain endpoints (`log.map ... = tr.chains`), snapshot continuity (`SnapLogContinuous s0 sN log`),
    `w.Inv`, `InsPoolTrace`, `BufferTrace`, `Good`, and per-edge `PoolNavEdgeFacts`. -/
theorem interleaved_pool_projects_history {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : InterleavedPoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (hGood0 : s0.nav.Good) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      SnapLogContinuous s0 sN log ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) := by
  induction tr with
  | refl =>
    exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, rfl, rfl, rfl, .refl _, .refl _, hGood0,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | @snoc c1 c2 pre step ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hLen, hChs, hCont, hIns1, hBuf1, hGood1, hEdges1⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hGood2, hEdge⟩ :=
      interleaved_step_next step env hInv1 hDex1 hGood1
    have hIns2 : InsPoolTrace t.cap s0.nav.insurance s2.nav.insurance := by
      rcases hEdge with hF | hEq
      · exact hIns1.trans hF.1
      · rw [hEq]
        exact hIns1
    have hBuf2 : BufferTrace s0.nav.buffer s2.nav.buffer := by
      rcases hEdge with hF | hEq
      · exact bufferTrace_trans hBuf1 hF.2.1
      · rw [hEq]
        exact hBuf1
    refine ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, ?_, ?_,
      snapLogContinuous_append hCont, hIns2, hBuf2, hGood2, ?_⟩
    · simp only [InterleavedPoolTrace.length, List.length_append, List.length_cons, List.length_nil, hLen]
    · simp only [InterleavedPoolTrace.chains, List.map_append, List.map_cons, List.map_nil, hChs, hCh2]
    · intro edge hMem
      rcases List.mem_append.mp hMem with hOld | hNew
      · exact hEdges1 edge hOld
      · have hEq := List.mem_singleton.mp hNew
        subst hEq
        exact ⟨hGood1, hGood2, hEdge⟩

/-- End-to-end pool NAV theorem over explicit `Type`-valued interleaved Agave/Core + authentic
    `.committed`-mode `InsuranceModule.dispatch` traces: preserves exact trace length, chain
    endpoints, snapshot continuity, `w.Inv cN`, `InsPoolTrace`, `BufferTrace`, `Good`,
    pre-resolution insurance NAV monotonicity, and exact buffer cash conservation. -/
theorem interleaved_agave_module_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : InterleavedPoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      SnapLogContinuous s0 sN log ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) ∧
      (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance s0.nav.market).toNat + (acctMktInsFronted s0.nav.market).toNat) *
            sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) *
            s0.nav.insuranceShares) ∧
      s0.nav.buffer.cash + (sN.nav.buffer.cumIn - s0.nav.buffer.cumIn) =
        sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
          (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  obtain ⟨log, sN, hChN, hInvN, -, hLen, hChs, hCont, hIns, hBuf, hGoodN, hEdges⟩ :=
    interleaved_pool_projects_history tr env hInv0 s0 hCh0 hDex0
      ⟨zero, s0.bound.cash, positive, bufPositive⟩
  refine ⟨log, sN, hChN, hInvN, hLen, hChs, hCont, hIns, hBuf, hGoodN, hEdges, ?_,
    bufferTrace_cash_conservation hBuf⟩
  intro hNe0 hNeN
  have hF0 : decide (acctMktStatus s0.nav.market = STATUS_RESOLVED) = false := decide_eq_false hNe0
  have hFN : decide (acctMktStatus sN.nav.market = STATUS_RESOLVED) = false := decide_eq_false hNeN
  have hIns' : InsPoolTrace t.cap
      ((acctMktInsurance s0.nav.market).toNat, (acctMktInsFronted s0.nav.market).toNat,
        s0.nav.insuranceShares, false) sN.nav.insurance := by
    unfold PoolNavState.insurance at hIns
    rw [hF0] at hIns
    exact hIns
  exact (insPoolTrace_nav_nondecreasing positive hIns').2 (by
    unfold PoolNavState.insurance
    exact hFN)

#print axioms interleaved_step_next
#print axioms interleaved_pool_projects_history
#print axioms interleaved_agave_module_pool_nav
end Percolator.Verify.TypedAuthenticInterleavedPoolHistory
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticInterleavedPoolHistory."
