import Percolator.Verify.TypedAgavePoolTrace

/-!
End-to-end projection of explicit `Type`-valued Agave traces (`AgavePoolTrace` and
`AgaveGeneralPoolTrace`) directly to `CommittedPoolHistory` and `history_pool_nav`,
preserving exact trace length and step-for-step chain endpoints (`log.map ... = tr.chains`),
and deriving `w.Inv`, `w.Frozen`, `Bound`, and share frames across all 21 compiled Core `LiveOp`s.
-/
namespace Percolator.Verify.TypedAgavePoolHistoryProjection
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.AbstractCoreLiveInsBuf
open Percolator.Verify.AbstractCoreLiveClaim Percolator.Verify.AbstractCoreLiveTradeCore
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreForeignPoolFrame
open Percolator.Verify.TypedAgavePoolTrace

private theorem exec_core_step_next {w : TypedWorld} {t : Tracking w} {s : Snapshot t}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (env : ModuleEnv w t) (hInv : w.Inv s.chain) (hDex : (mktOf s.nav.market).dex = w.dexKey)
    (hB : AgaveTxBounds s.chain metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hInsU : t.insPool ∉ sg) (hBufU : t.bufPool ∉ sg)
    (hScope : w.TxVaultScope s.chain metas sg ix hCpi) (hMatch : MatcherPreservesModule t.moduleId hCpi)
    (hNotRet : ∀ a, (executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix
      hCpi).accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
    ∃ s' : Snapshot t,
      s'.chain = executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi ∧
      w.Inv (executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi) ∧
      (mktOf s'.nav.market).dex = w.dexKey ∧ CommittedPoolStep t s s' := by
  cases hR : Core.dispatch ACC_MEM_LO (serializeTxWithCpi s.chain metas sg ix w.progId hCpi) with
  | err _ _ =>
    have hEq : executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi = s.chain := by
      unfold executeChainTxnWithCpi
      simp only [hR]
    exact ⟨s, hEq.symm, hEq.symm ▸ hInv, hDex,
      .typed (.failed s.chain) (.idle (.failed s.chain) rfl rfl rfl ⟨rfl, rfl, rfl⟩)⟩
  | ok u post =>
    cases u
    have hEq : executeChainTxnWithCpi s.chain w.progId Core.dispatch metas sg ix hCpi =
        commitTx s.chain metas sg post := by
      unfold executeChainTxnWithCpi
      simp only [hR]
    obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op hR
    have valid := serializeTxWithCpi_valid_input_of_bounds s.chain metas sg ix w.progId hCpi hB
    have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs s.chain metas sg) + 8, UInt64.ofNat ix.size⟩ :=
      congrArg (fun x => x.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
    subst slice
    have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
    have hByte := ChainLiveness.serializeTx_ix_readU8 s.chain metas sg ix w.progId hB 0 hFit
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
    have hSc := hScope op post (hByte.symm.trans hCode) hR
    obtain ⟨s', hCh, hInv', hDex', hCps, -, -⟩ := core_liveOp_next_snapshot (s := s) (op := op)
      (bounds := hB) (policy := hPol) (token2022 := h22) (signer := hSign) (run := hH) (scope := hSc)
      hInv hDex env.modSep (fun _ => hMatch) hInsU hBufU (hEq ▸ hNotRet)
    exact ⟨s', hCh.trans hEq.symm, (hCh.trans hEq.symm) ▸ hInv', hDex', hCps⟩

/-- Lift one concrete `AgavePoolStep` from `s` to its post-snapshot `s'` and `CommittedPoolStep`. -/
theorem agave_step_exact_next {w : TypedWorld} {t : Tracking w} {s : Snapshot t} {c2 : AccountDb}
    (step : AgavePoolStep w t s.chain c2) (env : ModuleEnv w t)
    (hInv : w.Inv s.chain) (hDex : (mktOf s.nav.market).dex = w.dexKey) :
    ∃ s' : Snapshot t, s'.chain = c2 ∧ w.Inv c2 ∧
      (mktOf s'.nav.market).dex = w.dexKey ∧ CommittedPoolStep t s s' := by
  cases step with
  | tick _ hAccts =>
    obtain ⟨pI, hpI, rI⟩ := s.bound.insurancePool
    obtain ⟨pB, hpB, rB⟩ := s.bound.bufferPool
    have hBound' : Bound t c2 s.nav :=
      ⟨(congrFun hAccts t.key).trans s.bound.market, s.bound.live, s.bound.marketId,
        s.bound.insuranceAuthority, s.bound.bufferAuthority, s.bound.cap,
        ⟨pI, (congrFun hAccts t.insPool).trans hpI, rI⟩,
        ⟨pB, (congrFun hAccts t.bufPool).trans hpB, rB⟩, s.bound.cash⟩
    exact ⟨⟨c2, s.nav, hBound'⟩, rfl, (typedChainStep_preserves_inv_frozen (.tick hAccts) hInv).1,
      hDex, .typed (.tick hAccts) (.idle (.tick hAccts) (congrFun hAccts t.key)
        (congrFun hAccts t.insPool) (congrFun hAccts t.bufPool) ⟨rfl, rfl, rfl⟩)⟩
  | external ext hNe hExt hMkt hIns hBuf =>
    obtain ⟨pI, hpI, rI⟩ := s.bound.insurancePool
    obtain ⟨pB, hpB, rB⟩ := s.bound.bufferPool
    have hBound' : Bound t c2 s.nav :=
      ⟨hMkt.trans s.bound.market, s.bound.live, s.bound.marketId, s.bound.insuranceAuthority,
        s.bound.bufferAuthority, s.bound.cap, ⟨pI, hIns.trans hpI, rI⟩,
        ⟨pB, hBuf.trans hpB, rB⟩, s.bound.cash⟩
    exact ⟨⟨c2, s.nav, hBound'⟩, rfl, (typedChainStep_preserves_inv_frozen (.external ext hNe hExt) hInv).1,
      hDex, .typed (.external ext hNe hExt) (.idle (.external ext hNe hExt) hMkt hIns hBuf ⟨rfl, rfl, rfl⟩)⟩
  | targetTx metas sg ix hB hSign hScope hExec hNotRet =>
    subst hExec
    exact exec_core_step_next env hInv hDex hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
      (fun k hk => Or.inl (hSign k hk)) (not_mem_directSigners hSign env.insOffCurve)
      (not_mem_directSigners hSign env.bufOffCurve) hScope
      (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet
  | inboundCpi metas sg ix hB hSign hInsU hBufU hScope hExec hNotRet =>
    subst hExec
    exact exec_core_step_next env hInv hDex hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) hSign hInsU hBufU hScope
      (matcherPreservesModule_default env.modNeSpl env.modNeSys) hNotRet
  | matcherTx metas sg ix hCpi hPol h22 hB hSign hInsU hBufU hScope hMatch hExec hNotRet =>
    subst hExec
    exact exec_core_step_next env hInv hDex hB hPol h22 hSign hInsU hBufU hScope hMatch hNotRet

/-- **Headline Theorem 1 (Exact trace-preserving Agave projection)**: Every explicit `Type`-valued
`AgavePoolTrace` projects step-for-step to a `CommittedPoolHistory` with the EXACT same length
and exact intermediate `AccountDb` endpoints (`log.map ... = tr.chains`), deriving `w.Inv`,
`Bound`, and share frames at every step with ZERO proof-irrelevance loss. -/
theorem agaveTrace_projects_committedPoolHistory {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : AgavePoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      CommittedPoolHistory t s0 log sN := by
  induction tr with
  | refl => exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, by simp [AgavePoolTrace.length],
      by simp [AgavePoolTrace.chains], .refl s0⟩
  | snoc _ step ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hLen, hChs, hHist⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next step env hInv1 hDex1
    refine ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, ?_, ?_, hHist.snoc hCps⟩
    · simp only [List.length_append, List.length_singleton, AgavePoolTrace.length, hLen]
    · simp only [List.map_append, List.map_singleton, AgavePoolTrace.chains, hChs, hCh2]

/-- Corollary: `AgavePoolTrace` yields exact step-for-step `CommittedPoolHistory`, `InsPoolTrace`,
`BufferTrace`, `Good`, insurance NAV monotonicity, and exact buffer cash conservation. -/
theorem agaveTrace_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : AgavePoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ log.length = tr.length ∧
      log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      CommittedPoolHistory t s0 log sN ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance s0.nav.market).toNat + (acctMktInsFronted s0.nav.market).toNat) *
            sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) *
            s0.nav.insuranceShares) ∧
      s0.nav.buffer.cash + (sN.nav.buffer.cumIn - s0.nav.buffer.cumIn) =
        sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
          (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  obtain ⟨log, sN, hChN, hInvN, -, hLen, hChs, hHist⟩ :=
    agaveTrace_projects_committedPoolHistory tr env hInv0 s0 hCh0 hDex0
  obtain ⟨hIns, hBuf, hGood, -, hMono, hCash⟩ := history_pool_nav hHist zero positive bufPositive
  exact ⟨log, sN, hChN, hInvN, hLen, hChs, hHist, hIns, hBuf, hGood, hMono, hCash⟩

/-- **Headline Theorem 2 (General lamport-increasing external Agave traces)**: Even when unrelated
external instructions increase lamports on `{t.key, t.insPool, t.bufPool}` (`ext ≠ t.moduleId`),
every explicit `AgaveGeneralPoolTrace` preserves `w.Inv`, `Bound`, exact trace length & chain
endpoints, `Good`, `InsPoolTrace`, `BufferTrace`, insurance NAV monotonicity, and buffer cash. -/
theorem agaveTrace_general_pool_nav {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : AgaveGeneralPoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance s0.nav.market).toNat + (acctMktInsFronted s0.nav.market).toNat) *
            sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) *
            s0.nav.insuranceShares) ∧
      s0.nav.buffer.cash + (sN.nav.buffer.cumIn - s0.nav.buffer.cumIn) =
        sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
          (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  have hMain : ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good := by
    induction tr with
    | refl => exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, by simp [AgaveGeneralPoolTrace.length],
        by simp [AgaveGeneralPoolTrace.chains], .refl _, .refl _,
        ⟨zero, s0.bound.cash, positive, bufPositive⟩⟩
    | @snoc _ c2 _ step ih =>
      obtain ⟨log, s1, hCh1, hInv1, hDex1, hLen, hChs, hIns1, hBuf1, hGood1⟩ := ih
      cases hCh1
      cases step with
      | exact st =>
        obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next st env hInv1 hDex1
        refine ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, AgaveGeneralPoolTrace.length, hLen]
        · simp only [List.map_append, List.map_singleton, AgaveGeneralPoolTrace.chains, hChs, hCh2]
        · rcases pool_projection_step_or_stutter hCps hGood1 with ⟨-, hGood2, hFacts⟩ | hStut
          · exact ⟨hIns1.trans hFacts.1, bufferTrace_trans hBuf1 hFacts.2.1, hGood2⟩
          · exact ⟨hStut ▸ hIns1, hStut ▸ hBuf1, hStut ▸ hGood1⟩
      | externalLam ext hNe hExt hExtNeMod =>
        have hInv2 := (typedChainStep_preserves_inv_frozen (.external ext hNe hExt) hInv1).1
        obtain ⟨lM, -, hM2⟩ := hExt.ownerRule t.key s1.nav.market s1.bound.market (s1.bound.live.1 ▸ hNe.symm)
        obtain ⟨pI, hpI, hOwnI, hRestI⟩ := s1.bound.insurancePool
        obtain ⟨lI, -, hI2⟩ := hExt.ownerRule t.insPool pI hpI (hOwnI ▸ hExtNeMod.symm)
        obtain ⟨pB, hpB, hOwnB, hRestB⟩ := s1.bound.bufferPool
        obtain ⟨lB, -, hB2⟩ := hExt.ownerRule t.bufPool pB hpB (hOwnB ▸ hExtNeMod.symm)
        let nav2 : PoolNavState := ⟨{ s1.nav.market with lamports := lM }, s1.nav.insuranceShares, s1.nav.buffer⟩
        have hBound2 : Bound t c2 nav2 :=
          ⟨hM2, s1.bound.live, s1.bound.marketId, s1.bound.insuranceAuthority, s1.bound.bufferAuthority,
            s1.bound.cap, ⟨{ pI with lamports := lI }, hI2, hOwnI, hRestI⟩,
            ⟨{ pB with lamports := lB }, hB2, hOwnB, hRestB⟩, s1.bound.cash⟩
        let s2 : Snapshot t := ⟨c2, nav2, hBound2⟩
        refine ⟨log ++ [(s1, s2)], s2, rfl, hInv2, hDex1, ?_, ?_, hIns1, hBuf1, hGood1⟩
        · simp only [List.length_append, List.length_singleton, AgaveGeneralPoolTrace.length, hLen]
        · simp only [List.map_append, List.map_singleton, AgaveGeneralPoolTrace.chains, hChs]
          rfl
  obtain ⟨log, sN, hChN, hInvN, hDexN, hLen, hChs, hIns, hBuf, hGood⟩ := hMain
  refine ⟨log, sN, hChN, hInvN, hDexN, hLen, hChs, hIns, hBuf, hGood, ?_, bufferTrace_cash_conservation hBuf⟩
  intro hA1 hA2
  exact (insPoolTrace_nav_nondecreasing positive (show InsPoolTrace t.cap
    ((acctMktInsurance s0.nav.market).toNat, (acctMktInsFronted s0.nav.market).toNat, s0.nav.insuranceShares, false)
    ((acctMktInsurance sN.nav.market).toNat, (acctMktInsFronted sN.nav.market).toNat, sN.nav.insuranceShares, false)
    by simpa only [PoolNavState.insurance, decide_eq_false hA1, decide_eq_false hA2] using hIns)).2 rfl

#print axioms agave_step_exact_next
#print axioms agaveTrace_projects_committedPoolHistory
#print axioms agaveTrace_pool_nav
#print axioms agaveTrace_general_pool_nav
end Percolator.Verify.TypedAgavePoolHistoryProjection
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAgavePoolHistoryProjection."
