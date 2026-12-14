import Percolator.Verify.TypedInsNoDilutionStep
import Percolator.Verify.TypedQueueNiMath

/-!
Closes Issue #149: End-to-end projection and LP A value-per-share no-dilution theorem over
`FullInterleavedPoolTrace` (Agave/Core + ALL 6 compiled `InsuranceModule.dispatch` opcodes
0/1/2/3/4/5 in `.committed` CPI mode under `AuthenticCpi`, ZERO assumed post-invariants or
no-dilution axioms).
-/
namespace Percolator.Verify.TypedInsNoDilutionTrace

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedInsNoDilutionStep Percolator.Verify.TypedQueueNiMath

private theorem div_mono_of_ratio {shares a0 s0 a1 s1 : Nat}
    (hS0 : 0 < s0) (hS1 : 0 < s1) (hR : a0 * s1 ≤ a1 * s0) :
    shares * a0 / s0 ≤ shares * a1 / s1 := by
  rw [Nat.le_div_iff_mul_le hS1]
  apply Nat.le_of_mul_le_mul_right (c := s0) _ hS0
  calc shares * a0 / s0 * s1 * s0
      = (shares * a0 / s0 * s0) * s1 := by ac_rfl
    _ ≤ (shares * a0) * s1 := Nat.mul_le_mul_right s1 (Nat.div_mul_le_self _ _)
    _ = shares * (a0 * s1) := by ac_rfl
    _ ≤ shares * (a1 * s0) := Nat.mul_le_mul_left shares hR
    _ = shares * a1 * s0 := by ac_rfl

/-- Step-for-step projection of `FullInterleavedPoolTrace` preserving exact trace length, chain
    endpoints, `w.Inv`, `InsPoolTrace`, `BufferTrace`, `Good`, per-edge `PoolNavEdgeFacts`, and
    zero-charge buffer cash-per-share monotonicity. -/
theorem full_interleaved_pool_projects_history {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} (tr : FullInterleavedPoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hCoreNeSys : w.progId ≠ systemProgId) (hInv0 : w.Inv c0) (s0 : Snapshot t)
    (hCh0 : s0.chain = c0) (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (hGood0 : s0.nav.Good) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ (mktOf sN.nav.market).dex = w.dexKey ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) ∧
      (sN.nav.buffer.cumCharged = s0.nav.buffer.cumCharged →
        s0.nav.buffer.cash * sN.nav.buffer.totalShares ≤
          sN.nav.buffer.cash * s0.nav.buffer.totalShares) := by
  induction tr with
  | refl =>
    exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, rfl, rfl, .refl _, .refl _, hGood0,
      fun _ h => False.elim (List.not_mem_nil h), fun _ => Nat.le_refl _⟩
  | @snoc c1 c2 pre step ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hLen, hChs, hIns1, hBuf1, hGood1, hEdges1, hBufR1⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hGood2, hEdge⟩ :=
      full_interleaved_step_next step env hCoreNeSys hInv1 hDex1 hGood1
    have hIns2 : InsPoolTrace t.cap s0.nav.insurance s2.nav.insurance :=
      hEdge.elim (fun hF => hIns1.trans hF.1) (fun hEq => hEq ▸ hIns1)
    have hBuf2 : BufferTrace s0.nav.buffer s2.nav.buffer :=
      hEdge.elim (fun hF => bufferTrace_trans hBuf1 hF.2.1) (fun hEq => hEq ▸ hBuf1)
    have hBufR2 : s2.nav.buffer.cumCharged = s0.nav.buffer.cumCharged →
        s0.nav.buffer.cash * s2.nav.buffer.totalShares ≤
          s2.nav.buffer.cash * s0.nav.buffer.totalShares := by
      intro hChg
      rcases hEdge with hF | hEq
      · have hM1 := (bufferTrace_cum_mono hBuf1).2.2
        have hM2 := (bufferTrace_cum_mono hF.2.1).2.2
        have hEq1 : s1.nav.buffer.cumCharged = s0.nav.buffer.cumCharged := by omega
        have hEq2 : s2.nav.buffer.cumCharged = s1.nav.buffer.cumCharged := by omega
        exact ratio_trans hGood1.2.2.2 (hBufR1 hEq1) (hF.2.2.1 hEq2)
      · rw [hEq] at hChg ⊢
        exact hBufR1 hChg
    refine ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, ?_, ?_, hIns2, hBuf2, hGood2, ?_, hBufR2⟩
    · simp only [FullInterleavedPoolTrace.length, List.length_append, List.length_cons,
        List.length_nil, hLen]
    · simp only [FullInterleavedPoolTrace.chains, List.map_append, List.map_cons,
        List.map_nil, hChs, hCh2]
    · intro edge hMem
      rcases List.mem_append.mp hMem with hOld | hNew
      · exact hEdges1 edge hOld
      · have hEq := List.mem_singleton.mp hNew
        subst hEq
        exact ⟨hGood1, hGood2, hEdge⟩

/-- Headline Issue #149 theorem: LP A holds `sharesA` on `recKey` across ANY finite
    `FullInterleavedPoolTrace` of Core/Agave steps and LP B's compiled `InsuranceModule.dispatch`
    Ops 0/1/2/3/4/5 (ZERO assumed post-invariants, post-snapshots, or no-dilution axioms).
    Proves: preserved `LpHolding` at `cN`, exact trace projection, `w.Inv cN`, insurance pool
    combined/repaid/fronting-floor no-dilution bounds, and buffer pool no-dilution & conservation. -/
theorem lp_no_dilution_over_full_interleaved_trace {w : TypedWorld} {t : Tracking w}
    {c0 cN : AccountDb} {pool recKey owner : Pubkey} {sharesA : Nat}
    (tr : FullInterleavedPoolTrace w t c0 cN) (env : ModuleEnv w t)
    (hCoreNeSys : w.progId ≠ systemProgId) (hProt : TraceProtectsLpRec recKey tr)
    (hLp0 : LpHolding c0 t.moduleId pool recKey owner sharesA)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0)
    (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (zero : ResolvedFrontedZero s0.nav.market)
    (positive : 0 < s0.nav.insuranceShares) (bufPositive : 0 < s0.nav.buffer.totalShares) :
    LpHolding cN t.moduleId pool recKey owner sharesA ∧
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧
      log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧
      BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧
        (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav = edge.1.nav)) ∧
      (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠ STATUS_RESOLVED →
        let I0 := (acctMktInsurance s0.nav.market).toNat
        let F0 := (acctMktInsFronted s0.nav.market).toNat
        let IN := (acctMktInsurance sN.nav.market).toNat
        let FN := (acctMktInsFronted sN.nav.market).toNat
        (I0 + F0) * sN.nav.insuranceShares ≤ (IN + FN) * s0.nav.insuranceShares ∧
        sharesA * (I0 + F0) / s0.nav.insuranceShares ≤ sharesA * (IN + FN) / sN.nav.insuranceShares ∧
        (FN = 0 → I0 * sN.nav.insuranceShares ≤ IN * s0.nav.insuranceShares ∧
          sharesA * I0 / s0.nav.insuranceShares ≤ sharesA * IN / sN.nav.insuranceShares) ∧
        (t.cap ≤ 10000 → FN * 10000 ≤ (IN + FN) * t.cap →
          sharesA * ((10000 - t.cap) * (I0 + F0)) / (10000 * s0.nav.insuranceShares) ≤
            sharesA * IN / sN.nav.insuranceShares)) ∧
      (sN.nav.buffer.cumCharged = s0.nav.buffer.cumCharged →
        s0.nav.buffer.cash * sN.nav.buffer.totalShares ≤ sN.nav.buffer.cash * s0.nav.buffer.totalShares ∧
        sharesA * s0.nav.buffer.cash / s0.nav.buffer.totalShares ≤
          sharesA * sN.nav.buffer.cash / sN.nav.buffer.totalShares) ∧
      s0.nav.buffer.cash + (sN.nav.buffer.cumIn - s0.nav.buffer.cumIn) =
        sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
          (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  have hLpN : LpHolding cN t.moduleId pool recKey owner sharesA := by
    induction tr with
    | refl => exact hLp0
    | snoc pre step ih =>
      unfold TraceProtectsLpRec at hProt
      obtain ⟨hPre, hStep⟩ := hProt
      exact full_step_preserves_lp_holding step env hCoreNeSys hStep (ih hPre)
  obtain ⟨log, sN, hChN, hInvN, -, hLen, hChs, hIns, hBuf, hGoodN, hEdges, hBufR⟩ :=
    full_interleaved_pool_projects_history tr env hCoreNeSys hInv0 s0 hCh0 hDex0
      ⟨zero, s0.bound.cash, positive, bufPositive⟩
  refine ⟨hLpN, log, sN, hChN, hInvN, hLen, hChs, hIns, hBuf, hGoodN, hEdges, ?_, ?_,
    bufferTrace_cash_conservation hBuf⟩
  · intro hNe0 hNeN
    have hF0 : decide (acctMktStatus s0.nav.market = STATUS_RESOLVED) = false := decide_eq_false hNe0
    have hFN : decide (acctMktStatus sN.nav.market = STATUS_RESOLVED) = false := decide_eq_false hNeN
    have hIns' : InsPoolTrace t.cap
        ((acctMktInsurance s0.nav.market).toNat, (acctMktInsFronted s0.nav.market).toNat,
          s0.nav.insuranceShares, false)
        ((acctMktInsurance sN.nav.market).toNat, (acctMktInsFronted sN.nav.market).toNat,
          sN.nav.insuranceShares, false) := by
      unfold PoolNavState.insurance at hIns
      rw [hF0, hFN] at hIns
      exact hIns
    have hComb : ((acctMktInsurance s0.nav.market).toNat + (acctMktInsFronted s0.nav.market).toNat) *
        sN.nav.insuranceShares ≤
        ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) *
        s0.nav.insuranceShares := (insPoolTrace_nav_nondecreasing positive hIns').2 rfl
    refine ⟨hComb, div_mono_of_ratio positive hGoodN.2.2.1 hComb, ?_, ?_⟩
    · intro hFN0
      have hCash : (acctMktInsurance s0.nav.market).toNat * sN.nav.insuranceShares ≤
          (acctMktInsurance sN.nav.market).toNat * s0.nav.insuranceShares := by
        rw [hFN0, Nat.add_zero] at hComb
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hComb
      exact ⟨hCash, div_mono_of_ratio positive hGoodN.2.2.1 hCash⟩
    · intro hCap hFC
      let IN := (acctMktInsurance sN.nav.market).toNat
      let FN := (acctMktInsFronted sN.nav.market).toNat
      have hFloor : (10000 - t.cap) * (IN + FN) ≤ 10000 * IN := by
        have hM : (10000 - t.cap) * (IN + FN) + t.cap * (IN + FN) = 10000 * (IN + FN) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hCap]
        have hFC' : FN * 10000 ≤ t.cap * (IN + FN) := by
          simpa only [Nat.mul_comm] using hFC
        have hD : 10000 * (IN + FN) = 10000 * IN + FN * 10000 := by
          rw [Nat.mul_add, Nat.mul_comm 10000 FN]
        omega
      have hBig : (10000 - t.cap) * ((acctMktInsurance s0.nav.market).toNat +
          (acctMktInsFronted s0.nav.market).toNat) * sN.nav.insuranceShares ≤
          IN * (10000 * s0.nav.insuranceShares) := by
        calc (10000 - t.cap) * ((acctMktInsurance s0.nav.market).toNat +
              (acctMktInsFronted s0.nav.market).toNat) * sN.nav.insuranceShares
            = (10000 - t.cap) * (((acctMktInsurance s0.nav.market).toNat +
              (acctMktInsFronted s0.nav.market).toNat) * sN.nav.insuranceShares) := Nat.mul_assoc _ _ _
          _ ≤ (10000 - t.cap) * ((IN + FN) * s0.nav.insuranceShares) := Nat.mul_le_mul_left _ hComb
          _ = ((10000 - t.cap) * (IN + FN)) * s0.nav.insuranceShares := (Nat.mul_assoc _ _ _).symm
          _ ≤ (10000 * IN) * s0.nav.insuranceShares := Nat.mul_le_mul_right _ hFloor
          _ = IN * (10000 * s0.nav.insuranceShares) := by ac_rfl
      exact div_mono_of_ratio (by omega) hGoodN.2.2.1 hBig
  · intro hChg
    have hR := hBufR hChg
    exact ⟨hR, div_mono_of_ratio bufPositive hGoodN.2.2.2 hR⟩

#print axioms full_interleaved_pool_projects_history
#print axioms lp_no_dilution_over_full_interleaved_trace
end Percolator.Verify.TypedInsNoDilutionTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionTrace."
