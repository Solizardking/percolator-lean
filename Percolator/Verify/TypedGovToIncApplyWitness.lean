import Percolator.Verify.TypedGovSafetyWitness
import Percolator.Verify.TypedIncWitnessFixture
import Percolator.Verify.TypedIncApplyGovExists

/-!
# Concrete Compiled Governance-Finalize → Incentives-Apply End-to-End Witness

Unconditionally inhabits `compiled_gov_proposal_to_incentives_apply_authorized`: executes
compiled `GovernanceModule.dispatch` (`LockVoteCoins → CastVote → FinalizeProposal`), mounts
Incentives distributor accounts via `externalNonGovTx`, runs compiled `IncentivesModule.dispatch`
Op 4 (`ix = #[4]`) + `commitTx`, and directly invokes the headline theorem.
-/

namespace Percolator.Verify.TypedGovToIncApplyWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovSafetyTrace
open Percolator.Verify.TypedGovPropAuthStepA Percolator.Verify.TypedGovPropAuthTrace
open Percolator.Verify.TypedGovWitnessFixture Percolator.Verify.TypedGovWitnessSteps
open Percolator.Verify.TypedGovFinPropExists Percolator.Verify.TypedGovSafetyWitness
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncWitnessFixture
open Percolator.Verify.TypedIncApplyGovPre Percolator.Verify.TypedIncApplyGovExists

/-- Canonical PDA of `[TAG_INC_APPLIED, witnessIncCfgKey, witnessProp]` under `witnessIncProg`
    (`bump = 255`). -/
def witnessIncApplied : Pubkey :=
  ⟨14721406443170580096, 4028776034624316410, 42797410054576836, 12752155147426549359⟩

theorem witnessIncApplied_pda :
    tryFindPda (u32ToLeBytes TAG_INC_APPLIED ++ pubkeyToBytes witnessIncCfgKey ++
        pubkeyToBytes witnessProp) (pubkeyToBytes witnessIncProg) =
      some (pubkeyToBytes witnessIncApplied, 255) := by
  decide +kernel

private def mountIncAccts (c : Chain) : Chain where
  accts := fun k =>
    if k == witnessIncCfgKey then witnessIncChain0.accts witnessIncCfgKey
    else if k == witnessIncMint then witnessIncChain0.accts witnessIncMint
    else if k == witnessIncTarget then witnessIncChain0.accts witnessIncTarget
    else if k == witnessIncApplied then
      some ⟨witnessIncApplied, witnessIncProg, 1000000, wZeros 80, false⟩
    else c.accts k
  slot := c.slot
  keysConsistent := by
    intro k a h
    split at h
    · rename_i h1
      rw [beq_iff_eq.mp h1]
      exact witnessIncChain0.keysConsistent witnessIncCfgKey a h
    · split at h
      · rename_i h2
        rw [beq_iff_eq.mp h2]
        exact witnessIncChain0.keysConsistent witnessIncMint a h
      · split at h
        · rename_i h3
          rw [beq_iff_eq.mp h3]
          exact witnessIncChain0.keysConsistent witnessIncTarget a h
        · split at h
          · rename_i h4
            cases h
            exact (beq_iff_eq.mp h4).symm
          · exact c.keysConsistent k a h

private theorem mountInc_other (c : Chain) {k : Pubkey}
    (h1 : k ≠ witnessIncCfgKey) (h2 : k ≠ witnessIncMint)
    (h3 : k ≠ witnessIncTarget) (h4 : k ≠ witnessIncApplied) :
    (mountIncAccts c).accts k = c.accts k := by
  simp [mountIncAccts, h1, h2, h3, h4]

private theorem mountInc_at_cfg (c : Chain) :
    (mountIncAccts c).accts witnessIncCfgKey = witnessIncChain0.accts witnessIncCfgKey := by
  simp [mountIncAccts]

private theorem mountInc_at_mint (c : Chain) :
    (mountIncAccts c).accts witnessIncMint = witnessIncChain0.accts witnessIncMint := by
  simp [mountIncAccts, show witnessIncMint ≠ witnessIncCfgKey by decide]

private theorem mountInc_at_tgt (c : Chain) :
    (mountIncAccts c).accts witnessIncTarget = witnessIncChain0.accts witnessIncTarget := by
  simp [mountIncAccts, show witnessIncTarget ≠ witnessIncCfgKey by decide,
    show witnessIncTarget ≠ witnessIncMint by decide]

private theorem mountInc_at_app (c : Chain) :
    (mountIncAccts c).accts witnessIncApplied =
      some ⟨witnessIncApplied, witnessIncProg, 1000000, wZeros 80, false⟩ := by
  simp [mountIncAccts, show witnessIncApplied ≠ witnessIncCfgKey by decide,
    show witnessIncApplied ≠ witnessIncMint by decide,
    show witnessIncApplied ≠ witnessIncTarget by decide]

private theorem mountInc_pres_gov {c : Chain}
    (hNone : ∀ k, k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied] →
      c.accts k = none)
    (k : Pubkey)
    (hk : (c.acctOrEmpty k).owner = witnessCfg.govProg ∨
      ((mountIncAccts c).acctOrEmpty k).owner = witnessCfg.govProg) :
    ((mountIncAccts c).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((mountIncAccts c).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  by_cases hMem : k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied]
  · exfalso
    rcases hk with hO | hO
    · unfold Chain.acctOrEmpty at hO
      rw [hNone k hMem] at hO
      change Pubkey.zero = witnessCfg.govProg at hO
      exact absurd hO (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      unfold Chain.acctOrEmpty at hO
      rcases hMem with rfl | rfl | rfl | rfl
      · rw [mountInc_at_cfg] at hO
        exact absurd hO (by decide +kernel)
      · rw [mountInc_at_mint] at hO
        exact absurd hO (by decide +kernel)
      · rw [mountInc_at_tgt] at hO
        exact absurd hO (by decide +kernel)
      · rw [mountInc_at_app] at hO
        exact absurd hO (by decide +kernel)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hMem
    have hEq : (mountIncAccts c).acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [mountInc_other c hMem.1 hMem.2.1 hMem.2.2.1 hMem.2.2.2]
    rw [hEq]
    exact ⟨rfl, rfl⟩

/-- **Unconditional Concrete Compiled Governance-Finalize → Incentives-Apply Witness**:
    Zero hypotheses. Executes compiled `GovernanceModule.dispatch` (`LockVoteCoins` → `CastVote`
    → `FinalizeProposal`), mounts the Incentives distributor accounts via `externalNonGovTx`,
    executes compiled `IncentivesModule.dispatch` Op 4 (`ix = #[4]`), and directly inhabits
    `compiled_gov_proposal_to_incentives_apply_authorized` on the committed chain state `c'`. -/
theorem gov_finalize_to_incentives_apply_witness :
    let metas := applyGovMetas witnessIncCfgKey witnessProp witnessIncApplied witnessIncTarget
    ∃ (cReady : Chain) (sPost : SvmState),
      CompiledGovTrace witnessCfg witnessChain0 cReady ∧
      AgaveTxBounds cReady metas [] applyGovIx ∧
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx cReady metas [] applyGovIx witnessIncProg) = .ok () sPost ∧
      let sPre := serializeTx cReady metas [] applyGovIx witnessIncProg
      let c' := commitTx cReady metas [] sPost
      let cfgV := slotOf cReady metas [] 0
      let applied := slotOf cReady metas [] 2
      let target := slotOf cReady metas [] 3
      let cRec := IncentiveConfig.readBytes (cReady.acctOrEmpty witnessIncCfgKey).data
      let cRec' := IncentiveConfig.readBytes (c'.acctOrEmpty witnessIncCfgKey).data
      let pRec := propRecord cReady witnessProp
      let cur := currentEpoch sPre cfgV
      CpiHandlerFree (IncentivesModule.handleApplyGovProposal ACC_MEM_LO) ∧
      GovPropLive witnessCfg witnessProp cReady ∧
      pRec.passed = 1 ∧
      (pRec.actionKind = 0 ∨ pRec.actionKind = 1 ∨ pRec.actionKind = 2) ∧
      PropFinalizeWitness witnessCfg witnessChain0 witnessProp (propPayload pRec) ∧
      (AppliedProposal.readBytes (c'.acctOrEmpty witnessIncApplied).data).applied = 1 ∧
      GovStep cRec cRec' (IncentiveTarget.read sPre (AccountView.dataPtr target)) pRec cur ∧
      GovSafe cRec cRec' cur ∧
      (pRec.actionKind = 0 →
        weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty witnessIncTarget).data) =
          ⟨0, pRec.newValue, cur + cRec.activationDelayEpochs⟩) ∧
      (pRec.actionKind = 1 →
        weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty witnessIncTarget).data) =
          (weightOf (IncentiveTarget.readBytes (cReady.acctOrEmpty witnessIncTarget).data)).apply
            cur cRec.activationDelayEpochs pRec.newValue) ∧
      WritesOnly sPre sPost [(AccountView.dataPtr cfgV, IncentiveConfig.size),
        (AccountView.dataPtr applied, AppliedProposal.size),
        (AccountView.dataPtr target, IncentiveTarget.size)] := by
  intro metas
  obtain ⟨m⟩ := witness_lock_and_castVote
  have hTr1 : CompiledGovTrace witnessCfg witnessChain0 m.c1 := by
    rw [m.hC1]
    exact CompiledGovTrace.step (CompiledGovTrace.nil witnessChain0)
      (CompiledGovStep.govDispatch witnessChain0 _ _ _ m.sLock m.hB1 (by decide)
        (fun hOp _ => absurd hOp (by decide)) m.hDisp1)
  have hTr2 : CompiledGovTrace witnessCfg witnessChain0 m.c2 := by
    rw [m.hC2]
    exact CompiledGovTrace.step hTr1
      (CompiledGovStep.govDispatch m.c1 _ _ _ m.sVote m.hB2 (by decide)
        (fun hOp _ => absurd hOp (by decide)) m.hDisp2)
  have hR2A : m.c2.acctOrEmpty witnessCfg.realmKey = witnessChain0.acctOrEmpty witnessRealm := m.hR2A
  have hM2A : m.c2.acctOrEmpty witnessCfg.mintKey = witnessChain0.acctOrEmpty witnessMint := m.hM2A
  obtain ⟨sFin, -, hDisp3, -, hPOwn3, hPSz3, hProp3, hClean3⟩ :=
    gov_dispatch_finalizeProposal_exists m.hR2 witnessFinPropKeys_distinct
      m.hPEx2 m.hPOwn2 m.hPSz2
      (m.hProp2.symm ▸ by decide +kernel) (m.hProp2.symm ▸ by decide +kernel)
      (m.hProp2.symm ▸ by decide +kernel) (m.hProp2.symm ▸ by decide +kernel)
      (by
        rw [m.hProp2, hR2A]
        decide +kernel)
      (by
        rw [m.hSlot2, m.hProp2, hR2A]
        decide +kernel)
      (by
        rw [m.hProp2, hM2A]
        decide +kernel)
  let c3 := commitTx m.c2 (finPropMetas witnessCfg witnessProp) [] sFin
  have hB3 := finPropBounds witnessFinPropKeys_distinct m.hR2 m.hPSz2
  have hTr3 : CompiledGovTrace witnessCfg witnessChain0 c3 :=
    CompiledGovTrace.step hTr2
      (CompiledGovStep.govDispatch m.c2 _ _ _ sFin hB3 (by simp)
        (fun hOp _ => absurd hOp (by decide)) hDisp3)
  have hR3 : GovRealmLive witnessCfg c3 :=
    realmLive_of_accts m.hR2 (hClean3 witnessRealm (by decide))
      (hClean3 witnessMint (by decide)) (hClean3 witnessVault (by decide))
  have hNotMem : ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {s : SvmState} {k : Pubkey},
      k ∉ ms.map TxAccMeta.key → (commitTx c ms sg s).accts k = c.accts k := by
    intro c ms sg s k hNot
    rcases commitTx_accts_cases c ms sg s k with hEq | ⟨j, hj, hkj, -⟩
    · exact hEq
    · exact absurd (List.mem_map.mpr ⟨_, List.getElem_mem hj, hkj⟩) hNot
  have hC3None : ∀ k, k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied] →
      c3.accts k = none := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals
      rw [hNotMem (by decide +kernel), m.hC2, hNotMem (by decide +kernel), m.hC1,
        hNotMem (by decide +kernel)]
      decide +kernel
  let cReady := mountIncAccts c3
  have hExt : CompiledGovStep witnessCfg c3 cReady :=
    CompiledGovStep.externalNonGovTx c3 cReady witnessIncProg (by decide) (Nat.le_refl _)
      (realmLive_of_accts hR3
        (mountInc_other c3 (by decide) (by decide) (by decide) (by decide))
        (mountInc_other c3 (by decide) (by decide) (by decide) (by decide))
        (mountInc_other c3 (by decide) (by decide) (by decide) (by decide)))
      (mountInc_pres_gov hC3None)
      (by
        have hV : cReady.accts witnessCfg.vaultKey = c3.accts witnessCfg.vaultKey :=
          mountInc_other c3 (by decide) (by decide) (by decide) (by decide)
        unfold splTokenAmount Chain.acctOrEmpty
        rw [hV]
        exact Nat.le_refl _)
  have hTrReady : CompiledGovTrace witnessCfg witnessChain0 cReady :=
    CompiledGovTrace.step hTr3 hExt
  have hPReady : cReady.acctOrEmpty witnessProp = c3.acctOrEmpty witnessProp := by
    unfold Chain.acctOrEmpty
    rw [mountInc_other c3 (k := witnessProp) (by decide) (by decide) (by decide) (by decide)]
  have hSlotReady : cReady.slot = 100 := m.hSlot2
  have hIncCfgLive : IncCfgLive witnessIncCfg cReady :=
    incCfgLive_of_accts (mountInc_at_cfg c3) (mountInc_at_mint c3) witnessIncCfg_live0
  have hCR : IncentiveConfig.readBytes (cReady.acctOrEmpty witnessIncCfgKey).data =
      incCfgRecord witnessIncChain0 witnessIncCfg.cfgKey := by
    unfold incCfgRecord Chain.acctOrEmpty
    rw [mountInc_at_cfg c3]
    rfl
  have hP3 : GovProposal.readBytes (cReady.acctOrEmpty witnessProp).data =
      { GovProposal.readBytes (witnessChain0.acctOrEmpty witnessProp).data with
          yesVotes := 100, passed := 1 } := by
    rw [hPReady, hProp3, m.hProp2]
  have hPre : ApplyGovRatePre witnessIncCfg witnessProp witnessIncApplied witnessIncTarget cReady 255 := by
    refine ⟨by
        unfold applyGovMetas mkMetas
        decide +kernel, hIncCfgLive, hPReady ▸ hPOwn3, hPReady ▸ hPSz3,
      hP3.symm ▸ by decide +kernel, hP3.symm ▸ by decide +kernel, hP3.symm ▸ rfl,
      hP3.symm ▸ by decide +kernel, hP3.symm ▸ by decide +kernel,
      by unfold Chain.acctOrEmpty
         rw [mountInc_at_app c3]
         rfl,
      by unfold Chain.acctOrEmpty
         rw [mountInc_at_app c3]
         decide +kernel,
      by unfold Chain.acctOrEmpty
         rw [mountInc_at_app c3]
         decide +kernel,
      witnessIncApplied_pda,
      by unfold Chain.acctOrEmpty
         rw [mountInc_at_tgt c3]
         decide +kernel,
      by decide, hSlotReady.symm ▸ by decide, by decide, by decide, by decide,
      hP3.symm ▸ by decide +kernel,
      by rw [hSlotReady, hP3]
         decide +kernel,
      hSlotReady.symm ▸ by decide,
      by change promotable
            (IncentiveConfig.readBytes (cReady.acctOrEmpty witnessIncCfgKey).data).pendingMintActivateEpoch _ _ = true
         rw [hCR, witnessIncCfg_rec, hSlotReady]
         decide⟩
  have hBApp := applyGovBounds hPre
  obtain ⟨sPost, -, hDispApp⟩ := inc_dispatch_applyGov_rate_exists hPre
  have hAuth := compiled_gov_proposal_to_incentives_apply_authorized (incCfgKey := witnessIncCfgKey)
    witnessCfg_wf witness_govGenesis witness_propGenesis hTrReady hBApp (by
      simp [applyGovMetas, mkMetas]
      rfl)
    (by
      rw [hCR, witnessIncCfg_rec]
      rfl)
    (by
      rw [hCR, witnessIncCfg_rec]
      rfl)
    (fun _ => rfl) (by decide) hDispApp
  obtain ⟨hCpi, _, _, _, hLive, hPass, hK012, hWit, hMark, hStep, hSafe, hAddW, hSetW, hWr⟩ := hAuth
  exact ⟨cReady, sPost, hTrReady, hBApp, hDispApp, hCpi, hLive, hPass, hK012, hWit, hMark, hStep,
    hSafe, hAddW, hSetW, hWr⟩

end Percolator.Verify.TypedGovToIncApplyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovToIncApplyWitness."
