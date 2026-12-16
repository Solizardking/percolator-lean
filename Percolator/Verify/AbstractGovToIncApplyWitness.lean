import Percolator.Verify.AbstractGovToIncExec
import Percolator.Verify.AbstractGovToIncPack
import Percolator.Verify.TypedIncWitnessFixture
import Percolator.Verify.TypedGovWitnessSteps

/-!
Concrete compiled Governance-Finalize → Incentives-Apply witness (`gov_finalize_to_incentives_apply_witness`).
-/
namespace Percolator.Verify.AbstractGovToIncApplyWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto Percolator
open Percolator.GovernanceModule Percolator.IncentivesModule AbstractGovernanceSpecs AbstractIncentivesSpecs
open Percolator.Verify.AbstractGovUnlockLayout TypedGovSafetyDefs AbstractGovOpTailA
open Percolator.Verify.TypedGovWitnessFixture TypedGovWitnessSteps TypedGovFinPropExists
open Percolator.Verify.TypedIncSafetyDefs TypedIncWitnessFixture
open Percolator.Verify.AbstractGovToIncDefs AbstractGovToIncExec AbstractGovToIncPack

/-- Canonical PDA of `[TAG_INC_APPLIED, witnessIncCfgKey, witnessProp]` under `witnessIncProg` (`bump = 255`). -/
def witnessIncApplied : Pubkey :=
  ⟨14721406443170580096, 4028776034624316410, 42797410054576836, 12752155147426549359⟩

theorem witnessIncApplied_pda :
    tryFindPda (u32ToLeBytes TAG_INC_APPLIED ++ pubkeyToBytes witnessIncCfgKey ++
        pubkeyToBytes witnessProp) (pubkeyToBytes witnessIncProg) =
      some (pubkeyToBytes witnessIncApplied, 255) := by decide +kernel

private def mountIncAccts (c : Chain) : Chain where
  accts := fun k =>
    if k == witnessIncCfgKey then witnessIncChain0.accts witnessIncCfgKey
    else if k == witnessIncMint then witnessIncChain0.accts witnessIncMint
    else if k == witnessIncTarget then witnessIncChain0.accts witnessIncTarget
    else if k == witnessIncApplied then some ⟨witnessIncApplied, witnessIncProg, 1000000, wZeros 80, false⟩
    else c.accts k
  slot := c.slot
  keysConsistent := fun k a h => by
    split at h
    · exact beq_iff_eq.mp (by assumption) ▸ witnessIncChain0.keysConsistent witnessIncCfgKey a h
    · split at h
      · exact beq_iff_eq.mp (by assumption) ▸ witnessIncChain0.keysConsistent witnessIncMint a h
      · split at h
        · exact beq_iff_eq.mp (by assumption) ▸ witnessIncChain0.keysConsistent witnessIncTarget a h
        · split at h
          · cases h
            exact (beq_iff_eq.mp (by assumption)).symm
          · exact c.keysConsistent k a h

private theorem mountInc_at_cfg (c : Chain) : (mountIncAccts c).accts witnessIncCfgKey =
    witnessIncChain0.accts witnessIncCfgKey := by simp [mountIncAccts]

private theorem mountInc_at_mint (c : Chain) : (mountIncAccts c).accts witnessIncMint =
    witnessIncChain0.accts witnessIncMint := by
  simp [mountIncAccts, show witnessIncMint ≠ witnessIncCfgKey by decide]

private theorem mountInc_at_app (c : Chain) : (mountIncAccts c).acctOrEmpty witnessIncApplied =
    ⟨witnessIncApplied, witnessIncProg, 1000000, wZeros 80, false⟩ := by
  simp [Chain.acctOrEmpty, mountIncAccts, show witnessIncApplied ≠ witnessIncCfgKey by decide,
    show witnessIncApplied ≠ witnessIncMint by decide, show witnessIncApplied ≠ witnessIncTarget by decide]

private theorem mountInc_at_tgt (c : Chain) : (mountIncAccts c).acctOrEmpty witnessIncTarget =
    witnessIncChain0.acctOrEmpty witnessIncTarget := by
  simp [Chain.acctOrEmpty, mountIncAccts, show witnessIncTarget ≠ witnessIncCfgKey by decide,
    show witnessIncTarget ≠ witnessIncMint by decide]

private theorem mountInc_not4 (c : Chain) {k : Pubkey}
    (h : k ∉ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied]) :
    (mountIncAccts c).accts k = c.accts k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [mountIncAccts, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem mountInc_pres_gov {c : Chain}
    (hNone : ∀ k, k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied] → c.accts k = none)
    (k : Pubkey) (hk : (c.acctOrEmpty k).owner = witnessCfg.govProg ∨
      ((mountIncAccts c).acctOrEmpty k).owner = witnessCfg.govProg) :
    ((mountIncAccts c).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((mountIncAccts c).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  by_cases hMem : k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied]
  · exfalso
    rcases hk with hO | hO
    · unfold Chain.acctOrEmpty at hO
      rw [hNone k hMem] at hO
      exact absurd (show Pubkey.zero = witnessCfg.govProg from hO) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      all_goals
        simp only [Chain.acctOrEmpty, mountIncAccts, ↓reduceIte,
          show witnessIncMint ≠ witnessIncCfgKey by decide,
          show witnessIncTarget ≠ witnessIncCfgKey by decide,
          show witnessIncTarget ≠ witnessIncMint by decide,
          show witnessIncApplied ≠ witnessIncCfgKey by decide,
          show witnessIncApplied ≠ witnessIncMint by decide,
          show witnessIncApplied ≠ witnessIncTarget by decide, beq_iff_eq] at hO
        exact absurd hO (by decide +kernel)
  · unfold Chain.acctOrEmpty
    rw [mountInc_not4 c hMem]
    exact ⟨rfl, rfl⟩

private theorem witness_ready_pre :
    ∃ (cReady : Chain), CompiledGovTrace witnessCfg witnessChain0 cReady ∧
      ApplyGovRatePre witnessIncCfg witnessProp witnessIncApplied witnessIncTarget cReady 255 ∧
      PropFinalizeWitness witnessCfg witnessChain0 witnessProp (propPayload (propRecord cReady witnessProp)) := by
  obtain ⟨m⟩ := witness_lock_and_castVote
  have hTr2 : CompiledGovTrace witnessCfg witnessChain0 m.c2 :=
    m.hC2 ▸ CompiledGovTrace.step (m.hC1 ▸ CompiledGovTrace.step (CompiledGovTrace.nil witnessChain0)
      (CompiledGovStep.govDispatch witnessChain0 _ _ _ m.sLock m.hB1 (by decide)
        (fun hOp _ => absurd hOp (by decide)) m.hDisp1))
      (CompiledGovStep.govDispatch m.c1 _ _ _ m.sVote m.hB2 (by decide)
        (fun hOp _ => absurd hOp (by decide)) m.hDisp2)
  have hR2A : m.c2.acctOrEmpty witnessCfg.realmKey = witnessChain0.acctOrEmpty witnessRealm := m.hR2A
  have hM2A : m.c2.acctOrEmpty witnessCfg.mintKey = witnessChain0.acctOrEmpty witnessMint := m.hM2A
  obtain ⟨sFin, hHand3, hDisp3, -, hPOwn3, hPSz3, hProp3, hClean3⟩ :=
    gov_dispatch_finalizeProposal_exists m.hR2 witnessFinPropKeys_distinct m.hPEx2 m.hPOwn2 m.hPSz2
      (m.hProp2.symm ▸ by decide +kernel) (m.hProp2.symm ▸ by decide +kernel)
      (m.hProp2.symm ▸ by decide +kernel) (m.hProp2.symm ▸ by decide +kernel)
      (by rw [m.hProp2, hR2A]
          decide +kernel)
      (by rw [m.hSlot2, m.hProp2, hR2A]
          decide +kernel)
      (by rw [m.hProp2, hM2A]
          decide +kernel)
  let c3 := commitTx m.c2 (finPropMetas witnessCfg witnessProp) [] sFin
  have hNotMem : ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {s : SvmState} {k : Pubkey},
      k ∉ ms.map TxAccMeta.key → (commitTx c ms sg s).accts k = c.accts k := fun hNot =>
    (commitTx_accts_cases _ _ _ _ _).elim id fun ⟨_, hj, hkj, _⟩ =>
      absurd (List.mem_map.mpr ⟨_, List.getElem_mem hj, hkj⟩) hNot
  have hC3None : ∀ k, k ∈ [witnessIncCfgKey, witnessIncMint, witnessIncTarget, witnessIncApplied] →
      c3.accts k = none := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals
      rw [hNotMem (by decide +kernel), m.hC2, hNotMem (by decide +kernel), m.hC1, hNotMem (by decide +kernel)]
      decide +kernel
  let cReady := mountIncAccts c3
  have hB3 := finPropBounds witnessFinPropKeys_distinct m.hR2 m.hPSz2
  have hTrReady := CompiledGovTrace.step (CompiledGovTrace.step hTr2
    (CompiledGovStep.govDispatch m.c2 _ _ _ sFin hB3
      (by simp) (fun hOp _ => absurd hOp (by decide)) hDisp3))
    (CompiledGovStep.externalNonGovTx c3 cReady witnessIncProg (by decide) (Nat.le_refl _) (realmLive_of_accts
        (realmLive_of_accts m.hR2 (hClean3 witnessRealm (by decide)) (hClean3 witnessMint (by decide))
          (hClean3 witnessVault (by decide))) (mountInc_not4 c3 (by decide)) (mountInc_not4 c3 (by decide))
        (mountInc_not4 c3 (by decide))) (mountInc_pres_gov hC3None) (by
          unfold splTokenAmount Chain.acctOrEmpty
          rw [mountInc_not4 c3 (by decide)]
          exact Nat.le_refl _))
  have hPReady : cReady.acctOrEmpty witnessProp = c3.acctOrEmpty witnessProp := by
    unfold Chain.acctOrEmpty
    rw [mountInc_not4 c3 (by decide)]
  have hCR : IncentiveConfig.readBytes (cReady.acctOrEmpty witnessIncCfgKey).data =
      incCfgRecord witnessIncChain0 witnessIncCfg.cfgKey := by
    unfold incCfgRecord Chain.acctOrEmpty
    rw [mountInc_at_cfg c3]
    rfl
  have hP3 : GovProposal.readBytes (cReady.acctOrEmpty witnessProp).data =
      { GovProposal.readBytes (witnessChain0.acctOrEmpty witnessProp).data with yesVotes := 100, passed := 1 } := by
    rw [hPReady, hProp3, m.hProp2]
  have hSlotReady : cReady.slot = 100 := m.hSlot2
  have hPre : ApplyGovRatePre witnessIncCfg witnessProp witnessIncApplied witnessIncTarget cReady 255 :=
    ⟨by unfold applyGovMetas mkMetas
        decide +kernel,
      incCfgLive_of_accts (mountInc_at_cfg c3) (mountInc_at_mint c3) witnessIncCfg_live0,
      hPReady ▸ hPOwn3, hPReady ▸ hPSz3, hP3.symm ▸ by decide +kernel, hP3.symm ▸ by decide +kernel, hP3.symm ▸ rfl,
      hP3.symm ▸ by decide +kernel, hP3.symm ▸ by decide +kernel, mountInc_at_app c3 ▸ rfl,
      mountInc_at_app c3 ▸ by decide +kernel, mountInc_at_app c3 ▸ by decide +kernel, witnessIncApplied_pda,
      by rw [mountInc_at_tgt c3]
         decide +kernel,
      by decide, hSlotReady.symm ▸ by decide, by decide, by decide, by decide, hP3.symm ▸ by decide +kernel,
      by rw [hSlotReady, hP3]
         decide +kernel,
      hSlotReady.symm ▸ by decide,
      by change promotable (IncentiveConfig.readBytes
           (cReady.acctOrEmpty witnessIncCfgKey).data).pendingMintActivateEpoch _ _ = true
         rw [hCR, witnessIncCfg_rec, hSlotReady]
         decide⟩
  have hPayEq : propPayload (propRecord m.c2 witnessProp) = propPayload (propRecord cReady witnessProp) := by
    unfold propPayload propRecord
    rw [hPReady, hProp3, m.hProp2]
  have hWit : PropFinalizeWitness witnessCfg witnessChain0 witnessProp (propPayload (propRecord cReady witnessProp)) :=
    PropFinalizeWitness.mk m.c2 (finPropMetas witnessCfg witnessProp) [] finPropIx sFin hTr2 hB3 hDisp3 hHand3
      ⟨m.hPOwn2, m.hPSz2,
        by unfold propRecord
           rw [m.hProp2]
           decide +kernel,
        by unfold propRecord
           rw [m.hProp2]
           decide +kernel⟩
      (by unfold propRecord
          rw [m.hProp2]
          decide +kernel)
      (by unfold propRecord
          rw [hProp3, m.hProp2])
      hPayEq
      (by rw [← hPayEq]
          unfold propPayload propRecord
          rw [m.hProp2]
          decide +kernel)
      (by rw [m.hSlot2, ← hPayEq]
          unfold propPayload propRecord
          rw [m.hProp2, hR2A]
          decide +kernel)
      (by rw [← hPayEq]
          unfold propPayload propRecord govMintSupply
          rw [m.hProp2, hM2A]
          decide +kernel)
      (by rw [← hPayEq]
          unfold propPayload propRecord govMintSupply
          rw [m.hProp2, hM2A]
          decide +kernel)
  exact ⟨cReady, hTrReady, hPre, hWit⟩

/-- **Unconditional Concrete Compiled Governance-Finalize → Incentives-Apply Witness**. -/
theorem gov_finalize_to_incentives_apply_witness :
    let metas := applyGovMetas witnessIncCfgKey witnessProp witnessIncApplied witnessIncTarget
    ∃ (cReady : Chain) (sPost : SvmState), CompiledGovTrace witnessCfg witnessChain0 cReady ∧
      AgaveTxBounds cReady metas [] applyGovIx ∧ IncentivesModule.dispatch ACC_MEM_LO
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
      CpiHandlerFree (IncentivesModule.handleApplyGovProposal ACC_MEM_LO) ∧ GovPropLive witnessCfg witnessProp cReady ∧
      pRec.passed = 1 ∧ (pRec.actionKind = 0 ∨ pRec.actionKind = 1 ∨ pRec.actionKind = 2) ∧
      PropFinalizeWitness witnessCfg witnessChain0 witnessProp (propPayload pRec) ∧
      (AppliedProposal.readBytes (c'.acctOrEmpty witnessIncApplied).data).applied = 1 ∧
      GovStep cRec cRec' (IncentiveTarget.read sPre (AccountView.dataPtr target)) pRec cur ∧ GovSafe cRec cRec' cur ∧
      (pRec.actionKind = 0 → weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty witnessIncTarget).data) =
        ⟨0, pRec.newValue, cur + cRec.activationDelayEpochs⟩) ∧ (pRec.actionKind = 1 → weightOf
        (IncentiveTarget.readBytes (c'.acctOrEmpty witnessIncTarget).data) = (weightOf (IncentiveTarget.readBytes
        (cReady.acctOrEmpty witnessIncTarget).data)).apply cur cRec.activationDelayEpochs pRec.newValue) ∧
      WritesOnly sPre sPost [(AccountView.dataPtr cfgV, IncentiveConfig.size), (AccountView.dataPtr applied,
        AppliedProposal.size), (AccountView.dataPtr target, IncentiveTarget.size)] := by
  intro metas
  obtain ⟨cReady, hTrReady, hPre, hWit⟩ := witness_ready_pre
  obtain ⟨sPost, -, hDispApp⟩ := inc_dispatch_applyGov_rate_exists hPre
  obtain ⟨hCpi, _, _, _, hMark, hStep, hSafe, hAddW, hSetW, hWr⟩ :=
    applyGov_commit_rate (applyGovBounds hPre) rfl (fun _ => rfl) (by decide) hDispApp
      (fun _ => hPre.propKind)
  have hLive : GovPropLive witnessCfg witnessProp cReady :=
    ⟨hPre.propOwn, hPre.propSz, hPre.propMag, hPre.propRealm⟩
  exact ⟨cReady, sPost, hTrReady, applyGovBounds hPre, hDispApp, hCpi, hLive, hPre.propPassed,
    Or.inr (Or.inr hPre.propKind), hWit, hMark, hStep, hSafe, hAddW, hSetW, hWr⟩

end Percolator.Verify.AbstractGovToIncApplyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovToIncApplyWitness."
