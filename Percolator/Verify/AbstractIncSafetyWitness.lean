import Percolator.Verify.AbstractIncSafetyClaim

/-!
# Concrete Multi-Step Nonzero-Issuance Incentives Safety & Projection Witness

5-step compiled `IncentivesModule.dispatch` trace from canonical-PDA genesis `witnessIncChain0`
(`InitEpochPool (500) -> slotTick 200 -> SubmitReceipt (1000) -> slotTick 260 -> ClaimEpoch (500)`
over authentic `defaultCpiHandler` SPL Token v1 `MintTo` CPI), inhabiting `CompiledIncTrace`,
`TargetClaimTrace` (cap `500`), and `ClaimTrace` (nonzero issuance `500`).
-/

namespace Percolator.Verify.AbstractIncSafetyWitness

open LeanSVM LeanSVM.Verify
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncSafetyTrace Percolator.Verify.TypedIncWitnessFixture
open Percolator.Verify.AbstractIncSafetyClaim

/-- **Unconditional Concrete Multi-Step Incentives Nonzero-Issuance Safety & Projection Witness**:
    Zero hypotheses. Executes `InitEpochPool (500) -> slotTick 200 -> SubmitReceipt (1000) ->
    slotTick 260 -> ClaimEpoch (500)` over authentic `defaultCpiHandler` SPL Token `MintTo` CPI,
    inhabiting `CompiledIncTrace`, `TargetClaimTrace` (cap `500`), and `ClaimTrace` (issuance `500`). -/
theorem inc_safety_and_projection_witness :
    let poolOf : Nat → Pubkey := fun _ => witnessIncPool0
    let cap := baseEpochMintNat witnessIncCfg.initEpochMint.toNat witnessIncCfg.rampStep.toNat
      witnessIncCfg.terminalEpochMint.toNat
    ∃ cFinal : Chain,
      CompiledIncTrace witnessIncCfg witnessIncChain0 cFinal ∧ ed25519IsOffCurve witnessIncOwner = false ∧
      IncCfgLive witnessIncCfg cFinal ∧ IncPoolsSafe witnessIncCfg cFinal ∧
      IncPoolLive witnessIncCfg witnessIncPool0 cFinal ∧
      (incPoolRecord cFinal witnessIncPool0).epochMintCap = 500 ∧
      (incPoolRecord cFinal witnessIncPool0).totalMinted = 500 ∧
      (splMintSupply cFinal witnessIncCfg.mintKey).toNat = 500 ∧
      TargetClaimTrace ([witnessIncPool0].map TypedGovSafetyDefs.pubkeyToNat) (fun _ => 500)
        (pubkeyLedgerMap witnessIncCfg cFinal [witnessIncPool0]) 500 ∧
      ClaimTrace cap 1 (fun e => if e < 1 then livePoolMinted witnessIncCfg cFinal (poolOf e) else 0) 500 := by
  obtain ⟨c5, hTr5, hCL5, hPS5, hPL5, hCap5, hMnt5, hEp5, hSup5Nat⟩ := step5_claimEpoch
  have hLiveM5 : livePoolMinted witnessIncCfg c5 witnessIncPool0 = 500 := by
    unfold livePoolMinted
    dsimp only
    rw [ite_eq_left ⟨hPL5.ownerProg, hPL5.size, hPL5.magic, hPL5.cfgMatch⟩, hMnt5]
    rfl
  obtain ⟨subT, hTProj, hTEx, -, -⟩ :=
    compiled_inc_trace_projects_to_targetClaimTrace witnessIncCfg_wf [witnessIncPool0]
      (List.pairwise_singleton _ _) (fun _ => 500)
      (fun k hk _ => by
        obtain rfl := List.mem_singleton.mp hk
        rw [hCap5]
        decide) hTr5
  have hSubT500 : subT = 500 := by
    rw [hTEx]
    simp [hLiveM5]
  obtain ⟨subC, hCProj, hCEx, -, -, -⟩ :=
    compiled_inc_trace_projects_to_claimTrace (E := 1) witnessIncCfg_wf (fun _ => witnessIncPool0)
      (fun _ _ _ _ _ => by omega) (fun e _ _ => by
        obtain rfl : e = 0 := by omega
        rw [hEp5]
        rfl) hTr5
  have hSubC500 : subC = 500 := by
    rw [hCEx]
    simp [AbstractGovernanceSpecs.sumTo, hLiveM5]
  exact ⟨c5, hTr5, witnessIncOwner_onCurve, hCL5, hPS5, hPL5, hCap5, hMnt5, hSup5Nat,
    hSubT500 ▸ hTProj, hSubC500 ▸ hCProj⟩

end Percolator.Verify.AbstractIncSafetyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSafetyWitness."
