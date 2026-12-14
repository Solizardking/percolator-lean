import Percolator.Verify.TypedIncWitnessSteps

/-!
# Concrete Multi-Step Nonzero-Issuance Incentives Safety & Projection Witness

Closes Deliverable 4 (Incentives half) of issue `#154` **unconditionally** (zero hypotheses):
constructs a 5-step compiled `IncentivesModule.dispatch` trace from canonical-PDA genesis
`witnessIncChain0` (`incAuth` bump `255`, `incTarget` bump `254`, `incPool0` bump `255`,
`incChk` bump `254`):
1. `InitEpochPool` (op 1, `epoch = 0`): initializes `witnessIncPool0` (`epochMintCap = 500`).
2. `slotTick 200`: advances to end of epoch 0 (`< claimOpenSlot = 250`).
3. `SubmitReceipt` (op 2): credits `delta = 1000` (`shares = 1000`, `dt = 100`) to `witnessIncChk`
   and `witnessIncPool0.totalScore = 1000`.
4. `slotTick 260`: advances past `claimOpenSlot = 250`.
5. `ClaimEpoch` (op 3): mints `payout = 500` (`> 0`) via authentic `defaultCpiHandler` PDA-signed
   SPL Token v1 `MintTo` CPI (`splMintSupply: 0 → 500 ≤ 500`, `totalMinted: 0 → 500`).

Simultaneously inhabits:
- `CompiledIncTrace` + `compiled_inc_trace_mint_cap_and_supply`,
- `compiled_inc_trace_projects_to_targetClaimTrace` with actual pool cap `500` (NOT `UInt64.size`),
- `compiled_inc_trace_projects_to_claimTrace` with nonzero issuance `subCum = 500`.
-/

namespace Percolator.Verify.TypedIncSafetyWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncSafetyTrace Percolator.Verify.TypedIncWitnessFixture
open Percolator.Verify.TypedIncWitnessSteps
open Percolator.Verify.TypedIncInitPoolRun Percolator.Verify.TypedIncSubmitRun
open Percolator.Verify.TypedIncSubmitExists Percolator.Verify.TypedIncClaimCore
open Percolator.Verify.TypedIncSafetyClaimExists

/-- **Unconditional Concrete Multi-Step Incentives Nonzero-Issuance Safety & Projection Witness**:
    Zero hypotheses. Executes 5 real steps (`InitEpochPool (cap=500) → slotTick 200 →
    SubmitReceipt (delta=1000) → slotTick 260 → ClaimEpoch (payout=500)` over authentic
    `defaultCpiHandler` SPL Token `MintTo` CPI) with canonical PDAs (`witnessIncTarget` bump `254`),
    inhabiting `CompiledIncTrace`, `TargetClaimTrace` (with actual cap `500`), and `ClaimTrace`
    (with nonzero issuance `500`). -/
theorem inc_safety_and_projection_witness :
    let poolOf : Nat → Pubkey := fun _ => witnessIncPool0
    let cap := baseEpochMintNat witnessIncCfg.initEpochMint.toNat witnessIncCfg.rampStep.toNat
      witnessIncCfg.terminalEpochMint.toNat
    ∃ cFinal : Chain,
      CompiledIncTrace witnessIncCfg witnessIncChain0 cFinal ∧
      ed25519IsOffCurve witnessIncOwner = false ∧
      IncCfgLive witnessIncCfg cFinal ∧
      IncPoolsSafe witnessIncCfg cFinal ∧
      IncPoolLive witnessIncCfg witnessIncPool0 cFinal ∧
      (incPoolRecord cFinal witnessIncPool0).epochMintCap = 500 ∧
      (incPoolRecord cFinal witnessIncPool0).totalMinted = 500 ∧
      (splMintSupply cFinal witnessIncCfg.mintKey).toNat = 500 ∧
      TargetClaimTrace ([witnessIncPool0].map TypedGovSafetyDefs.pubkeyToNat) (fun _ => 500)
        (pubkeyLedgerMap witnessIncCfg cFinal [witnessIncPool0]) 500 ∧
      ClaimTrace cap 1 (fun e => if e < 1 then livePoolMinted witnessIncCfg cFinal (poolOf e) else 0) 500 := by
  obtain ⟨s1, hDisp1, hB1, hPL1, hPR1, hCl1⟩ := step1_initPool
  let c1 := commitTx witnessIncChain0 (initPoolMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0) [] s1
  have hTr1 : CompiledIncTrace witnessIncCfg witnessIncChain0 c1 :=
    CompiledIncTrace.step (CompiledIncTrace.genesis witnessInc_genesis)
      (CompiledIncStep.incDispatch hB1 (by simp) (fun _ hNe => absurd rfl hNe) hDisp1)
  let c2 : Chain := { c1 with slot := 200 }
  have hTr2 : CompiledIncTrace witnessIncCfg witnessIncChain0 c2 :=
    CompiledIncTrace.step hTr1 (CompiledIncStep.slotTick 200 (by
      have : c1.slot = 100 := rfl
      rw [this]
      decide))
  have hPL2 : IncPoolLive witnessIncCfg witnessIncPool0 c2 :=
    ⟨hPL1.ownerProg, hPL1.size, hPL1.magic, hPL1.cfgMatch⟩
  have hPre3 := mk_submit_pre (c2 := c2) rfl hPL2 hPR1 hCl1
  obtain ⟨s3, -, hDisp3, hPL3, hPR3, hKL3, hKEp3, hKUn3, hKSc3, hKTgt3, hCl3⟩ :=
    inc_dispatch_submitReceipt_exists hPre3
  let c3 := commitTx c2
    (submitMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0 witnessIncChk
      witnessIncReceipt witnessIncOwner) [witnessIncOwner] s3
  have hNotSig : witnessIncCfg.incAuthKey ∉ ([witnessIncOwner] : List Pubkey) := by decide
  have hTr3 : CompiledIncTrace witnessIncCfg witnessIncChain0 c3 :=
    CompiledIncTrace.step hTr2
      (CompiledIncStep.incDispatch (submitBounds hPre3) hNotSig (fun _ hNe => absurd rfl hNe) hDisp3)
  let c4 : Chain := { c3 with slot := 260 }
  have hTr4 : CompiledIncTrace witnessIncCfg witnessIncChain0 c4 :=
    CompiledIncTrace.step hTr3 (CompiledIncStep.slotTick 260 (by
      have : c3.slot = 200 := rfl
      rw [this]
      decide))
  have hA4 : ∀ k, k ≠ witnessIncPool0 → k ≠ witnessIncChk →
      c4.accts k = witnessIncChain0.accts k := fun k hkp hkk => by
    change c3.accts k = witnessIncChain0.accts k
    rw [hCl3 k hkp hkk]
    exact hCl1 k hkp
  have hPL4 : IncPoolLive witnessIncCfg witnessIncPool0 c4 :=
    ⟨hPL3.ownerProg, hPL3.size, hPL3.magic, hPL3.cfgMatch⟩
  have hKL4 : IncChkLive witnessIncCfg witnessIncChk witnessIncOwner c4 :=
    ⟨hKL3.ownerProg, hKL3.size, hKL3.magic, hKL3.cfgMatch, hKL3.owner⟩
  have hPR4 : incPoolRecord c4 witnessIncPool0 =
      { magic := INC_POOL_MAGIC, cfg := witnessIncCfg.cfgKey, epoch := 0,
        epochMintCap := 500, totalScore := 1000, totalMinted := 0, target := witnessIncTarget } := by
    change incPoolRecord c3 witnessIncPool0 = _
    rw [hPR3, show incPoolRecord c2 witnessIncPool0 = incPoolRecord c1 witnessIncPool0 from rfl, hPR1]
    rfl
  have hKEp4 : (incChkRecord c4 witnessIncChk).lastEpoch = 0 := by
    change (incChkRecord c3 witnessIncChk).lastEpoch = 0
    rw [hKEp3, show incPoolRecord c2 witnessIncPool0 = incPoolRecord c1 witnessIncPool0 from rfl, hPR1]
  have hPre5 := mk_claim_pre (c4 := c4) rfl hPL4 hKL4 hPR4 hKEp4 hKUn3 hKSc3 hKTgt3 hA4
  obtain ⟨hB5, s5, -, hDisp5, hPL5, hPR5, hSup5, -⟩ :=
    inc_dispatch_claimEpoch_exists
      (by
        unfold Chain.acctOrEmpty
        rw [hA4 witnessIncOwner (by decide) (by decide)]
        decide +kernel)
      (by
        unfold Chain.acctOrEmpty
        rw [hA4 witnessIncCfg.incAuthKey (by decide) (by decide)]
        decide +kernel)
      (by
        unfold Chain.acctOrEmpty
        rw [hA4 splTokenProgId (by decide) (by decide)]
        decide +kernel)
      hPre5
  let c5 := commitTx c4
    (claimMetas witnessIncCfg.cfgKey witnessIncPool0 witnessIncChk witnessIncOwner
      witnessIncCfg.mintKey witnessIncDestTok witnessIncCfg.incAuthKey splTokenProgId)
    [witnessIncOwner] s5
  have hTr5 : CompiledIncTrace witnessIncCfg witnessIncChain0 c5 :=
    CompiledIncTrace.step hTr4
      (CompiledIncStep.incDispatch hB5 hNotSig (fun _ hNe => absurd rfl hNe) hDisp5)
  obtain ⟨hCL5, hPS5, -⟩ := compiled_inc_trace_mint_cap_and_supply witnessIncCfg_wf hTr5
  have hCap5 : (incPoolRecord c5 witnessIncPool0).epochMintCap = 500 := by rw [hPR5, hPR4]
  have hMnt5 : (incPoolRecord c5 witnessIncPool0).totalMinted = 500 := by
    rw [hPR5, hPR4]
    decide
  have hEp5 : (incPoolRecord c5 witnessIncPool0).epoch = 0 := by rw [hPR5, hPR4]
  have hSup5Nat : (splMintSupply c5 witnessIncCfg.mintKey).toNat = 500 := by
    have hSup4 : splMintSupply c4 witnessIncCfg.mintKey = 0 := by
      unfold splMintSupply Chain.acctOrEmpty
      rw [hA4 witnessIncCfg.mintKey (by decide) (by decide)]
      decide +kernel
    rw [hSup5, hSup4]
    decide
  have hLiveM5 : livePoolMinted witnessIncCfg c5 witnessIncPool0 = 500 := by
    unfold livePoolMinted
    dsimp only
    rw [ite_eq_left ⟨hPL5.ownerProg, hPL5.size, hPL5.magic, hPL5.cfgMatch⟩, hMnt5]
    rfl
  obtain ⟨subT, hTProj, hTEx, -, -⟩ :=
    compiled_inc_trace_projects_to_targetClaimTrace witnessIncCfg_wf [witnessIncPool0]
      (List.pairwise_singleton _ _) (fun _ => 500)
      (fun k hk _ => by
        have hEq : k = witnessIncPool0 := List.mem_singleton.mp hk
        subst hEq
        rw [hCap5]
        decide) hTr5
  have hSubT500 : subT = 500 := by
    rw [hTEx]
    simp [hLiveM5]
  rw [hSubT500] at hTProj
  obtain ⟨subC, hCProj, hCEx, -, -, -⟩ :=
    compiled_inc_trace_projects_to_claimTrace (E := 1) witnessIncCfg_wf (fun _ => witnessIncPool0)
      (fun e1 e2 h1 h2 _ => by omega)
      (fun e he _ => by
        have h0 : e = 0 := by omega
        subst h0
        rw [hEp5]
        rfl) hTr5
  have hSubC500 : subC = 500 := by
    rw [hCEx]
    simp [TypedGovernanceSpecs.sumTo, hLiveM5]
  rw [hSubC500] at hCProj
  exact ⟨c5, hTr5, witnessIncOwner_onCurve, hCL5, hPS5, hPL5, hCap5, hMnt5, hSup5Nat, hTProj, hCProj⟩

end Percolator.Verify.TypedIncSafetyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyWitness."
