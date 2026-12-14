import Percolator.Verify.TypedGovSafetyTrace
import Percolator.Verify.TypedGovPropAuthTrace
import Percolator.Verify.TypedGovUnlockExists
import Percolator.Verify.TypedGovWitnessSteps

/-!
# Concrete Multi-Step Governance Safety & Proposal-Auth Non-Vacuity Witness

Closes Deliverable 4 (Governance half) of issue `#154`: constructs a concrete 5-step compiled
`GovernanceModule.dispatch` trace starting from canonical-bump-`255` genesis `witnessChain0`:
1. Fresh `LockVoteCoins` (op 1, `100` tokens, authentic SPL `TransferChecked`):
   `escrow : 0 → 100`, `vault : 0 → 100`, `ownerTok : 150 → 50`.
2. `CastVote` (op 4, canonical `VoteRecord` PDA `bump = 254`) on live `witnessProp`:
   `yesVotes : 0 → 100`, `escrow.unlockSlot : 0 → 200`.
3. `FinalizeProposal` (op 5) on `witnessProp` (`100 > 150 / 2` strict majority, within window):
   `witnessProp.passed : 0 → 1`.
4. `slotTick 250` advancing past `votingEndSlot = 200`.
5. `UnlockVoteCoins` (op 2, `40` tokens, authentic PDA-signed SPL `TransferChecked`):
   `escrow : 100 → 60`, `vault : 100 → 60`, `ownerTok : 50 → 90`.

Simultaneously inhabits:
- `TypedGovSafetyTrace.CompiledGovTrace` + `compiled_gov_trace_projects_to_escrowTrace`,
- `TypedGovSafetyTrace.compiled_gov_trace_escrow_solvency` (`60 ≤ 60`),
- `TypedGovPropAuthTrace.compiled_gov_trace_propAuthInv` +
  `compiled_gov_trace_proposal_passed_authorized` (yielding a real `PropFinalizeWitness`).
-/

namespace Percolator.Verify.TypedGovSafetyWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockExists
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSafetyTrace
open Percolator.Verify.TypedGovPropAuthStepA Percolator.Verify.TypedGovPropAuthTrace
open Percolator.Verify.TypedGovFreshLockPrefix Percolator.Verify.TypedGovFreshLockExists
open Percolator.Verify.TypedGovCastVoteRun Percolator.Verify.TypedGovCastVoteExists
open Percolator.Verify.TypedGovFinPropExists Percolator.Verify.TypedGovWitnessFixture
open Percolator.Verify.TypedGovWitnessSteps

private theorem witness_govGenesis : GovGenesis witnessCfg witnessChain0 := by
  refine ⟨witnessRealm_live0, fun k => ?_⟩
  by_cases h1 : k = witnessRealm
  · exact h1 ▸ by decide +kernel
  by_cases h2 : k = witnessMint
  · exact h2 ▸ by decide +kernel
  by_cases h3 : k = witnessVault
  · exact h3 ▸ by decide +kernel
  by_cases h4 : k = witnessEscrow
  · exact h4 ▸ by decide +kernel
  by_cases h5 : k = witnessOwnerTok
  · exact h5 ▸ by decide +kernel
  by_cases h6 : k = witnessProp
  · exact h6 ▸ by decide +kernel
  by_cases h7 : k = witnessVoteRec
  · exact h7 ▸ by decide +kernel
  have hSz : (witnessChain0.acctOrEmpty k).data.size = 0 := by
    unfold Chain.acctOrEmpty
    rw [witnessChain0_other_none h1 h2 h3 h4 h5 h6 h7]
    rfl
  simp [liveEscrowAmt, hSz, VoteEscrow.size]

private theorem witness_propGenesis : GovPropGenesis witnessCfg witnessChain0 := by
  intro k hL _
  by_cases h6 : k = witnessProp
  · exact h6 ▸ by decide +kernel
  exfalso
  have hMag := hL.magic
  by_cases h1 : k = witnessRealm
  · exact absurd (h1 ▸ hMag) (by decide +kernel)
  by_cases h2 : k = witnessMint
  · exact absurd (h2 ▸ hMag) (by decide +kernel)
  by_cases h3 : k = witnessVault
  · exact absurd (h3 ▸ hMag) (by decide +kernel)
  by_cases h4 : k = witnessEscrow
  · exact absurd (h4 ▸ hMag) (by decide +kernel)
  by_cases h5 : k = witnessOwnerTok
  · exact absurd (h5 ▸ hMag) (by decide +kernel)
  by_cases h7 : k = witnessVoteRec
  · exact absurd (h7 ▸ hMag) (by decide +kernel)
  have hSz : (witnessChain0.acctOrEmpty k).data.size = 0 := by
    unfold Chain.acctOrEmpty
    rw [witnessChain0_other_none h1 h2 h3 h4 h5 h6 h7]
    rfl
  exact absurd (hSz ▸ hL.size) (by decide)

/-- **Concrete 5-Step Governance Compiled Safety & Proposal-Auth Non-Vacuity Witness**:
    Executes compiled `GovernanceModule.dispatch` through fresh `LockVoteCoins` (100) → `CastVote`
    (`yes = 100`) → `FinalizeProposal` (`passed = 1`) → `slotTick 250` → `UnlockVoteCoins` (40),
    simultaneously inhabiting `CompiledGovTrace`, `EscrowTrace` projection, vault solvency, and
    authorized proposal passage (`PropFinalizeWitness`). -/
theorem gov_safety_and_prop_auth_witness :
    ∃ cFinal : Chain,
      CompiledGovTrace witnessCfg witnessChain0 cFinal ∧
      GovRealmLive witnessCfg cFinal ∧
      EscrowTrace (splTokenAmount cFinal witnessCfg.vaultKey).toNat
        (pubkeyLedger witnessCfg cFinal) ∧
      liveEscrowAmt witnessCfg cFinal witnessEscrow = 60 ∧
      (splTokenAmount cFinal witnessCfg.vaultKey).toNat = 60 ∧
      GovPropLive witnessCfg witnessProp cFinal ∧
      (propRecord cFinal witnessProp).passed = 1 ∧
      PropFinalizeWitness witnessCfg witnessChain0 witnessProp
        (propPayload (propRecord cFinal witnessProp)) := by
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
  -- Step 3: FinalizeProposal (passed: 0 → 1)
  have hR2A : m.c2.acctOrEmpty witnessCfg.realmKey = witnessChain0.acctOrEmpty witnessRealm := m.hR2A
  have hM2A : m.c2.acctOrEmpty witnessCfg.mintKey = witnessChain0.acctOrEmpty witnessMint := m.hM2A
  obtain ⟨sFin, -, hDisp3, -, hPOwn3, hPSz3, hProp3, hClean3⟩ :=
    gov_dispatch_finalizeProposal_exists m.hR2 witnessFinPropKeys_distinct
      m.hPEx2 m.hPOwn2 m.hPSz2
      (by rw [m.hProp2]
          decide +kernel)
      (by rw [m.hProp2]
          decide +kernel)
      (by rw [m.hProp2]
          decide +kernel)
      (by rw [m.hProp2]
          decide +kernel)
      (by rw [m.hProp2, hR2A]
          decide +kernel)
      (by rw [m.hSlot2, m.hProp2, hR2A]
          decide +kernel)
      (by rw [m.hProp2, hM2A]
          decide +kernel)
  let c3 := commitTx m.c2 (finPropMetas witnessCfg witnessProp) [] sFin
  have hB3 := finPropBounds witnessFinPropKeys_distinct m.hR2 m.hPSz2
  have hTr3 : CompiledGovTrace witnessCfg witnessChain0 c3 :=
    CompiledGovTrace.step hTr2
      (CompiledGovStep.govDispatch m.c2 _ _ _ sFin hB3 (by simp)
        (fun hOp _ => absurd hOp (by decide)) hDisp3)
  -- Step 4: slotTick 250
  let c4 : Chain := { c3 with slot := 250 }
  have hTr4 : CompiledGovTrace witnessCfg witnessChain0 c4 :=
    CompiledGovTrace.step hTr3 (CompiledGovStep.slotTick c3 250 (by
      change m.c2.slot.toNat ≤ 250
      rw [m.hSlot2]
      decide))
  have hR4 : GovRealmLive witnessCfg c4 :=
    realmLive_of_accts m.hR2 (hClean3 witnessRealm (by decide))
      (hClean3 witnessMint (by decide)) (hClean3 witnessVault (by decide))
  have hD4 : GovDestTokenLive witnessCfg witnessOwnerTok c4 :=
    destLive_of_acct m.hD2 (hClean3 witnessOwnerTok (by decide))
  have hEsc4Eq : c4.accts witnessEscrow = m.c2.accts witnessEscrow := hClean3 witnessEscrow (by decide)
  have hE4A : c4.acctOrEmpty witnessEscrow = m.c2.acctOrEmpty witnessEscrow := by
    unfold Chain.acctOrEmpty
    rw [hEsc4Eq]
  have hEL4 : GovEscrowLive witnessCfg witnessEscrow witnessOwner c4 :=
    ⟨hEsc4Eq ▸ m.hEL2.exists_, hE4A ▸ m.hEL2.ownerProg, hE4A ▸ m.hEL2.size,
     by simpa [escrowRecord, hE4A] using m.hEL2.magic,
     by simpa [escrowRecord, hE4A] using m.hEL2.realm,
     by simpa [escrowRecord, hE4A] using m.hEL2.owner⟩
  have hSz4 : UnlockSizeBounds witnessCfg witnessOwner c4 :=
    ⟨by change (c3.acctOrEmpty witnessOwner).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [hClean3 witnessOwner (by decide), m.hOwn2Eq]
        decide +kernel,
     by change (c3.acctOrEmpty witnessEscAuth).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [hClean3 witnessEscAuth (by decide), m.hAuth2Eq]
        decide +kernel,
     by change (c3.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [hClean3 splTokenProgId (by decide), m.hTok2Eq]
        decide +kernel⟩
  have hEAmt4 : (escrowAmount c4 witnessEscrow).toNat = 100 := by
    unfold escrowAmount escrowRecord
    rw [hE4A]
    exact m.hEAmt2
  have hUnl4 : (escrowUnlockSlot c4 witnessEscrow).toNat = 200 := by
    unfold escrowUnlockSlot escrowRecord
    rw [hE4A]
    exact m.hUnl2
  have hVAmt4 : (splTokenAmount c4 witnessCfg.vaultKey).toNat = 100 := by
    unfold splTokenAmount Chain.acctOrEmpty
    rw [show c4.accts witnessCfg.vaultKey = m.c2.accts witnessCfg.vaultKey from
      hClean3 witnessVault (by decide)]
    exact m.hVAmt2
  have hDAmt4 : (splTokenAmount c4 witnessOwnerTok).toNat = 50 := by
    unfold splTokenAmount Chain.acctOrEmpty
    rw [show c4.accts witnessOwnerTok = m.c2.accts witnessOwnerTok from
      hClean3 witnessOwnerTok (by decide)]
    exact m.hDAmt2
  -- Step 5: UnlockVoteCoins (40)
  obtain ⟨sUnl, hHand5, hDisp5, -, hEsc5, hAmt5, hV5, -⟩ :=
    gov_dispatch_unlockVoteCoins_exists (amount := 40) witnessCfg_wf hR4 hEL4 hD4
      witnessUnlockKeys_distinct hSz4 (by decide)
      (by rw [hEAmt4]
          decide)
      (by change (escrowUnlockSlot c4 witnessEscrow).toNat ≤ (250 : UInt64).toNat
          rw [hUnl4]
          decide)
      (by rw [hVAmt4]
          decide)
      (by rw [hDAmt4]
          decide)
  let c5 := commitTx c4 (unlockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
    [witnessOwner] sUnl
  have hB5 := unlockBounds hR4 hEL4 hD4 hSz4 40
  have hTr5 : CompiledGovTrace witnessCfg witnessChain0 c5 :=
    CompiledGovTrace.step hTr4
      (CompiledGovStep.govDispatch c4 _ _ _ sUnl hB5 (by decide)
        (fun _ hNe => absurd rfl hNe) hDisp5)
  obtain ⟨hR5, hProj5⟩ := compiled_gov_trace_projects_to_escrowTrace witnessCfg_wf witness_govGenesis hTr5
  have hProp5Eq : c5.accts witnessProp = c4.accts witnessProp := by
    rcases commitTx_accts_cases c4 (unlockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
        [witnessOwner] sUnl witnessProp with hEq | ⟨j, hj, hkj, -⟩
    · exact hEq
    · have hMem : witnessProp ∈
          (unlockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok).map TxAccMeta.key :=
        List.mem_map.mpr ⟨_, List.getElem_mem hj, hkj⟩
      exact absurd hMem (by decide)
  have hP5A : c5.acctOrEmpty witnessProp = c3.acctOrEmpty witnessProp := by
    unfold Chain.acctOrEmpty
    rw [hProp5Eq]
  have hP5Rec : propRecord c5 witnessProp =
      { GovProposal.readBytes (m.c2.acctOrEmpty witnessProp).data with passed := 1 } := by
    unfold propRecord
    rw [hP5A]
    exact hProp3
  have hP5Live : GovPropLive witnessCfg witnessProp c5 :=
    ⟨hP5A ▸ hPOwn3, hP5A ▸ hPSz3,
     by rw [hP5Rec, m.hProp2]
        decide +kernel,
     by rw [hP5Rec, m.hProp2]
        decide +kernel⟩
  have hP5NV : (propRecord c5 witnessProp).actionKind ≠ 3 := by
    rw [hP5Rec, m.hProp2]
    decide +kernel
  have hP5Pass : (propRecord c5 witnessProp).passed = 1 := by
    rw [hP5Rec]
  have hWit5 := compiled_gov_trace_proposal_passed_authorized witnessCfg_wf witness_govGenesis
    witness_propGenesis hTr5 hP5Live hP5NV hP5Pass
  rcases Percolator.Verify.TypedGovVaultStepC2.unlock_cpi_bundle hR4 hB5 hHand5 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hOwn5E, hSz5E, _, _⟩
  have hOwn5E' : (c5.acctOrEmpty witnessEscrow).owner = witnessCfg.govProg := hOwn5E
  have hSz5E' : (c5.acctOrEmpty witnessEscrow).data.size = VoteEscrow.size.toNat := hSz5E
  have hMag5E : (VoteEscrow.readBytes (c5.acctOrEmpty witnessEscrow).data).magic = GOV_ESCROW_MAGIC := by
    change (escrowRecord c5 witnessEscrow).magic = GOV_ESCROW_MAGIC
    rw [hEsc5]
    exact hEL4.magic
  have hRlm5E : (VoteEscrow.readBytes (c5.acctOrEmpty witnessEscrow).data).realm = witnessCfg.realmKey := by
    change (escrowRecord c5 witnessEscrow).realm = witnessCfg.realmKey
    rw [hEsc5]
    exact hEL4.realm
  have hLE5 : liveEscrowAmt witnessCfg c5 witnessEscrow = 60 := by
    simp only [liveEscrowAmt, hOwn5E', hSz5E', hMag5E, hRlm5E, and_self, ↓reduceIte]
    change (escrowAmount c5 witnessEscrow).toNat = 60
    rw [hAmt5, hEAmt4]
    rfl
  have hVault5 : (splTokenAmount c5 witnessCfg.vaultKey).toNat = 60 := by
    rw [hV5, hVAmt4]
    rfl
  exact ⟨c5, hTr5, hR5, hProj5, hLE5, hVault5, hP5Live, hP5Pass, hWit5⟩

end Percolator.Verify.TypedGovSafetyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSafetyWitness."
