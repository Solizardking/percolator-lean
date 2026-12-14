import Percolator.Verify.TypedIncClaimWitnessSetup

/-!
# Concrete Kernel-Verified Non-Vacuity Witness for Two-LP Claim Liveness (Issue #156)

Executes the complete real compiled two-LP story from pre-pool state `wCInit` with canonical
`tryFindPda` mint authority (`bump = 255`) and genuine on-curve Ed25519 LP signers
(`wOwnerA ≠ wOwnerB`, `¬ ConcreteIsOffCurvePda wOwnerA`, `¬ ConcreteIsOffCurvePda wOwnerB`):
1. Real compiled `IncentivesModule.dispatch` Op 1 (`InitEpochPool`) at `slot = 100` produces pool
   birth `wC0` (`cap = 100`, `totalScore = 0`, `totalMinted = 0`, `noLiveChks`).
2. Monotonic slot advance `100 → 110` (`wC0 → wC0S`).
3. Real compiled `IncentivesModule.dispatch` Op 2 (`SubmitReceipt`) for LP A (`scoreA = 100`).
4. Real compiled `IncentivesModule.dispatch` Op 2 (`SubmitReceipt`) for LP B (`scoreB = 200`,
   `totalScore = 300`).
5. Monotonic slot advance to `claimOpenSlot = 115` (`wC2 → wC3`).
6. Real compiled `IncentivesModule.dispatch` Op 3 (`ClaimEpoch`) for LP A (`payoutA = 33 > 0`,
   `destA = 33`, `totalMinted = 33`).
7. Real compiled `IncentivesModule.dispatch` Op 3 (`ClaimEpoch`) for LP B (`payoutB = 66 > 0`,
   `destB = 66`, `totalMinted = 99 ≤ 100`, `mintSupply = 99` — NEVER hitting `capExceeded`).
-/

namespace Percolator.Verify.TypedIncClaimWitness

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimTrace Percolator.Verify.TypedIncClaimStory
open Percolator.Verify.TypedIncClaimWitnessData Percolator.Verify.TypedIncClaimWitnessSetup

private theorem wC3_chkA_live : IncChkLive wCfg wChkA wOwnerA wC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wC3_chkB_live : IncChkLive wCfg wChkB wOwnerB wC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wC3_mint_live : IncMintLive wCfg wC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private theorem wC3_destA_live : IncDestTokenLive wCfg wDestA wC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wC3_destB_live : IncDestTokenLive wCfg wDestB wC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wC3_vals :
    (chkRecord wC3 wChkA).hasClaimed = 0 ∧
    (chkRecord wC3 wChkB).hasClaimed = 0 ∧
    (chkRecord wC3 wChkA).epochScore.toNat = 100 ∧
    (chkRecord wC3 wChkB).epochScore.toNat = 200 ∧
    (poolRecord wC3 wPoolKey).totalScore.toNat = 300 ∧
    (poolRecord wC3 wPoolKey).epochMintCap.toNat = 100 ∧
    (poolRecord wC3 wPoolKey).totalMinted.toNat = 0 ∧
    (splMintSupply wC3 wMintKey).toNat = 0 ∧
    (splTokenAmount wC3 wDestA).toNat = 0 ∧
    (splTokenAmount wC3 wDestB).toNat = 0 ∧
    cfgClaimOpenSlot wCfg wC3 = 115 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **Concrete Kernel-Verified Non-Vacuity Witness (Issue #156)**:
    From pre-pool state `wCInit` at slot `100` through real compiled Op 1 (`InitEpochPool`)
    producing pool birth `wC0`, slot advance `100 → 110`, two real compiled `SubmitReceipt` steps
    with distinct on-curve Ed25519 LP signers (`wOwnerA ≠ wOwnerB`, owning `wDestA` and `wDestB`),
    and a slot advance to `115`: LP A (`score = 100`) claims `payoutA = 33 > 0` first via real
    compiled `IncentivesModule.dispatch` with canonical `tryFindPda` mint authority, and LP B
    (`score = 200`) subsequently claims `payoutB = 66 > 0` without hitting `capExceeded`
    (`totalMinted = 99 ≤ 100`, `mintSupply = 99`, `destA = 33`, `destB = 66`). -/
theorem inc_two_lp_claim_liveness_witness :
    (∃ sPostInit,
      handleInitEpochPool ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wCfg.incProg) =
        .ok () sPostInit ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wCfg.incProg) =
        .ok () sPostInit ∧
      commitTx wCInit initPoolMetas [] sPostInit = wC0 ∧
      IncPoolBirth wCfg (commitTx wCInit initPoolMetas [] sPostInit)) ∧
    wOwnerA ≠ wOwnerB ∧
    ¬ ConcreteIsOffCurvePda wOwnerA ∧
    ¬ ConcreteIsOffCurvePda wOwnerB ∧
    splTokenOwner wC3 wDestA = wOwnerA ∧
    splTokenOwner wC3 wDestB = wOwnerB ∧
    IncPoolBirth wCfg wC0 ∧
    IncPoolTrace wCfg wC0 wC3 ∧
    (chkRecord wC3 wChkA).epochScore.toNat = 100 ∧
    (chkRecord wC3 wChkB).epochScore.toNat = 200 ∧
    (poolRecord wC3 wPoolKey).totalScore.toNat = 300 ∧
    (poolRecord wC3 wPoolKey).epochMintCap.toNat = 100 ∧
    let metasA := claimMetas wCfg wChkA wOwnerA wDestA
    let metasB := claimMetas wCfg wChkB wOwnerB wDestB
    ∃ sPostA,
      handleClaimEpoch ACC_MEM_LO (serializeTx wC3 metasA [wOwnerA] claimIx wCfg.incProg) = .ok () sPostA ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx wC3 metasA [wOwnerA] claimIx wCfg.incProg) = .ok () sPostA ∧
      let cA := commitTx wC3 metasA [wOwnerA] sPostA
      IncPoolTrace wCfg wC0 cA ∧
      (chkRecord cA wChkA).hasClaimed = 1 ∧
      (splTokenAmount cA wDestA).toNat = 33 ∧
      ∃ sPostB,
        handleClaimEpoch ACC_MEM_LO (serializeTx cA metasB [wOwnerB] claimIx wCfg.incProg) = .ok () sPostB ∧
        IncentivesModule.dispatch ACC_MEM_LO (serializeTx cA metasB [wOwnerB] claimIx wCfg.incProg) = .ok () sPostB ∧
        let cB := commitTx cA metasB [wOwnerB] sPostB
        IncPoolTrace wCfg wC0 cB ∧
        (chkRecord cB wChkB).hasClaimed = 1 ∧
        (poolRecord cB wPoolKey).totalMinted.toNat = 99 ∧
        (splMintSupply cB wMintKey).toNat = 99 ∧
        (splTokenAmount cB wDestB).toNat = 66 := by
  obtain ⟨hUA, hUB, hSA, hSB, hTot, hCap, hM0, hSup0, hDA0, hDB0, hOpen⟩ := wC3_vals
  obtain ⟨hOwnerNe, hOnA, hOnB⟩ := wOwners_onCurve
  have hDestOwnA : splTokenOwner wC3 wDestA = wOwnerA := by decide +kernel
  have hDestOwnB : splTokenOwner wC3 wDestB = wOwnerB := by decide +kernel
  have hPoolK : wCfg.poolKey = wPoolKey := rfl
  have hMintK : wCfg.mintKey = wMintKey := rfl
  have hDistA : ClaimKeysDistinct wCfg wChkA wOwnerA wDestA := by
    unfold ClaimKeysDistinct
    decide
  have hDistB : ClaimKeysDistinct wCfg wChkB wOwnerB wDestB := by
    unfold ClaimKeysDistinct
    decide
  have hCross : wChkB ≠ wDestA ∧ wDestB ≠ wChkA ∧ wDestB ≠ wDestA ∧ wOwnerB ≠ wChkA ∧ wOwnerB ≠ wDestA := by decide
  have hSzA : ClaimSizeBounds wCfg wOwnerA wC3 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hSzB : ClaimSizeBounds wCfg wOwnerB wC3 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hSlot : cfgClaimOpenSlot wCfg wC3 ≤ wC3.slot.toNat := by
    rw [hOpen]
    decide
  obtain ⟨_, _, _, _, _, sPostA, hHA, hDispA, hTrA, hPayA, hChkA, hDstA,
      sPostB, hHB, hDispB, hTrB, hPayB, hChkB, hMintedB, _, hSupB, hDstB⟩ :=
    inc_two_lp_claim_liveness_story wBirth wTrace3 (by decide) hOwnerNe wC3_chkA_live wC3_chkB_live
      wC3_mint_live wC3_destA_live wC3_destB_live hDestOwnA hDestOwnB hDistA hDistB hCross hSzA hSzB hSlot
      hUA hUB (by omega) (by omega) (by
        rw [hPoolK]
        omega)
      (by rw [hMintK, hPoolK, hSup0, hSA, hSB, hCap, hTot]
          decide)
      (by rw [hPoolK, hDA0, hSA, hCap, hTot]
          decide)
      (by rw [hPoolK, hDB0, hSB, hCap, hTot]
          decide)
  rw [hPoolK] at hPayA hPayB hDstA hMintedB hSupB hDstB
  rw [hMintK] at hSupB
  have hPA33 : (UInt64.ofNat ((chkRecord wC3 wChkA).epochScore.toNat *
      (poolRecord wC3 wPoolKey).epochMintCap.toNat / (poolRecord wC3 wPoolKey).totalScore.toNat)).toNat = 33 := by
    rw [hPayA, hSA, hCap, hTot]
  have hPB66 : (UInt64.ofNat ((chkRecord wC3 wChkB).epochScore.toNat *
      (poolRecord wC3 wPoolKey).epochMintCap.toNat / (poolRecord wC3 wPoolKey).totalScore.toNat)).toNat = 66 := by
    rw [hPayB, hSB, hCap, hTot]
  exact ⟨wInitPoolExec, hOwnerNe, hOnA, hOnB, hDestOwnA, hDestOwnB, wBirth, wTrace3,
    hSA, hSB, hTot, hCap, sPostA, hHA, hDispA, hTrA,
    by rw [hChkA],
    by rw [hDstA, hDA0, hPA33],
    sPostB, hHB, hDispB, hTrB,
    by rw [hChkB],
    by rw [hMintedB, hM0, hPA33, hPB66],
    by rw [hSupB, hSup0, hPA33, hPB66],
    by rw [hDstB, hDB0, hPB66]⟩

end Percolator.Verify.TypedIncClaimWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimWitness."
