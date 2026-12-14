import Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stages 3c & 4 (ClearDeadLeg + Op 16 ResolveMarket, Issue #163)

Executes real compiled `Core.dispatch` + `commitTx` for:
- Stage 3c (`rChain4 -> rChain5`): Op 13 `ClearDeadLeg` W (`oi = rawBasis = activeLegs = 0`),
- Stage 4 (`rChain5 -> rChain6`): Op 16 `ResolveMarket` (`insFronted : 51 -> 0`,
  `status = STATUS_RESOLVED`, `insurance = 3949`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessStepsB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper

/-! ### Stage 3c: `Core.dispatch` Op 13 (`ClearDeadLeg` W) -/

private def s5Specs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec rPflW fCoreProg false true false 976]

private def s5Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1571 3949, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt4Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rPflWRefPieces, 976, mkSpec rPflW fCoreProg false true false 976)]

private def s5Fast : SvmState :=
  fastSerializeTx rChain4 s5Specs s5Dpairs 3 (totalAccsBytes s5Specs) rIxClr fCoreProg

private theorem s5_specs_eq : txAccSpecs rChain4 rMetasClr [] = s5Specs := by
  decide +kernel

private theorem s5_fast_eq :
    serializeTx rChain4 rMetasClr [] rIxClr fCoreProg = s5Fast := by
  apply fastSerializeMem_eq_serializeTx rChain4 rMetasClr [] rIxClr fCoreProg
    s5Specs s5Dpairs 3 (totalAccsBytes s5Specs) s5_specs_eq (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩

private def s5Dirty : List Pubkey := [fDexKey, fMktKey, rPflW]

private theorem s5_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s5Fast) (fun s =>
      (checkSlot s (accPtr ACC_MEM_LO s5Specs 0) fCoreProg 10000000
          (rDexPieces 5520 1571 3949) 136 &&
       checkSlot s (accPtr ACC_MEM_LO s5Specs 1) fCoreProg 10000000 rMkt5Pieces 464 &&
       checkSlot s (accPtr ACC_MEM_LO s5Specs 2) fCoreProg 10000000 rPflWClrPieces 976) = true) =
      true := by
  decide +kernel

private theorem rChain5_accts_dirty :
    rChain5.accts fDexKey =
      some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 5520 1571 3949))) ∧
    rChain5.accts fMktKey =
      some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces rMkt5Pieces)) ∧
    rChain5.accts rPflW =
      some (mkAcct rPflW fCoreProg 10000000 (baOfPieces rPflWClrPieces)) := by
  have hK : (fMktKey == fDexKey) = false ∧ (fInsPool == fDexKey) = false ∧
      (fBufPool == fDexKey) = false ∧ (fDexKey == fDexKey) = true ∧
      (fMktKey == fMktKey) = true ∧ (fMktKey == rPflW) = false ∧ (fInsPool == rPflW) = false ∧
      (fBufPool == rPflW) = false ∧ (fDexKey == rPflW) = false ∧ (fRecA == rPflW) = false ∧
      (fOwnerA == rPflW) = false ∧ (fDestA == rPflW) = false ∧ (fRecB == rPflW) = false ∧
      (fOwnerB == rPflW) = false ∧ (fSrcB == rPflW) = false ∧ (fMintKey == rPflW) = false ∧
      (fVaultKey == rPflW) = false ∧ (splTokenProgId == rPflW) = false ∧
      (fCoreProg == rPflW) = false ∧ (rPflW == rPflW) = true := by
    decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [rChain5, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hK]

theorem stage3c_clear_dead_leg :
    ∃ s5,
      Core.dispatch ACC_MEM_LO (serializeTx rChain4 rMetasClr [] rIxClr fCoreProg) = .ok () s5 ∧
      commitTx rChain4 rMetasClr [] s5 = rChain5 := by
  obtain ⟨s5, hDisp, hAll⟩ := checkedResult_ok s5_exec_check
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨⟨h0, h1⟩, h2⟩ := hAll
  have ⟨hT0, hT1, hT2⟩ := rChain5_accts_dirty
  refine ⟨s5, s5_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s5Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    rw [commitTx_accts_eq_go s5_specs_eq]
    simp only [s5Dirty, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · rw [hT0]
      simp only [commitAcctsGo, rMetasClr, s5Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h0 rfl (by decide))
    · rw [hT1]
      simp only [commitAcctsGo, rMetasClr, s5Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h1 rfl (by decide))
    · rw [hT2]
      simp only [commitAcctsGo, rMetasClr, s5Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h2 rfl (by decide))
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel))) (Or.inl rfl)

/-! ### Stage 4: `Core.dispatch` Op 16 (`ResolveMarket` -> `STATUS_RESOLVED`, `insFronted = 0`) -/

private def s6Specs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464]

private def s6Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1571 3949, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt5Pieces, 464, mkSpec fMktKey fCoreProg false true false 464)]

private def s6Fast : SvmState :=
  fastSerializeTx rChain5 s6Specs s6Dpairs 2 (totalAccsBytes s6Specs) rIxRes fCoreProg

private theorem s6_specs_eq : txAccSpecs rChain5 rMetasRes [] = s6Specs := by
  decide +kernel

private theorem s6_fast_eq :
    serializeTx rChain5 rMetasRes [] rIxRes fCoreProg = s6Fast := by
  apply fastSerializeMem_eq_serializeTx rChain5 rMetasRes [] rIxRes fCoreProg
    s6Specs s6Dpairs 2 (totalAccsBytes s6Specs) s6_specs_eq (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩

private def s6Dirty : List Pubkey := [fDexKey, fMktKey]

private theorem s6_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s6Fast) (fun s =>
      (checkSlot s (accPtr ACC_MEM_LO s6Specs 0) fCoreProg 10000000
          (rDexPieces 5520 1571 3949) 136 &&
       checkSlot s (accPtr ACC_MEM_LO s6Specs 1) fCoreProg 10000000 rMkt6Pieces 464) = true) =
      true := by
  decide +kernel

private theorem rChain6_accts_dirty :
    rChain6.accts fDexKey =
      some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 5520 1571 3949))) ∧
    rChain6.accts fMktKey =
      some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces rMkt6Pieces)) := by
  have hK : (fMktKey == fDexKey) = false ∧ (fInsPool == fDexKey) = false ∧
      (fBufPool == fDexKey) = false ∧ (fDexKey == fDexKey) = true ∧
      (fMktKey == fMktKey) = true := by
    decide
  refine ⟨?_, ?_⟩
  all_goals
    rw [rChain6, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hK]

theorem stage4_resolve_market :
    ∃ s6,
      Core.dispatch ACC_MEM_LO (serializeTx rChain5 rMetasRes [] rIxRes fCoreProg) = .ok () s6 ∧
      commitTx rChain5 rMetasRes [] s6 = rChain6 := by
  obtain ⟨s6, hDisp, hAll⟩ := checkedResult_ok s6_exec_check
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨h0, h1⟩ := hAll
  have ⟨hT0, hT1⟩ := rChain6_accts_dirty
  refine ⟨s6, s6_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s6Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    rw [commitTx_accts_eq_go s6_specs_eq]
    simp only [s6Dirty, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · rw [hT0]
      simp only [commitAcctsGo, rMetasRes, s6Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h0 rfl (by decide))
    · rw [hT1]
      simp only [commitAcctsGo, rMetasRes, s6Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h1 rfl (by decide))
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl)

#print axioms stage3c_clear_dead_leg
#print axioms stage4_resolve_market

end Percolator.Verify.TypedInsResolvedExitWitnessStepsB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessStepsB."
