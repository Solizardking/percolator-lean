import Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stage 3a (Op 10 RefreshLeg W, Issue #163)

Executes real compiled `Core.dispatch` + `commitTx` for Stage 3a (`rChain2 -> rChain3`):
Op 10 `RefreshLeg` W (`I : 4000 -> 3229`, `insFronted : 0 -> 771`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessSteps3a

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper

private def s3Specs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec rPflW fCoreProg false true false 976]

private def s3Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1520 4000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt2Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rPflW0Pieces, 976, mkSpec rPflW fCoreProg false true false 976)]

private def s3Fast : SvmState :=
  fastSerializeTx rChain2 s3Specs s3Dpairs 3 (totalAccsBytes s3Specs) rIxRef fCoreProg

private theorem s3_specs_eq : txAccSpecs rChain2 rMetasRef [] = s3Specs := by
  decide +kernel

private theorem s3_fast_eq :
    serializeTx rChain2 rMetasRef [] rIxRef fCoreProg = s3Fast := by
  apply fastSerializeMem_eq_serializeTx rChain2 rMetasRef [] rIxRef fCoreProg
    s3Specs s3Dpairs 3 (totalAccsBytes s3Specs) s3_specs_eq (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩

private def s3Dirty : List Pubkey := [fDexKey, fMktKey, rPflW]

private theorem s3_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s3Fast) (fun s =>
      (checkSlot s (accPtr ACC_MEM_LO s3Specs 0) fCoreProg 10000000
          (rDexPieces 5520 2291 3229) 136 &&
       checkSlot s (accPtr ACC_MEM_LO s3Specs 1) fCoreProg 10000000 rMkt3Pieces 464 &&
       checkSlot s (accPtr ACC_MEM_LO s3Specs 2) fCoreProg 10000000 rPflWRefPieces 976) = true) =
      true := by
  decide +kernel

private theorem rChain3_accts_dirty :
    rChain3.accts fDexKey =
      some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 5520 2291 3229))) ∧
    rChain3.accts fMktKey =
      some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces rMkt3Pieces)) ∧
    rChain3.accts rPflW =
      some (mkAcct rPflW fCoreProg 10000000 (baOfPieces rPflWRefPieces)) := by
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
    rw [rChain3, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hK]

theorem stage3a_refresh_winner :
    ∃ s3,
      Core.dispatch ACC_MEM_LO (serializeTx rChain2 rMetasRef [] rIxRef fCoreProg) = .ok () s3 ∧
      commitTx rChain2 rMetasRef [] s3 = rChain3 := by
  obtain ⟨s3, hDisp, hAll⟩ := checkedResult_ok s3_exec_check
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨⟨h0, h1⟩, h2⟩ := hAll
  have ⟨hT0, hT1, hT2⟩ := rChain3_accts_dirty
  refine ⟨s3, s3_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s3Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    rw [commitTx_accts_eq_go s3_specs_eq]
    simp only [s3Dirty, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · rw [hT0]
      simp only [commitAcctsGo, rMetasRef, s3Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h0 rfl (by decide))
    · rw [hT1]
      simp only [commitAcctsGo, rMetasRef, s3Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h1 rfl (by decide))
    · rw [hT2]
      simp only [commitAcctsGo, rMetasRef, s3Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h2 rfl (by decide))
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel))) (Or.inl rfl)

#print axioms stage3a_refresh_winner

end Percolator.Verify.TypedInsResolvedExitWitnessSteps3a

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessSteps3a."
