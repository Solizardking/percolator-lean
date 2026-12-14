import Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stage 3b (Op 12 Liquidate mode=0 L, Issue #163)

Executes real compiled `Core.dispatch` + `commitTx` for Stage 3b (`rChain3 -> rChain4`):
Op 12 `Liquidate mode=0` L (`I : 3229 -> 3949`, `insFronted : 771 -> 51`,
`status = STATUS_WINDDOWN`, uncovered debt `U = 51`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessSteps3b

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper

private def s4Specs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec rPflL fCoreProg false true false 976,
   mkSpec rTokLiq splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]

private def s4Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 2291 3229, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt3Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rPflL0Pieces, 976, mkSpec rPflL fCoreProg false true false 976),
   (rTokPieces rOracle 0, 165, mkSpec rTokLiq splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 5520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0)]

private def s4Fast : SvmState :=
  fastSerializeTx rChain3 s4Specs s4Dpairs 7 (totalAccsBytes s4Specs) rIxLiq fCoreProg

private theorem s4_specs_eq : txAccSpecs rChain3 rMetasLiq [] = s4Specs := by
  decide +kernel

private theorem s4_fast_eq :
    serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg = s4Fast := by
  apply fastSerializeMem_eq_serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg
    s4Specs s4Dpairs 7 (totalAccsBytes s4Specs) s4_specs_eq (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl, rfl⟩
  | 6 => exact ⟨rfl, rfl, rfl⟩

private def s4Dirty : List Pubkey := [fDexKey, fMktKey, rPflL, rTokLiq, fVaultKey]

private theorem s4_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s4Fast) (fun s =>
      (checkSlot s (accPtr ACC_MEM_LO s4Specs 0) fCoreProg 10000000
          (rDexPieces 5520 1571 3949) 136 &&
       checkSlot s (accPtr ACC_MEM_LO s4Specs 1) fCoreProg 10000000 rMkt4Pieces 464 &&
       checkSlot s (accPtr ACC_MEM_LO s4Specs 2) fCoreProg 10000000 rPflLLiqPieces 976 &&
       checkSlot s (accPtr ACC_MEM_LO s4Specs 3) splTokenProgId 10000000
          (rTokPieces rOracle 0) 165 &&
       checkSlot s (accPtr ACC_MEM_LO s4Specs 5) splTokenProgId 10000000
          (rTokPieces fVaultKey 5520) 165) = true) = true := by
  decide +kernel

private theorem rChain4_accts_dirty :
    rChain4.accts fDexKey =
      some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 5520 1571 3949))) ∧
    rChain4.accts fMktKey =
      some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces rMkt4Pieces)) ∧
    rChain4.accts rPflL =
      some (mkAcct rPflL fCoreProg 10000000 (baOfPieces rPflLLiqPieces)) ∧
    rChain4.accts rTokLiq =
      some (mkAcct rTokLiq splTokenProgId 10000000 (baOfPieces (rTokPieces rOracle 0))) ∧
    rChain4.accts fVaultKey =
      some (mkAcct fVaultKey splTokenProgId 10000000 (baOfPieces (rTokPieces fVaultKey 5520))) := by
  have hK : (fMktKey == fDexKey) = false ∧ (fInsPool == fDexKey) = false ∧
      (fBufPool == fDexKey) = false ∧ (fDexKey == fDexKey) = true ∧
      (fMktKey == fMktKey) = true ∧
      (fMktKey == rPflL) = false ∧ (fInsPool == rPflL) = false ∧
      (fBufPool == rPflL) = false ∧ (fDexKey == rPflL) = false ∧ (fRecA == rPflL) = false ∧
      (fOwnerA == rPflL) = false ∧ (fDestA == rPflL) = false ∧ (fRecB == rPflL) = false ∧
      (fOwnerB == rPflL) = false ∧ (fSrcB == rPflL) = false ∧ (fMintKey == rPflL) = false ∧
      (fVaultKey == rPflL) = false ∧ (splTokenProgId == rPflL) = false ∧
      (fCoreProg == rPflL) = false ∧ (rPflW == rPflL) = false ∧ (rPflL == rPflL) = true ∧
      (fMktKey == rTokLiq) = false ∧ (fInsPool == rTokLiq) = false ∧
      (fBufPool == rTokLiq) = false ∧ (fDexKey == rTokLiq) = false ∧
      (fRecA == rTokLiq) = false ∧ (fOwnerA == rTokLiq) = false ∧ (fDestA == rTokLiq) = false ∧
      (fRecB == rTokLiq) = false ∧ (fOwnerB == rTokLiq) = false ∧ (fSrcB == rTokLiq) = false ∧
      (fMintKey == rTokLiq) = false ∧ (fVaultKey == rTokLiq) = false ∧
      (splTokenProgId == rTokLiq) = false ∧ (fCoreProg == rTokLiq) = false ∧
      (rPflW == rTokLiq) = false ∧ (rPflL == rTokLiq) = false ∧ (rTokLiq == rTokLiq) = true ∧
      (fMktKey == fVaultKey) = false ∧ (fInsPool == fVaultKey) = false ∧
      (fBufPool == fVaultKey) = false ∧ (fDexKey == fVaultKey) = false ∧
      (fRecA == fVaultKey) = false ∧ (fOwnerA == fVaultKey) = false ∧
      (fDestA == fVaultKey) = false ∧ (fRecB == fVaultKey) = false ∧
      (fOwnerB == fVaultKey) = false ∧ (fSrcB == fVaultKey) = false ∧
      (fMintKey == fVaultKey) = false ∧ (fVaultKey == fVaultKey) = true := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rChain4, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hK]

theorem stage3b_liquidate_bankrupt :
    ∃ s4,
      Core.dispatch ACC_MEM_LO (serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg) = .ok () s4 ∧
      commitTx rChain3 rMetasLiq [] s4 = rChain4 := by
  obtain ⟨s4, hDisp, hAll⟩ := checkedResult_ok s4_exec_check
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h5⟩ := hAll
  have ⟨hT0, hT1, hT2, hT3, hT5⟩ := rChain4_accts_dirty
  refine ⟨s4, s4_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s4Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    rw [commitTx_accts_eq_go s4_specs_eq]
    simp only [s4Dirty, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · rw [hT0]
      simp only [commitAcctsGo, rMetasLiq, s4Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h0 rfl (by decide))
    · rw [hT1]
      simp only [commitAcctsGo, rMetasLiq, s4Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h1 rfl (by decide))
    · rw [hT2]
      simp only [commitAcctsGo, rMetasLiq, s4Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h2 rfl (by decide))
    · rw [hT3]
      simp only [commitAcctsGo, rMetasLiq, s4Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h3 rfl (by decide))
    · rw [hT5]
      simp only [commitAcctsGo, rMetasLiq, s4Specs, mkSpec, ↓reduceIte]
      exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot h5 rfl (by decide))
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))

#print axioms stage3b_liquidate_bankrupt

end Percolator.Verify.TypedInsResolvedExitWitnessSteps3b

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessSteps3b."
