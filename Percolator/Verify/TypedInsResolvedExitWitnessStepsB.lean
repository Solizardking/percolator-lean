import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stages 3 & 4 (Bankruptcy Wind-Down + Op 16 ResolveMarket, Issue #163)

Executes real compiled `Core.dispatch` + `commitTx` for:
- Stage 3a (`rChain2 → rChain3`): Op 10 `RefreshLeg` W (`I : 4000 → 3229`, `insFronted : 0 → 771`),
- Stage 3b (`rChain3 → rChain4`): Op 12 `Liquidate mode=0` L (`I : 3229 → 3949`,
  `insFronted : 771 → 51`, `status = STATUS_WINDDOWN`, uncovered debt `U = 51`),
- Stage 3c (`rChain4 → rChain5`): Op 13 `ClearDeadLeg` W (`oi = rawBasis = activeLegs = 0`),
- Stage 4 (`rChain5 → rChain6`): Op 16 `ResolveMarket` (`insFronted : 51 → 0`,
  `status = STATUS_RESOLVED`, `insurance = 3949`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessStepsB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper

/-! ### Stage 3a: `Core.dispatch` Op 10 (`RefreshLeg` W) -/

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

private theorem s3_fast_eq :
    serializeTx rChain2 rMetasRef [] rIxRef fCoreProg = s3Fast := by
  apply fastSerializeMem_eq_serializeTx rChain2 rMetasRef [] rIxRef fCoreProg
    s3Specs s3Dpairs 3 (totalAccsBytes s3Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩

private def s3Dirty : List Pubkey := [fDexKey, fMktKey, rPflW]

private theorem s3_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s3Fast) (fun s =>
      s3Dirty.all (fun k =>
        optAcctEqb ((commitTx rChain2 rMetasRef [] s).accts k) (rChain3.accts k)) = true) = true := by
  decide +kernel

theorem stage3a_refresh_winner :
    ∃ s3,
      Core.dispatch ACC_MEM_LO (serializeTx rChain2 rMetasRef [] rIxRef fCoreProg) = .ok () s3 ∧
      commitTx rChain2 rMetasRef [] s3 = rChain3 := by
  obtain ⟨s3, hDisp, hAll⟩ := checkedResult_ok s3_exec_check
  refine ⟨s3, s3_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s3Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    exact optAcctEqb_eq (List.all_eq_true.mp hAll k hMem)
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel))) (Or.inl rfl)

/-! ### Stage 3b: `Core.dispatch` Op 12 (`Liquidate mode=0` L -> `STATUS_WINDDOWN`, `U = 51`) -/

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

private theorem s4_fast_eq :
    serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg = s4Fast := by
  apply fastSerializeMem_eq_serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg
    s4Specs s4Dpairs 7 (totalAccsBytes s4Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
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
      s4Dirty.all (fun k =>
        optAcctEqb ((commitTx rChain3 rMetasLiq [] s).accts k) (rChain4.accts k)) = true) = true := by
  decide +kernel

theorem stage3b_liquidate_bankrupt :
    ∃ s4,
      Core.dispatch ACC_MEM_LO (serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg) = .ok () s4 ∧
      commitTx rChain3 rMetasLiq [] s4 = rChain4 := by
  obtain ⟨s4, hDisp, hAll⟩ := checkedResult_ok s4_exec_check
  refine ⟨s4, s4_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s4Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    exact optAcctEqb_eq (List.all_eq_true.mp hAll k hMem)
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))

/-! ### Stage 3c: `Core.dispatch` Op 13 (`ClearDeadLeg` W) -/

private def s5Specs : List SerializedAccSpec := s3Specs

private def s5Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1571 3949, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt4Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rPflWRefPieces, 976, mkSpec rPflW fCoreProg false true false 976)]

private def s5Fast : SvmState :=
  fastSerializeTx rChain4 s5Specs s5Dpairs 3 (totalAccsBytes s5Specs) rIxClr fCoreProg

private theorem s5_fast_eq :
    serializeTx rChain4 rMetasClr [] rIxClr fCoreProg = s5Fast := by
  apply fastSerializeMem_eq_serializeTx rChain4 rMetasClr [] rIxClr fCoreProg
    s5Specs s5Dpairs 3 (totalAccsBytes s5Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩

private theorem s5_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s5Fast) (fun s =>
      s3Dirty.all (fun k =>
        optAcctEqb ((commitTx rChain4 rMetasClr [] s).accts k) (rChain5.accts k)) = true) = true := by
  decide +kernel

theorem stage3c_clear_dead_leg :
    ∃ s5,
      Core.dispatch ACC_MEM_LO (serializeTx rChain4 rMetasClr [] rIxClr fCoreProg) = .ok () s5 ∧
      commitTx rChain4 rMetasClr [] s5 = rChain5 := by
  obtain ⟨s5, hDisp, hAll⟩ := checkedResult_ok s5_exec_check
  refine ⟨s5, s5_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s3Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    exact optAcctEqb_eq (List.all_eq_true.mp hAll k hMem)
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

private theorem s6_fast_eq :
    serializeTx rChain5 rMetasRes [] rIxRes fCoreProg = s6Fast := by
  apply fastSerializeMem_eq_serializeTx rChain5 rMetasRes [] rIxRes fCoreProg
    s6Specs s6Dpairs 2 (totalAccsBytes s6Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩

private def s6Dirty : List Pubkey := [fDexKey, fMktKey]

private theorem s6_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s6Fast) (fun s =>
      s6Dirty.all (fun k =>
        optAcctEqb ((commitTx rChain5 rMetasRes [] s).accts k) (rChain6.accts k)) = true) = true := by
  decide +kernel

theorem stage4_resolve_market :
    ∃ s6,
      Core.dispatch ACC_MEM_LO (serializeTx rChain5 rMetasRes [] rIxRes fCoreProg) = .ok () s6 ∧
      commitTx rChain5 rMetasRes [] s6 = rChain6 := by
  obtain ⟨s6, hDisp, hAll⟩ := checkedResult_ok s6_exec_check
  refine ⟨s6, s6_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hMem : k ∈ s6Dirty := metaIsWritable_mem_dirty (by decide +kernel) hw
    exact optAcctEqb_eq (List.all_eq_true.mp hAll k hMem)
  · intro k hw
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl)

#print axioms stage3a_refresh_winner
#print axioms stage3b_liquidate_bankrupt
#print axioms stage3c_clear_dead_leg
#print axioms stage4_resolve_market

end Percolator.Verify.TypedInsResolvedExitWitnessStepsB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessStepsB."
