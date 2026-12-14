import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import Percolator.Verify.TypedInsResolvedExitWitnessDep
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stages 1 & 2 (LP A RequestWithdraw + Linked LP B Deposit, Issue #163)

Executes real compiled `InsuranceModule.dispatch` + `commitTx` for:
1. Stage 1 (`rChain0 -> rChain1`): LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)`
   (`delay = 2800`, `xCap = 1000`, `unlock = 5700`),
2. Stage 2 (`rChain1 -> rChain2`): ONE complete linked LP B `InsuranceModule.dispatch` Op 1
   `Deposit(1000)` on `serializeLinkedInsTx` with committed CPI writeback through `Core.dispatch`
   Op 8 `DepositInsurance(1000)` -> SPL `TransferChecked(1000)` (`commitTx = rChain2`,
   `I : 3000 -> 4000`, `S : 3000 -> 4000`, `vault : 4520 -> 5520`, `srcB : 5000 -> 4000`),
   re-exported from `TypedInsResolvedExitWitnessDep`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessStepsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper

/-! ### Stage 1: LP A `InsuranceModule.dispatch` Op 4 (`RequestWithdraw(1000)`) -/

private def s1Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false false false 168,
   mkSpec fRecA fModProg false true false 136,
   mkSpec fOwnerA systemProgId true false false 0,
   mkSpec fMktKey fCoreProg false false false 464]

private def s1Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 3000, 168, mkSpec fInsPool fModProg false false false 168),
   (rRecA0Pieces, 136, mkSpec fRecA fModProg false true false 136),
   ([], 0, mkSpec fOwnerA systemProgId true false false 0),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false false false 464)]

private def s1Fast : SvmState :=
  fastSerializeTxWithCpi rChain0 s1Specs s1Dpairs 4 (totalAccsBytes s1Specs)
    rIxReq fModProg defaultCpiHandler

private theorem s1_fast_eq :
    serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler = s1Fast := by
  apply fastSerializeMem_eq_serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg
    defaultCpiHandler s1Specs s1Dpairs 4 (totalAccsBytes s1Specs)
    (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩

private theorem s1_exec_check :
    checkedResult (InsuranceModule.dispatch ACC_MEM_LO s1Fast) (fun s =>
      optAcctEqb ((commitTx rChain0 rMetasReq rSgReq s).accts fRecA)
        (rChain1.accts fRecA) = true) = true := by
  decide +kernel

theorem stage1_request_withdraw :
    ∃ s1,
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler) = .ok () s1 ∧
      commitTx rChain0 rMetasReq rSgReq s1 = rChain1 := by
  obtain ⟨s1, hDisp, hRec⟩ := checkedResult_ok s1_exec_check
  refine ⟨s1, s1_fast_eq.symm ▸ hDisp, commitTx_eq_target rfl ?_ ?_⟩
  · intro k hw
    have hk : k ∈ [fRecA] := metaIsWritable_mem_dirty (by decide +kernel) hw
    rw [List.mem_singleton.mp hk]
    exact optAcctEqb_eq hRec
  · intro k hw
    have hNe : k ≠ fRecA := metaIsWritable_false_ne hw (by decide +kernel)
    exact rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr hNe) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

/-! ### Stage 2: Linked LP B `InsuranceModule.dispatch` Op 1 (`Deposit(1000)`) -> Core Op 8 -> SPL -/

theorem stage2_lpB_deposit :
    ∃ s2,
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
      commitTx rChain1 rMetasDep rSgDep s2 = rChain2 :=
  Percolator.Verify.TypedInsResolvedExitWitnessDep.stage2_lpB_deposit

#print axioms stage1_request_withdraw
#print axioms stage2_lpB_deposit

end Percolator.Verify.TypedInsResolvedExitWitnessStepsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessStepsA."
