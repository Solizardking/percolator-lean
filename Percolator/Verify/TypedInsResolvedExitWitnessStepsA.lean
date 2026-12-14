import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import Percolator.Verify.TypedAuthenticPoolWitnessMod
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Witness: Stages 1 & 2 (LP A RequestWithdraw + LP B Deposit, Issue #163)

Executes real compiled `InsuranceModule` + `Core.dispatch` + `commitTx` for:
1. Stage 1 (`rChain0 → rChain1`): LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)`
   (`delay = 2800`, `xCap = 1000`, `unlock = 5700`),
2. Stage 2 (`rChain1 → rChain2`): LP B `InsuranceModule` Op 1 `Deposit(2000)` (`witPreProg`:
   `depPreInit` -> `depInitReceipt` -> `depWrites` -> `cpiDepSetup`, mutating `fInsPool` and
   `fRecB` to `rChain2`) composed with real compiled `Core.dispatch` Op 8 `DepositInsurance(2000)`
   -> SPL `TransferChecked(2000)` (mutating `fDexKey`, `fMktKey`, `fSrcB`, `fVaultKey` to `rChain2`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessStepsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedAuthenticPoolWitnessMod

/-! ### Stage 1: LP A `InsuranceModule.dispatch` Op 4 (`RequestWithdraw(1000)`) -/

private def s1Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false false false 168,
   mkSpec fRecA fModProg false true false 136,
   mkSpec fOwnerA systemProgId true false false 0,
   mkSpec fMktKey fCoreProg false false false 464]

private def s1Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 2000, 168, mkSpec fInsPool fModProg false false false 168),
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

/-! ### Stage 2a: Real Compiled `Core.dispatch` Op 8 (`DepositInsurance(2000)`) -> SPL Transfer -/

def rMetasCoreDep : List TxAccMeta :=
  [⟨fDexKey, true⟩, ⟨fMktKey, true⟩, ⟨fOwnerB, false⟩, ⟨fSrcB, true⟩,
   ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩]

def rIxCoreDep : ByteArray := ByteArray.mk #[IxOp.depositInsurance] ++ WitnessAuto.wWord 2000

private def s2cSpecs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fOwnerB systemProgId true false false 0,
   mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]

private def s2cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 3520 1520 2000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 3520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0)]

private def s2cFast : SvmState :=
  fastSerializeTx rChain1 s2cSpecs s2cDpairs 7 (totalAccsBytes s2cSpecs) rIxCoreDep fCoreProg

private theorem s2c_fast_eq :
    serializeTx rChain1 rMetasCoreDep rSgDep rIxCoreDep fCoreProg = s2cFast := by
  apply fastSerializeMem_eq_serializeTx rChain1 rMetasCoreDep rSgDep rIxCoreDep fCoreProg
    s2cSpecs s2cDpairs 7 (totalAccsBytes s2cSpecs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl, rfl⟩
  | 6 => exact ⟨rfl, rfl, rfl⟩

def s2cDirty : List Pubkey := [fDexKey, fMktKey, fSrcB, fVaultKey]

private theorem s2c_exec_check :
    checkedResult (Core.dispatch ACC_MEM_LO s2cFast) (fun s =>
      s2cDirty.all (fun k =>
        optAcctEqb ((commitTx rChain1 rMetasCoreDep rSgDep s).accts k) (rChain2.accts k)) = true) =
      true := by
  decide +kernel

theorem stage2a_core_deposit_insurance :
    ∃ s2c,
      Core.dispatch ACC_MEM_LO
        (serializeTx rChain1 rMetasCoreDep rSgDep rIxCoreDep fCoreProg) = .ok () s2c ∧
      ∀ k ∈ s2cDirty, (commitTx rChain1 rMetasCoreDep rSgDep s2c).accts k = rChain2.accts k := by
  obtain ⟨s2c, hDisp, hAll⟩ := checkedResult_ok s2c_exec_check
  exact ⟨s2c, s2c_fast_eq.symm ▸ hDisp, fun k hk => optAcctEqb_eq (List.all_eq_true.mp hAll k hk)⟩

/-! ### Stage 2b: LP B `InsuranceModule` Op 1 (`Deposit(2000)`) Pre-CPI Execution & Readback -/

private def s2Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168,
   mkSpec fRecB fModProg false true false 136,
   mkSpec fOwnerB systemProgId true false false 0,
   mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0,
   mkSpec fCoreProg systemProgId false false true 0]

private def s2Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 2000, 168, mkSpec fInsPool fModProg false true false 168),
   (rRecB0Pieces, 136, mkSpec fRecB fModProg false true false 136),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rDexPieces 3520 1520 2000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 3520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]

private def s2Fast : SvmState :=
  fastSerializeTxWithCpi rChain1 s2Specs s2Dpairs 10 (totalAccsBytes s2Specs)
    rIxDep fModProg defaultCpiHandler

private theorem s2_fast_eq :
    serializeTxWithCpi rChain1 rMetasDep rSgDep rIxDep fModProg defaultCpiHandler = s2Fast := by
  apply fastSerializeMem_eq_serializeTxWithCpi rChain1 rMetasDep rSgDep rIxDep fModProg
    defaultCpiHandler s2Specs s2Dpairs 10 (totalAccsBytes s2Specs)
    (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl, rfl⟩
  | 6 => exact ⟨rfl, rfl, rfl⟩
  | 7 => exact ⟨rfl, rfl, rfl⟩
  | 8 => exact ⟨rfl, rfl, rfl⟩
  | 9 => exact ⟨rfl, rfl, rfl⟩

private def s2PreCheck : Bool :=
  match witPreProg s2Fast with
  | .ok (_, _, 2000, 2000, 4000, 2000) s =>
    let c2 := commitTx rChain1 rMetasDep rSgDep s
    optAcctEqb (c2.accts fInsPool) (rChain2.accts fInsPool) &&
    optAcctEqb (c2.accts fRecB) (rChain2.accts fRecB)
  | _ => false

private theorem s2_pre_check : s2PreCheck = true := by decide +kernel

theorem stage2b_lpB_deposit_mod :
    ∃ buf infos s2m,
      witPreProg (serializeTxWithCpi rChain1 rMetasDep rSgDep rIxDep fModProg defaultCpiHandler) =
        .ok (buf, infos, 2000, 2000, 4000, 2000) s2m ∧
      (commitTx rChain1 rMetasDep rSgDep s2m).accts fInsPool = rChain2.accts fInsPool ∧
      (commitTx rChain1 rMetasDep rSgDep s2m).accts fRecB = rChain2.accts fRecB := by
  have h := s2_pre_check
  unfold s2PreCheck at h
  cases hR : witPreProg s2Fast with
  | err _ _ => simp [hR] at h
  | ok res s2m =>
    rcases res with ⟨buf, infos, amt, minted, newTot, nav⟩
    simp only [hR] at h
    by_cases hA : amt = 2000
    · subst hA
      by_cases hM : minted = 2000
      · subst hM
        by_cases hT : newTot = 4000
        · subst hT
          by_cases hN : nav = 2000
          · subst hN
            simp only [Bool.and_eq_true] at h
            exact ⟨buf, infos, s2m, s2_fast_eq.symm ▸ hR, optAcctEqb_eq h.1, optAcctEqb_eq h.2⟩
          · simp [hN] at h
        · simp [hT] at h
      · simp [hM] at h
    · simp [hA] at h

#print axioms stage1_request_withdraw
#print axioms stage2a_core_deposit_insurance
#print axioms stage2b_lpB_deposit_mod

end Percolator.Verify.TypedInsResolvedExitWitnessStepsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessStepsA."
