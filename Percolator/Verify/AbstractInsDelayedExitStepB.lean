import Percolator.Verify.AbstractInsDelayedExitStepBCore
import Percolator.Verify.AbstractInsDelayedStepsA
import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
import Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
import Percolator.Verify.AbstractInsDelayedWithdrawTx
import LeanSVM.Verify.Hygiene
/-! # Concrete LP B Op 2 (`Withdraw(100)`) Linked CPI Execution & Commit (Issue #148)

One `AbstractLinkedCpiTx.LinkedCpiTx` built by `AbstractInsDelayedWithdrawTx.withdraw_linkedCpiTx`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedExitStepB
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.MathSpecs Percolator Percolator.Core Percolator.InsuranceModule AccountView
open AbstractInsDelayedFixture AbstractInsDelayedBridge AbstractInsDelayedStepsA AbstractInsDelayedWithdrawTx
open AbstractAuthenticModuleWithdrawStage AbstractAuthenticModuleWithdrawFrame AbstractAuthenticModuleCpiWithdraw
open TypedModuleMathAndIns TypedChainComposition AbstractCpiWitnessKit AbstractInsDelayedExitStepBCore
private def bRecBP (sh pend unlock reqSl xCap minSh : UInt64) : List BufPiece := [.u32 MAGIC_INS_RECPT, .u32 0,
  .word sh, .pub fInsPool, .pub fOwnerB, .word 0, .word pend, .word unlock, .word 0, .word reqSl, .word xCap,
  .word minSh]
private def bSpecs : List SerializedAccSpec := [mkSpec fInsPool fModProg false true false 168, mkSpec fRecB fModProg
  false true false 136, mkSpec fOwnerB systemProgId true false false 0, mkSpec fDexKey fCoreProg false true false 136,
  mkSpec fMktKey fCoreProg false true false 464, mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey
  splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId
  systemProgId false false false 0, mkSpec fCoreProg systemProgId false false false 0]
private def bTail : List (List BufPiece × Nat × SerializedAccSpec) := [([], 0, bSpecs[2]), (bDexP 6000 4000, 136,
  bSpecs[3]), (bMktP 4000, 464, bSpecs[4]), (bTokP fOwnerB 5000, 165, bSpecs[5]), (bMintP, 82, bSpecs[6]), (bTokP
  fVaultKey 10000, 165, bSpecs[7]), ([], 0, bSpecs[8]), ([], 0, bSpecs[9])]
private def bDpairs := (bPoolP 2000, 168, bSpecs[0]) :: (bRecBP 500 100 2900 100 200 500, 136, bSpecs[1]) :: bTail
private def bPostPre := (bPoolP 1900, 168, bSpecs[0]) :: (bRecBP 400 0 0 0 0 400, 136, bSpecs[1]) :: bTail
def bFast : SvmState := fastSerializeLinkedTx (fChain1 0) bSpecs bDpairs 10 (totalAccsBytes bSpecs) fIxB fModProg
  fCoreProg Core.dispatch defaultCpiHandler
theorem bFast_eq : serializeLinkedInsTx (fChain1 0) fMetasB fSgB fIxB fModProg fCoreProg = bFast := by
  have hSp : txAccSpecs (fChain1 0) fMetasB fSgB = bSpecs := by decide +kernel
  have hD : (List.finRange 10).all (fun j => ((fChain1 0).acctOrEmpty fMetasB[j.val].key).data.data == (baOfPieces
    bDpairs[j.val].1).data) = true := by decide +kernel
  refine serializeLinkedTx_eq_fast (fChain1 0) fMetasB fSgB fIxB fModProg fCoreProg Core.dispatch defaultCpiHandler
    bSpecs bDpairs 10 (totalAccsBytes bSpecs) hSp (by decide) ?_ (by decide) rfl
  intro j _ hj'
  have hB := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp hD ⟨j, hj'⟩ (List.mem_finRange _)))
  match j, hj' with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ => exact ⟨hB, rfl, rfl⟩
private def bBuf : Ptr := STACK_MEM_HI - 832
private def bPre : SvmState := stepPost (withdrawPre bFast)
private abbrev bV (k : Nat) : Ptr := accPtr ACC_MEM_LO bSpecs k
private def bRegions : List MemRegion := [snapRegion bPre.mem bBuf 736] ++ slotRegions bSpecs bPostPre
private theorem b_pre_ok :
    withdrawPre bFast = .ok [bBuf, bBuf + 152, bBuf + 640, 100, 200, 1900, 4000] bPre :=
  of_stepOkVal (by decide +kernel)
private theorem b_pre_alloc : bPre.txDataAllocated = 0 := by decide +kernel
private theorem b_pre_handler : bPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch
    defaultCpiHandler := by cpi_kernel_rfl
private theorem b_burn_chk : stepOkPred (withdrawBurn bFast) (fun r t => (r.1.pool == bV 0) && (r.1.receipt == bV 1) &&
    (r.1.dex == bV 3) && (r.1.market == bV 4) && (r.1.token == bV 5) && (r.1.mint == bV 6) && (r.1.vault == bV 7) &&
    (r.1.tokenProgram == bV 8) && (r.2.2.2.2.2.2.2.1 > 0) && regionsOk t.mem ((slotRegions bSpecs bPostPre).take 2)) =
    true := by decide +kernel
private theorem b_drop2_chk : regionsOk bFast.mem ((slotRegions bSpecs bPostPre).drop 2) = true := by decide +kernel
private theorem bFast_valid : ValidSerializedInput bFast ACC_MEM_LO bSpecs 9 :=
  valid_of_chk (by decide) (by decide) (by decide +kernel)
private theorem bPre_reg : regionsOk bPre.mem bRegions = true := by
  obtain ⟨rMid, bMid, hBurn, hChk⟩ := of_stepOkPred b_burn_chk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hR1⟩, hD3⟩, hM4⟩, hT5⟩, hMi6⟩, hV7⟩, hTP8⟩, _⟩, hTake2⟩ := hChk
  obtain ⟨r1, s1, hB1, hTail⟩ := (bind_ok_iff ..).mp b_pre_ok
  have hBmEq := SvmStep.ok.inj (hBurn.symm.trans hB1)
  rw [← hBmEq.1, ← hBmEq.2] at hTail
  obtain ⟨rW, sW, hW, hBW⟩ := (bind_ok_iff ..).mp hBurn
  obtain ⟨⟨⟩, sB, hB, hPure⟩ := (bind_ok_iff ..).mp hBW
  have hF := wdPreWrites_facts ⟨by decide, by decide⟩ hW
  obtain ⟨rfl, hEqM⟩ := SvmStep.ok.inj hPure
  obtain ⟨hSpMid, hMemMid⟩ := wdBurnWrites_frame (hP0.symm ▸ by decide) (hR1.symm ▸ by decide) (hEqM ▸ hB)
  have hMidHi : bMid.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpMid ▸ Nat.le_trans hF.2.2.2.spLe (Nat.le_refl _)
  have hMidLo : 800 ≤ bMid.stackSp.toNat :=
    Nat.le_trans (Nat.le_sub_of_add_le (by decide : 800 + 96 ≤ STACK_MEM_HI.toNat)) (hSpMid ▸ hF.2.2.1.1)
  obtain ⟨p, sPr, hPr, hSu⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨xSu, sSu, hS1, hP2⟩ := (bind_ok_iff ..).mp hSu
  obtain ⟨hStPr, hMemPr, hTblP⟩ := wdCpiPrep_frame (by omega) hMidHi hPr
  rw [hD3, hM4, hP0, hT5, hMi6, hV7, hTP8] at hTblP
  obtain ⟨_, _, _, _, _, hSc, _, _⟩ := cpiWithdrawStage_run bFast_valid (by decide)
    (fun k => match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩|⟨9,_⟩ => rfl)
    ⟨Nat.le_trans (by omega) hStPr.1, Nat.le_trans hStPr.2 hMidHi⟩
    (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide : (736 : UInt64).toNat < 800 - 56)
      (Nat.le_trans (by omega) hStPr.1))) hTblP hS1
  have hMemT : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → bPre.mem x = bMid.mem x := fun x hx => (SvmStep.ok.inj hP2).2 ▸
    (hSc.outside x (Or.inr (Nat.le_trans (Nat.le_trans hStPr.2 hMidHi) hx))).trans (hMemPr x fun h => h.elim
      (fun h1 => Nat.not_lt.mpr hx h1) id)
  have hDrop2Mem : ∀ x : Ptr, (bV 2).toNat ≤ x.toNat → bPre.mem x = bFast.mem x := fun x hx =>
    have hxSt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide) hx
    (hMemT x hxSt).trans ((hMemMid x fun h => h.elim (fun ha => absurd ha (Nat.not_lt.mpr hxSt)) (fun h => h.elim
      (fun hb => Nat.not_le.mpr (hP0 ▸ hb).2 (Nat.le_trans (by decide : (dataPtr (bV 0)).toNat + 168 ≤ (bV 2).toNat)
      hx)) (fun hc => Nat.not_le.mpr (hR1 ▸ hc).2 (Nat.le_trans (by decide : (dataPtr (bV 1)).toNat + 136 ≤ (bV
      2).toNat) hx)))).trans (hF.2.2.2.mem x fun h => h.elim (fun hl => absurd hl (Nat.not_lt.mpr (Nat.le_trans (by
      decide) hxSt))) id))
  refine regionsOk_append (regionsOk_snap bPre.mem bBuf 736) (by
    rw [← List.take_append_drop 2 (slotRegions bSpecs bPostPre)]
    exact regionsOk_append (regionsOk_congr (by decide) (fun x hx => (hMemT x hx).symm) hTake2) (regionsOk_congr
      (by decide) (fun x hx => (hDrop2Mem x hx).symm) b_drop2_chk))
private abbrev bPreN : SvmState := over bPre bRegions
private abbrev bUN : SvmState := over bU (slotRegions bcSpecs bcPostDpairs)
private theorem b_checks : cpiMarshalChecks fCoreProg bPreN bBuf (bBuf + 152) 7 (bBuf + 640) 1 bcSpecs bcDpairs
    bIxCore && cpiWritebackChecks bPreN bUN (cpiInv bPreN bBuf (bBuf + 152) 7 (bBuf + 640) 1) bcSpecs &&
    commitCheck (fChain1 0) fMetasB fSgB (cpiPostMem bPreN bUN (cpiInv bPreN bBuf (bBuf + 152) 7 (bBuf + 640) 1)
      bcSpecs) (fChain2 0) [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true := by decide +kernel
private theorem b_bundle : CpiStepBundle fCoreProg Core.dispatch defaultCpiHandler bPre bU bBuf (bBuf + 152) 7
    (bBuf + 640) 1 bcSpecs bcDpairs bIxCore :=
  have hC := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp b_checks).1
  ⟨b_pre_handler, over_eq bPre_reg ▸ hC.1, b_pre_alloc ▸ bCore_ok, b_pre_alloc ▸ bCore_diff,
    over_eq bCore_reg ▸ over_eq bPre_reg ▸ hC.2⟩
theorem lpB_commit : ∃ postB, InsuranceModule.dispatch ACC_MEM_LO bFast = .ok () postB ∧
    commitTx (fChain1 0) fMetasB fSgB postB = fChain2 0 := by
  obtain ⟨rMid, bMid, hBurn, hChk⟩ := of_stepOkPred b_burn_chk
  have hComChk : commitCheck (fChain1 0) fMetasB fSgB (cpiPostMem bPre bU (cpiInv bPre bBuf (bBuf + 152) 7 (bBuf + 640)
      1) bcSpecs) (fChain2 0) [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true :=
    over_eq bCore_reg ▸ over_eq bPre_reg ▸ ((Bool.and_eq_true _ _).mp b_checks).2
  exact (withdraw_linkedCpiTx (valid_dispatch_eq_withdrawK0 bFast_valid (by decide) (by decide) (by decide +kernel))
    hBurn (of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChk).1).2) b_pre_ok
    b_bundle).commit hComChk (fun k hw => let z {t : Pubkey} (h : k = t) := Bool.noConfusion (h ▸ hw)
      (accts_eq_except_lpB 0 k z z z z z z).symm)
end Percolator.Verify.AbstractInsDelayedExitStepB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedExitStepB."