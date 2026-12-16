import Percolator.Verify.AbstractInsPostResolveWitnessSteps
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Post-Resolve Delayed-Exit Witness (Issue #174)

Non-vacuity witness instantiating `ins_post_resolve_delayed_exit_end_to_end` on `concreteTypedWorld`
when the market starts `STATUS_RESOLVED`: LP A requests `400`, LP B withdraws `100` (`totalShares`:
`2000 -> 1900`, `insurance`: `4000 -> 3800`, zero `InsCrossTxSync`), clock ticks `2900 -> 5700`,
and LP A withdraws `400` receiving SPL credit `800 ≥ 400 * 800 / 400`.
-/

set_option autoImplicit false
namespace Percolator.Verify.AbstractInsPostResolveWitness
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto LeanSVM.Input Percolator
open Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedCorePoolNavComplete
  Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.AbstractInsQueueNiTrace
  Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.AbstractInsResolvedExitFixture Percolator.Verify.AbstractInsResolvedExitDep
  Percolator.Verify.AbstractInsResolvedExitSteps Percolator.Verify.AbstractInsPostResolveWitnessHyps
  Percolator.Verify.AbstractInsPostResolveExit Percolator.Verify.AbstractInsPostResolveWitnessHyps
  Percolator.Verify.AbstractInsPostResolveWitnessPre Percolator.Verify.AbstractInsPostResolveWitnessSteps

local notation "dPtr" => AccountView.dataPtr
local notation "r64" => SvmState.readU64
local notation "r8" => SvmState.readU8

private def prSpecsW : List SerializedAccSpec := [mkSpec fInsPool fModProg false true false 168,
  mkSpec fRecA fModProg false true false 136, mkSpec fOwnerA systemProgId true false false 0,
  mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
  mkSpec fDestA splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false true 0,
  mkSpec fCoreProg systemProgId false false true 0]
private def prDpW : List PrDp := [mkDp (rPoolPieces 0 1 1900) fInsPool fModProg false true false 168,
  mkDp prRecAReq fRecA fModProg false true false 136, mkDp [] fOwnerA systemProgId true false false 0,
  mkDp (rDexPieces 3800 0 3800) fDexKey fCoreProg false true false 136,
  mkDp (prMktP 3800) fMktKey fCoreProg false true false 464,
  mkDp (rTokPieces fOwnerA 100) fDestA splTokenProgId false true false 165,
  mkDp rMintPieces fMintKey splTokenProgId false false false 82,
  mkDp (rTokPieces fVaultKey 3800) fVaultKey splTokenProgId false true false 165,
  mkDp [] splTokenProgId systemProgId false false true 0, mkDp [] fCoreProg systemProgId false false true 0]
private def s3Fast :=
  fastSerializeLinkedInsTx prRefChain3 prSpecsW prDpW 10 (totalAccsBytes prSpecsW) fIxW fModProg fCoreProg
private theorem s3_specs : txAccSpecs prRefChain3 fMetasW fSgW = prSpecsW := by decide +kernel
private theorem s3_fast : serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg = s3Fast := by
  have hZL : (fMetasW.zip prSpecsW).length = 10 := rfl
  have hDL : prDpW.length = 10 := rfl
  refine fastSerializeMem_eq_serializeLinkedInsTx _ _ _ _ _ _ prSpecsW prDpW 10 (totalAccsBytes prSpecsW)
    s3_specs (by decide) ?_ (by decide) rfl
  intro j h1 h2
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩
private theorem s3_1 : WdP1 s3Fast prSpecsW 3800 := by decide +kernel
private theorem s3_2a : WdP2a s3Fast prSpecsW := by decide +kernel
private theorem s3_2b1 : WdP2b1 s3Fast prSpecsW 800 := by decide +kernel
private theorem s3_2b2 : WdP2b2 s3Fast prSpecsW 800 := by decide +kernel
private theorem s3_m : WdMProp s3Fast prSpecsW :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide +kernel, by decide +kernel⟩

private theorem s3_hyps :
    let spLs := prSpecsW
    let v := accPtr ACC_MEM_LO spLs
    let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO spLs + 8, 9⟩
    AgaveTxBounds prRefChain3 fMetasW fSgW fIxW ∧
    EndToEndPoolHyps 0 s3Fast ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
      (afterAccsPtr ACC_MEM_LO spLs + 8 + 9) ix (acctMktInsurance (prNav 3800 1900).market) ∧
    wdPayNat s3Fast ix (dPtr (v 0)) (dPtr (v 1)) (acctMktInsurance (prNav 3800 1900).market) = 800 ∧
    splBalance s3Fast (v 5) = 100 ∧ splBalance s3Fast (v 7) = 3800 ∧ r64 s3Fast (ix.ptr + 1) = 400 ∧
    r8 s3Fast (ix.ptr + 0) = 2 ∧ r8 s3Fast (dPtr (v 0) + InsPoolOff.poolKind) = 0 := by
  have hB : AgaveTxBounds prRefChain3 fMetasW fSgW fIxW := mkBnd (by decide) (by decide +kernel) (by decide +kernel)
  have hR : r64 s3Fast (dPtr (accPtr ACC_MEM_LO prSpecsW 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      r64 s3Fast (afterAccsPtr ACC_MEM_LO prSpecsW + 8 + 1) = 400 ∧
      r64 s3Fast (dPtr (accPtr ACC_MEM_LO prSpecsW 0) + InsPoolOff.totalShares) = 1900 ∧
      r64 s3Fast (dPtr (accPtr ACC_MEM_LO prSpecsW 1) + InsRecOff.exitCapPayout) = 800 ∧
      r64 s3Fast (dPtr (accPtr ACC_MEM_LO prSpecsW 1) + InsRecOff.pendingWithdrawShares) = 400 ∧
      acctMktInsurance (prNav 3800 1900).market = 3800 ∧
      splBalance s3Fast (accPtr ACC_MEM_LO prSpecsW 5) = 100 ∧
      splBalance s3Fast (accPtr ACC_MEM_LO prSpecsW 7) = 3800 ∧
      r8 s3Fast (afterAccsPtr ACC_MEM_LO prSpecsW + 8 + 0) = 2 ∧
      r8 s3Fast (dPtr (accPtr ACC_MEM_LO prSpecsW 0) + InsPoolOff.poolKind) = 0 := by decide +kernel
  have hPay : wdPayNat s3Fast ⟨afterAccsPtr ACC_MEM_LO prSpecsW + 8, 9⟩
      (dPtr (accPtr ACC_MEM_LO prSpecsW 0)) (dPtr (accPtr ACC_MEM_LO prSpecsW 1))
      (acctMktInsurance (prNav 3800 1900).market) = 800 := by
    unfold wdPayNat capNat floorMulDiv
    rw [hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1]
    decide
  have hMem3 : s3Fast.mem = (serializeTx prRefChain3 fMetasW fSgW fIxW fModProg).mem := by
    change s3Fast.mem = (serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg).mem
    rw [s3_fast]
  have hD := mk_directHyps _ 800 hB rfl rfl s3_specs hMem3 (by decide +kernel)
    (by rw [hR.2.2.2.2.2.1]
        exact s3_1) s3_2a s3_2b1 s3_2b2 s3_m hPay rfl
  exact ⟨hB, e2e_of_direct hD (by decide), hPay,
    hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2⟩

private theorem prSnap1_good : prSnap1.nav.Good :=
  ⟨fun _ => by decide +kernel, by decide +kernel, by decide, by decide⟩
private theorem prSnap1_res : acctMktStatus prSnap1.nav.market = STATUS_RESOLVED := by decide +kernel

private theorem s3_snap3_bundle {snap3 : Snapshot prTrack}
    (hNav3 : snap3.nav = prNav 3800 1900)
    (hSp3 : txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs prRefChain3 fMetasW fSgW)
    (hTx3 : serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
      serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg) :
    let sW := serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW prTrack.moduleId concreteTypedWorld.progId
    let vW := accPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW)
    let ixW : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8, 9⟩
    AgaveTxBounds prRefChain3 fMetasW fSgW fIxW ∧
    ((txAccSpecs snap3.chain fMetasW fSgW)[0]'(txAccSpecs_length snap3.chain fMetasW fSgW ▸
      (by decide : 0 < fMetasW.length))).isDup = false ∧
    ((txAccSpecs snap3.chain fMetasW fSgW)[1]'(txAccSpecs_length snap3.chain fMetasW fSgW ▸
      (by decide : 1 < fMetasW.length))).isDup = false ∧
    sW.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8 + 1) = 400 ∧
    sW.readU8 (ixW.ptr + 0) = 2 ∧
    EndToEndPoolHyps 0 sW ACC_MEM_LO 10 (vW 0) (vW 1) (vW 2) (vW 3) (vW 4) (vW 5) (vW 6) (vW 7) (vW 8) (vW 9)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8 + 9) ixW (acctMktInsurance snap3.nav.market) ∧
    sW.readU8 (dPtr (vW 0) + InsPoolOff.poolKind) = 0 ∧
    wdPayNat sW ixW (dPtr (vW 0)) (dPtr (vW 1)) (acctMktInsurance snap3.nav.market) = 800 ∧
    splBalance sW (vW 5) = 100 ∧ splBalance sW (vW 7) = 3800 := by
  obtain ⟨hB3, hE2E, hPay800, hB100, hV3800, hBurn400, hOpW, hKindW⟩ := s3_hyps
  have hTxF : serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg = s3Fast := hTx3.trans s3_fast
  have hSpF : txAccSpecs snap3.chain fMetasW fSgW = prSpecsW := hSp3.trans s3_specs
  have hNdW : (prSpecsW.all fun x => !x.isDup) = true := by decide +kernel
  have hNd0 : ((txAccSpecs snap3.chain fMetasW fSgW)[0]'(txAccSpecs_length snap3.chain fMetasW fSgW ▸
      (by decide : 0 < fMetasW.length))).isDup = false := by
    have hm := List.all_eq_true.mp hNdW (prSpecsW[0]'(by decide)) (List.getElem_mem _)
    simp only [Bool.not_eq_true'] at hm
    simp only [hSpF, hm]
  have hNd1 : ((txAccSpecs snap3.chain fMetasW fSgW)[1]'(txAccSpecs_length snap3.chain fMetasW fSgW ▸
      (by decide : 1 < fMetasW.length))).isDup = false := by
    have hm := List.all_eq_true.mp hNdW (prSpecsW[1]'(by decide)) (List.getElem_mem _)
    simp only [Bool.not_eq_true'] at hm
    simp only [hSpF, hm]
  have hMod : prTrack.moduleId = fModProg := rfl
  have hCore : concreteTypedWorld.progId = fCoreProg := rfl
  refine ⟨hB3, hNd0, hNd1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMod, hCore, hTxF, hSpF]
    exact hBurn400
  · rw [hMod, hCore, hTxF, hSpF]
    exact hOpW
  · rw [hMod, hCore, hTxF, hSpF, hNav3]
    exact hE2E
  · rw [hMod, hCore, hTxF, hSpF]
    exact hKindW
  · rw [hMod, hCore, hTxF, hSpF, hNav3]
    exact hPay800
  · rw [hMod, hCore, hTxF, hSpF]
    exact hB100
  · rw [hMod, hCore, hTxF, hSpF]
    exact hV3800

private theorem s3_exit_props {snap2 snap3 : Snapshot prTrack}
    (hTr : CompiledInsBufQueueTrace prTrack fRecA fBufPool prSnap1 [(prSnap1, snap2), (snap2, snap3)] snap3)
    (hSl3 : snap3.chain.slot = 5700) (hNav3 : snap3.nav = prNav 3800 1900)
    (hSp3 : txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs prRefChain3 fMetasW fSgW)
    (hTx3 : serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
      serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg)
    (hBnd3 : AgaveTxBounds prRefChain3 fMetasW fSgW fIxW → AgaveTxBounds snap3.chain fMetasW fSgW fIxW) :
    ∃ s1 sPost,
      let sW := serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg
      let vW := accPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW)
      acctMktStatus snap3.nav.market = STATUS_RESOLVED ∧
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi prChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler) = .ok () s1 ∧
      prSnap1.chain = commitTx prChain0 fMetasR fSgR s1 ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      splBalance sW (vW 5) = 100 ∧ splBalance sPost (vW 5) = 900 ∧
      (∃ destAcct, (commitTx snap3.chain fMetasW fSgW sPost).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 900)) ∧
      (∃ vaultAcct, (commitTx snap3.chain fMetasW fSgW sPost).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 3000)) := by
  obtain ⟨hB0, hReq, hLv, hPk, hIxR, hLenR, hOpR, hReq400, hDl2800, hCom⟩ := s1_req
  obtain ⟨hB3, hNd0, hNd1, hBurn400, hOpW, hE2E, hKindW, hPay800, hB100, hV3800⟩ :=
    s3_snap3_bundle hNav3 hSp3 hTx3
  have hMod : prTrack.moduleId = fModProg := rfl
  have hCore : concreteTypedWorld.progId = fCoreProg := rfl
  have hMat : (prChain0.slot +
      (serializeTxWithCpi prChain0 fMetasR fSgR fIxR prTrack.moduleId defaultCpiHandler).readU64
      (dPtr (accPtr ACC_MEM_LO (txAccSpecs prChain0 fMetasR fSgR) 0) + InsPoolOff.withdrawDelaySlots)).toNat ≤
      snap3.chain.slot.toNat := by
    rw [hMod, hDl2800, hSl3]
    decide
  have hBurnLe : ((serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW
      prTrack.moduleId concreteTypedWorld.progId).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8 + 1)).toNat ≤
      ((serializeTxWithCpi prChain0 fMetasR fSgR fIxR prTrack.moduleId defaultCpiHandler).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs prChain0 fMetasR fSgR) + 8 + 1)).toNat := by
    rw [hBurn400, hMod, hReq400]
    decide
  obtain ⟨s1, sPost, hDR, hCom1, _, _, hRes3, _, _, hDW, _, _, _, _, _, _, _, hSpl⟩ :=
    ins_post_resolve_delayed_exit_end_to_end (a := prSnap1) (b := snap3) (rInsKey := fRecA)
      (rBufKey := fBufPool) (ownerKey := fOwnerA)
      (ixSliceW := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW) + 8, 9⟩)
      hB0 hReq hLv hPk hIxR hLenR hOpR rfl rfl rfl rfl hCom prSnap1_good prSnap1_res hTr (hBnd3 hB3)
      (by decide) rfl rfl hNd0 hNd1 hMat hBurnLe hOpW (fun _ => hE2E) hKindW
  obtain ⟨payout, hPOut, _, hDest, _, _, hCmtD, hCmtV⟩ := hSpl (by
    rw [hPay800]
    decide)
  have hP800 : payout = 800 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOut.trans hPay800))
  subst hP800
  rw [hMod, hCore] at hDW hB100 hV3800 hDest hCmtD hCmtV
  obtain ⟨destAcct, hd1, hd2⟩ := hCmtD
  obtain ⟨vaultAcct, hv1, hv2⟩ := hCmtV
  exact ⟨s1, sPost, hRes3, hDR, hCom1, hDW, hB100, (hDest.trans (congrArg (· + 800) hB100)).trans (by decide),
    ⟨destAcct, hd1, fun hs => ((hd2 hs).trans (congrArg (· + 800) hB100)).trans (by decide)⟩,
    ⟨vaultAcct, hv1, fun hs => ((hv2 hs).trans (congrArg (· - 800) hV3800)).trans (by decide)⟩⟩

/-- **Concrete Post-Resolve Multi-User Witness (`ins_post_resolve_multi_user_witness`):**
    Starts on `prChain0` ALREADY `STATUS_RESOLVED`, executes LP A `RequestWithdraw(400)`, LP B
    `Withdraw(100)` (`totalShares`: `2000 -> 1900`, `insurance`: `4000 -> 3800`, zero `InsCrossTxSync`),
    advances clock `2900 -> 5700`, and executes LP A `Withdraw(400)` -> Core Op 9 -> SPL `TransferChecked(800)`
    with SPL credit `800 ≥ 400 * 800 / 400` and persistent `commitTx` readbacks (`900`, `3000`). -/
theorem ins_post_resolve_multi_user_witness :
    ∃ snap2 snap3 : Snapshot prTrack, ∃ s1 sPost,
      let sW := serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg
      let vW := accPtr ACC_MEM_LO (txAccSpecs snap3.chain fMetasW fSgW)
      acctMktStatus (prChain0.acctOrEmpty fMktKey) = STATUS_RESOLVED ∧
      acctMktStatus prSnap1.nav.market = STATUS_RESOLVED ∧ acctMktStatus snap3.nav.market = STATUS_RESOLVED ∧
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi prChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler) = .ok () s1 ∧
      prSnap1.chain = commitTx prChain0 fMetasR fSgR s1 ∧
      CompiledInsBufQueueTrace prTrack fRecA fBufPool prSnap1 [(prSnap1, snap2), (snap2, snap3)] snap3 ∧
      byteArrayReadU64 (prSnap1.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 2000 ∧
      byteArrayReadU64 (snap3.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 1900 ∧
      (Market.readBytes (snap3.chain.acctOrEmpty fMktKey).data).insurance = 3800 ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      splBalance sW (vW 5) = 100 ∧ splBalance sPost (vW 5) = 900 ∧ 400 * 800 / 400 ≤ 800 ∧
      (∃ destAcct, (commitTx snap3.chain fMetasW fSgW sPost).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 900)) ∧
      (∃ vaultAcct, (commitTx snap3.chain fMetasW fSgW sPost).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 3000)) := by
  obtain ⟨snap2, snap3, hTr, hSl3, hNav3, hSp3, hTx3, hBnd3, hSh0, hSh1, hIns3⟩ := lpB_trace
  obtain ⟨s1, sPost, hRes3, hDR, hCom1, hDW, hPreB, hPostB, hCmtD, hCmtV⟩ :=
    s3_exit_props hTr hSl3 hNav3 hSp3 hTx3 hBnd3
  exact ⟨snap2, snap3, s1, sPost, by decide +kernel, by decide +kernel, hRes3, hDR, hCom1, hTr, hSh0, hSh1, hIns3,
    hDW, hPreB, hPostB, by decide, hCmtD, hCmtV⟩

#print axioms ins_post_resolve_multi_user_witness
end Percolator.Verify.AbstractInsPostResolveWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveWitness."
