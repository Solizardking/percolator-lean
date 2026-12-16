import Percolator.Verify.AbstractInsPostResolveWitnessPre
import Percolator.Verify.AbstractInsDelayedWithdrawTx
import LeanSVM.Verify.Hygiene

/-!
# Post-Resolve Multi-User Delay Step: LP B Op 2 Withdraw + Tick (Issue #174)

Executes compiled LP B `InsuranceModule.dispatch` Op 2 (`Withdraw(100)`) -> Core Op 9 -> SPL
`TransferChecked(200)` on `prChain1` (`STATUS_RESOLVED`, `totalShares`: `2000 -> 1900`, `insurance`:
`4000 -> 3800`, zero `InsCrossTxSync`), advances clock `2900 -> 5700`, and exports `lpB_trace`.  The withdraw is
one `AbstractLinkedCpiTx.LinkedCpiTx` built by `AbstractInsDelayedWithdrawTx.withdraw_linkedCpiTx` (`s2_commit`).
-/

set_option autoImplicit false
namespace Percolator.Verify.AbstractInsPostResolveWitnessSteps
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedCorePoolNavComplete
  Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.AbstractInsQueueNiSteps
  Percolator.Verify.AbstractInsQueueNiOpp Percolator.Verify.AbstractInsQueueNiTrace
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.AbstractInsDelayedBridge
  Percolator.Verify.AbstractInsDelayedFixture Percolator.Verify.AbstractInsDelayedBytes
  Percolator.Verify.AbstractInsDelayedWithdrawTx Percolator.Verify.AbstractCpiWitnessKit
  Percolator.Verify.AbstractInsResolvedExitFixture Percolator.Verify.AbstractInsResolvedExitDep
  Percolator.Verify.AbstractInsResolvedExitSteps Percolator.Verify.AbstractInsPostResolveWitnessHyps
  Percolator.Verify.AbstractInsPostResolveWitnessHyps Percolator.Verify.AbstractInsPostResolveWitnessPre

private def prSpecsB : List SerializedAccSpec := [mkSpec fInsPool fModProg false true false 168,
  mkSpec fRecB fModProg false true false 136, mkSpec fOwnerB systemProgId true false false 0,
  mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
  mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false true 0,
  mkSpec fCoreProg systemProgId false false true 0]
private def prRecB1 : List BufPiece := rRecPieces fInsPool fOwnerB 400 0 0 0 0 0 0 400
private def prTailB : List PrDp := [mkDp [] fOwnerB systemProgId true false false 0,
  mkDp (rDexPieces 4000 0 4000) fDexKey fCoreProg false true false 136,
  mkDp (prMktP 4000) fMktKey fCoreProg false true false 464,
  mkDp (rTokPieces fOwnerB 5000) fSrcB splTokenProgId false true false 165,
  mkDp rMintPieces fMintKey splTokenProgId false false false 82,
  mkDp (rTokPieces fVaultKey 4000) fVaultKey splTokenProgId false true false 165,
  mkDp [] splTokenProgId systemProgId false false true 0, mkDp [] fCoreProg systemProgId false false true 0]
private def prDpB : List PrDp := mkDp (rPoolPieces 0 1 2000) fInsPool fModProg false true false 168 ::
  mkDp prRecB0 fRecB fModProg false true false 136 :: prTailB
/-- The ten caller slots at the linked syscall: shares burnt, the Core accounts still untouched. -/
private def prPostPre : List PrDp := mkDp (rPoolPieces 0 1 1900) fInsPool fModProg false true false 168 ::
  mkDp prRecB1 fRecB fModProg false true false 136 :: prTailB
/-- `prChain1` after LP B's `Withdraw(100)`: `200` paid out of insurance to LP B's token account. -/
private def prChain2 : Chain := rChainOf 2900 (rDexPieces 3800 0 3800) (prMktP 3800) (rPoolPieces 0 1 1900)
  prRecAReq prRecB1 (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5200) (rTokPieces fVaultKey 3800)
  rPflWClrPieces rPflLLiqPieces
private def s2Fast :=
  fastSerializeLinkedInsTx prChain1 prSpecsB prDpB 10 (totalAccsBytes prSpecsB) fIxB fModProg fCoreProg
private theorem s2_specs : txAccSpecs prChain1 fMetasB fSgB = prSpecsB := by decide +kernel
private theorem s2_fast : serializeLinkedInsTx prChain1 fMetasB fSgB fIxB fModProg fCoreProg = s2Fast := by
  have hZL : (fMetasB.zip prSpecsB).length = 10 := rfl
  have hDL : prDpB.length = 10 := rfl
  refine fastSerializeMem_eq_serializeLinkedInsTx _ _ _ _ _ _ prSpecsB prDpB 10 (totalAccsBytes prSpecsB)
    s2_specs (by decide) (fun j _ _ => ?_) (by decide) rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩
private theorem pr_bndB : AgaveTxBounds prChain1 fMetasB fSgB fIxB :=
  mkBnd (by decide) (by decide +kernel) (by decide +kernel)
private theorem s2_valid : ValidSerializedInput s2Fast ACC_MEM_LO prSpecsB 9 :=
  s2_specs ▸ valid_of_memEq pr_bndB rfl (show s2Fast.mem = (serializeLinkedInsTx prChain1 fMetasB fSgB fIxB fModProg
    fCoreProg).mem from congrArg SvmState.mem s2_fast.symm)

/-! ### The linked Core `WithdrawInsurance(200)` callee and the caller prefix, as kernel-evaluated closed terms -/

private def cIx : ByteArray := ByteArray.mk #[IxOp.withdrawInsurance] ++ WitnessAuto.wWord 200
private def cSpecs : List SerializedAccSpec := [mkSpec fDexKey fCoreProg false true false 136,
  mkSpec fMktKey fCoreProg false true false 464, mkSpec fInsPool fModProg true false false 168,
  mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false true 0]
private def cDp : List PrDp := [(rDexPieces 4000 0 4000, 136, cSpecs[0]), (prMktP 4000, 464, cSpecs[1]),
  (rPoolPieces 0 1 1900, 168, cSpecs[2]), (rTokPieces fOwnerB 5000, 165, cSpecs[3]), (rMintPieces, 82, cSpecs[4]),
  (rTokPieces fVaultKey 4000, 165, cSpecs[5]), ([], 0, cSpecs[6])]
private def cPost : List PrDp := [(rDexPieces 3800 0 3800, 136, cSpecs[0]), (prMktP 3800, 464, cSpecs[1]),
  (rPoolPieces 0 1 1900, 168, cSpecs[2]), (rTokPieces fOwnerB 5200, 165, cSpecs[3]), (rMintPieces, 82, cSpecs[4]),
  (rTokPieces fVaultKey 3800, 165, cSpecs[5]), ([], 0, cSpecs[6])]
private def cS : SvmState := calleeFast fCoreProg cSpecs cDp cIx defaultCpiHandler 0
private def cU : SvmState := stepPost (Core.dispatch ACC_MEM_LO cS)
private theorem c_ok : Core.dispatch ACC_MEM_LO cS = .ok () cU := of_stepOkVal (by decide +kernel)
private theorem c_chk : cpiDirectDiffValid (cU.cpiBaselineMem.getD cS.mem) cU.mem (pubkeyToBytes fCoreProg)
    (cpiBaselineSlotsOf cSpecs) && regionsOk cU.mem (slotRegions cSpecs cPost) = true := by decide +kernel
private def s2Buf : Ptr := STACK_MEM_HI - 832
private def s2Pre : SvmState := stepPost (withdrawPre s2Fast)
private theorem s2_pre_ok :
    withdrawPre s2Fast = .ok [s2Buf, s2Buf + 152, s2Buf + 640, 100, 200, 1900, 4000] s2Pre :=
  of_stepOkVal (by decide +kernel)
private theorem s2_burn : stepOkPred (withdrawBurn s2Fast) (fun r _ => decide (r.2.2.2.2.2.2.2.1 > 0)) = true := by
  decide +kernel
private theorem s2_alloc : s2Pre.txDataAllocated = 0 := by decide +kernel
private def s2Regions : List MemRegion := [snapRegion s2Pre.mem s2Buf 736] ++ slotRegions prSpecsB prPostPre
private theorem s2_slots : regionsOk s2Pre.mem (slotRegions prSpecsB prPostPre) = true := by decide +kernel
private theorem s2_reg : regionsOk s2Pre.mem s2Regions = true :=
  regionsOk_append (regionsOk_snap s2Pre.mem s2Buf 736) s2_slots
private abbrev s2N : SvmState := over s2Pre s2Regions
private abbrev cUN : SvmState := over cU (slotRegions cSpecs cPost)
private theorem s2_checks : cpiMarshalChecks fCoreProg s2N s2Buf (s2Buf + 152) 7 (s2Buf + 640) 1 cSpecs cDp cIx &&
    cpiWritebackChecks s2N cUN (cpiInv s2N s2Buf (s2Buf + 152) 7 (s2Buf + 640) 1) cSpecs &&
    commitCheck prChain1 fMetasB fSgB (cpiPostMem s2N cUN (cpiInv s2N s2Buf (s2Buf + 152) 7 (s2Buf + 640) 1) cSpecs)
      prChain2 [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true := by decide +kernel
private theorem s2_bundle : CpiStepBundle fCoreProg Core.dispatch defaultCpiHandler s2Pre cU s2Buf (s2Buf + 152) 7
    (s2Buf + 640) 1 cSpecs cDp cIx :=
  have hC := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp s2_checks).1
  have hU := (Bool.and_eq_true _ _).mp c_chk
  ⟨by cpi_kernel_rfl, over_eq s2_reg ▸ hC.1, s2_alloc ▸ c_ok, s2_alloc ▸ hU.1, over_eq hU.2 ▸ over_eq s2_reg ▸ hC.2⟩
/-- LP B's `Withdraw(100)` as one `LinkedCpiTx`: the dispatch succeeds and commits `prChain1` to `prChain2`. -/
private theorem s2_commit : ∃ postB, InsuranceModule.dispatch ACC_MEM_LO s2Fast = .ok () postB ∧
    commitTx prChain1 fMetasB fSgB postB = prChain2 := by
  obtain ⟨rMid, sMid, hBurn, hPos⟩ := of_stepOkPred s2_burn
  have hChk : commitCheck prChain1 fMetasB fSgB (cpiPostMem s2Pre cU (cpiInv s2Pre s2Buf (s2Buf + 152) 7 (s2Buf + 640)
      1) cSpecs) prChain2 [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true :=
    over_eq ((Bool.and_eq_true _ _).mp c_chk).2 ▸ over_eq s2_reg ▸ ((Bool.and_eq_true _ _).mp s2_checks).2
  exact (withdraw_linkedCpiTx (valid_dispatch_eq_withdrawK0 s2_valid (by decide) (by decide) (by decide +kernel))
    hBurn (of_decide_eq_true hPos) s2_pre_ok s2_bundle).commit hChk
    (fun k hw => rChainOf_ro hw (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel))
      (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inr (by decide +kernel)) (Or.inl rfl)
      (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inl rfl))
private theorem prChain2_ref : ([fInsPool, fDexKey, fMktKey, fVaultKey].all fun k =>
    optAcctEqb (prChain2.accts k) (prRefChain3.accts k)) = true := by decide +kernel

theorem lpB_trace :
    ∃ snap2 snap3 : Snapshot prTrack,
      CompiledInsBufQueueTrace prTrack fRecA fBufPool prSnap1 [(prSnap1, snap2), (snap2, snap3)] snap3 ∧
      snap3.chain.slot = 5700 ∧ snap3.nav = prNav 3800 1900 ∧
      txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs prRefChain3 fMetasW fSgW ∧
      serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
        serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg ∧
      (AgaveTxBounds prRefChain3 fMetasW fSgW fIxW → AgaveTxBounds snap3.chain fMetasW fSgW fIxW) ∧
      byteArrayReadU64 (prSnap1.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 2000 ∧
      byteArrayReadU64 (snap3.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 1900 ∧
      (Market.readBytes (snap3.chain.acctOrEmpty fMktKey).data).insurance = 3800 := by
  obtain ⟨postB, hDispB, hCom⟩ := s2_commit
  let c2 := commitTx prChain1 fMetasB fSgB postB
  have hRef : ∀ k ∈ [fInsPool, fDexKey, fMktKey, fVaultKey], c2.accts k = prRefChain3.accts k := fun k hk =>
    (congrArg (·.accts k) hCom).trans (optAcctEqb_eq (List.all_eq_true.mp prChain2_ref k hk))
  have hS0 := hRef fInsPool (.head _)
  have hS3 := hRef fDexKey (.tail _ (.head _))
  have hS4 := hRef fMktKey (.tail _ (.tail _ (.head _)))
  have hS7 := hRef fVaultKey (.tail _ (.tail _ (.tail _ (.head _))))
  let c3 := { c2 with slot := 5700 }
  have hBufEq : c2.accts fBufPool = some (mkAcct fBufPool fModProg 10000000 (baOfPieces (rPoolPieces 1 254 2000))) :=
    (commitTx_readOnly_eq prChain1 fMetasB fSgB postB (by decide +kernel)).trans (optAcctEqb_eq (by decide +kernel))
  have hS4' : c2.accts fMktKey = some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP 3800))) :=
    hS4.trans (optAcctEqb_eq (by decide +kernel))
  have hS0' : c2.accts fInsPool =
      some (mkAcct fInsPool fModProg 10000000 (baOfPieces (rPoolPieces 0 1 1900))) :=
    hS0.trans (optAcctEqb_eq (by decide +kernel))
  let snap2 : Snapshot prTrack := ⟨c2, prNav 3800 1900, pr_bound hS4' hS0' hBufEq (Or.inr rfl) (Or.inr rfl)⟩
  let snap3 : Snapshot prTrack := ⟨c3, prNav 3800 1900, pr_bound (c := c3) hS4' hS0' hBufEq (Or.inr rfl) (Or.inr rfl)⟩
  have hAgreeW := serializeTx_agree_eq (c1 := c3) (c2 := prRefChain3) (metas := fMetasW) (sg := fSgW)
      (ix := fIxW) (progId := fModProg) (fun m hm => by
    have hM := List.all_eq_true.mp (by decide +kernel : (fMetasW.all fun m =>
      decide (m.key = fInsPool ∨ m.key = fDexKey ∨ m.key = fMktKey ∨ m.key = fVaultKey) ||
      (!metaIsWritable fMetasB m.key && optAcctEqb (prChain1.accts m.key) (prRefChain3.accts m.key))) = true) m hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hM
    rcases hM with (hk | hk | hk | hk) | ⟨hRO, hEq⟩
    · exact hk ▸ hS0
    · exact hk ▸ hS3
    · exact hk ▸ hS4
    · exact hk ▸ hS7
    · exact (commitTx_readOnly_eq prChain1 fMetasB fSgB postB hRO).trans (optAcctEqb_eq hEq)) rfl rfl rfl rfl rfl rfl
  have hDispCore : InsuranceModule.dispatch ACC_MEM_LO
      (TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx concreteTypedWorld.progId prSnap1.chain
        fMetasB fSgB fIxB prTrack.moduleId fAuthCpi) = .ok () postB :=
    (congrArg (InsuranceModule.dispatch ACC_MEM_LO) s2_fast).trans hDispB
  let hExec : LinkedInsWithdrawExec prTrack prSnap1 snap2 := ⟨fMetasB, fSgB, fIxB, fAuthCpi, postB,
    ⟨by decide, by decide, by decide, by decide,
      by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
         decide +kernel,
      show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide,
      by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
         decide +kernel,
      show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun b => ⟨b, rfl⟩⟩,
    prChain1_inv, by decide +kernel, pr_bndB, rfl, by decide, by decide, rfl, fun p hp => by
      cases Option.some.inj (hp.symm.trans (optAcctEqb_eq (by decide +kernel) :
        prSnap1.chain.accts prTrack.insPool = some (wAcct fInsPool fModProg (baOfPieces (rPoolPieces 0 1 2000)))))
      decide +kernel,
    hDispCore, rfl⟩
  have hProtStep : BothProtRO fMetasB fRecA fBufPool := fun m hm hw => by
    have hM := List.all_eq_true.mp (by decide +kernel :
      fMetasB.all (fun x => !x.isWritable || ((x.key != fRecA) && (x.key != fBufPool))) = true) m hm
    simp only [hw, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hM
    exact hM
  refine ⟨snap2, snap3, .snoc (.snoc (.refl _) (.insLiquidityLinked hExec ⟨rfl, rfl, rfl⟩ hProtStep))
    (.slotTick (show (2900 : UInt64) ≤ 5700 by decide) rfl ⟨rfl, rfl, rfl⟩), rfl, rfl,
    hAgreeW.1, hAgreeW.2.2.2.2 fCoreProg, hAgreeW.2.2.1, by decide +kernel, ?_, ?_⟩
  · change byteArrayReadU64 (c2.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 1900
    rw [Chain.acctOrEmpty, hS0]
    decide +kernel
  · change (Market.readBytes (c2.acctOrEmpty fMktKey).data).insurance = 3800
    rw [Chain.acctOrEmpty, hS4]
    decide +kernel

end Percolator.Verify.AbstractInsPostResolveWitnessSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveWitnessSteps."
