import Percolator.Verify.AbstractBufDelayedReq
import Percolator.Verify.AbstractBufDelayedWithdrawTx
import LeanSVM.Verify.Hygiene
/-! # Buffer Delayed Exit: LP B's Linked `Withdraw(100)` and the 2,800-Slot Tick (Issues #167, #171)

LP B's Op 2 on `fBufPool` (`kind = 1`) -> Core Op 25 (`withdrawBuffer`) -> SPL `TransferChecked(200)` is one
`AbstractLinkedCpiTx.LinkedCpiTx` built by `AbstractBufDelayedWithdrawTx.withdrawK_linkedCpiTx`: the caller prefix
and the Core callee run in the kernel on piece-backed fast states and `commitCheck` identifies the committed chain
with the closed `bChain2`.  The post-prefix slot contents are read back by the kernel (`qPre_slots`), not framed.
`bLpB_tick_trace` is the resulting 2-step `CompiledInsBufQueueTrace`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractBufDelayedStepB
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule AccountView TypedModuleMathAndIns TypedChainComposition
open TypedCorePoolNavComplete TypedCorePoolHistoryProjection TypedWithdrawQueueNiAgave AbstractInsQueueNiOpp
open AbstractInsQueueNiTrace AbstractAuthenticModuleExec AbstractInsDelayedBridge AbstractInsDelayedFixture
open AbstractCpiWitnessKit AbstractBufDelayedFixture AbstractBufDelayedReq AbstractBufDelayedWithdrawTx
open AbstractInsDelayedStepsA (acctEqB_eq)
open AbstractInsDelayedExitStepBCore (mkSpec bMintP bTokP validInputChk valid_of_chk)
private def qIxCore : ByteArray := ByteArray.mk #[IxOp.withdrawBuffer] ++ WitnessAuto.wWord 200
private def qcSpecs : List SerializedAccSpec := [mkSpec fDexKey fCoreProg false true false 136,
  mkSpec fMktKey fCoreProg false true false 464, mkSpec fBufPool fModProg true false false 168,
  mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false false 0]
private def qcDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(qDexP 6000 4000, 136, qcSpecs[0]),
  (qMktP 4000, 464, qcSpecs[1]), (qPoolP 1900, 168, qcSpecs[2]), (bTokP fOwnerB 5000, 165, qcSpecs[3]),
  (bMintP, 82, qcSpecs[4]), (bTokP fVaultKey 10000, 165, qcSpecs[5]), ([], 0, qcSpecs[6])]
private def qcPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(qDexP 5800 3800, 136, qcSpecs[0]),
  (qMktP 3800, 464, qcSpecs[1]), (qPoolP 1900, 168, qcSpecs[2]), (bTokP fOwnerB 5200, 165, qcSpecs[3]),
  (bMintP, 82, qcSpecs[4]), (bTokP fVaultKey 9800, 165, qcSpecs[5]), ([], 0, qcSpecs[6])]
private def qCs : SvmState := calleeFast fCoreProg qcSpecs qcDpairs qIxCore defaultCpiHandler 0
private def qU : SvmState := stepPost (Core.dispatch ACC_MEM_LO qCs)
private theorem qCore_ok : Core.dispatch ACC_MEM_LO qCs = .ok () qU := of_stepOkVal (by decide +kernel)
private theorem qCore_checks : cpiDirectDiffValid (qU.cpiBaselineMem.getD qCs.mem) qU.mem (pubkeyToBytes fCoreProg)
    (cpiBaselineSlotsOf qcSpecs) = true ∧ regionsOk qU.mem (slotRegions qcSpecs qcPostDpairs) = true := by
  decide +kernel
private def qSpecs : List SerializedAccSpec := [mkSpec fBufPool fModProg false true false 168, mkSpec fRecB fModProg
  false true false 136, mkSpec fOwnerB systemProgId true false false 0, mkSpec fDexKey fCoreProg false true false 136,
  mkSpec fMktKey fCoreProg false true false 464, mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey
  splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId
  systemProgId false false false 0, mkSpec fCoreProg systemProgId false false false 0]
private def qTail : List (List BufPiece × Nat × SerializedAccSpec) := [([], 0, qSpecs[2]), (qDexP 6000 4000, 136,
  qSpecs[3]), (qMktP 4000, 464, qSpecs[4]), (bTokP fOwnerB 5000, 165, qSpecs[5]), (bMintP, 82, qSpecs[6]), (bTokP
  fVaultKey 10000, 165, qSpecs[7]), ([], 0, qSpecs[8]), ([], 0, qSpecs[9])]
private def qDpairs :=
  (qPoolP 2000, 168, qSpecs[0]) :: (qRecP fOwnerB 500 100 2900 100 200 500, 136, qSpecs[1]) :: qTail
private def qPostPre := (qPoolP 1900, 168, qSpecs[0]) :: (qRecP fOwnerB 400 0 0 0 0 400, 136, qSpecs[1]) :: qTail
private def qFast : SvmState := fastSerializeLinkedTx bChain1 qSpecs qDpairs 10 (totalAccsBytes qSpecs) bIxB fModProg
  fCoreProg Core.dispatch defaultCpiHandler
private theorem qFast_eq : serializeLinkedInsTx bChain1 bMetasB bSgB bIxB fModProg fCoreProg = qFast := by
  have hSp : txAccSpecs bChain1 bMetasB bSgB = qSpecs := by decide +kernel
  have hD : (List.finRange 10).all (fun j => (bChain1.acctOrEmpty bMetasB[j.val].key).data.data == (baOfPieces
    qDpairs[j.val].1).data) = true := by decide +kernel
  refine serializeLinkedTx_eq_fast bChain1 bMetasB bSgB bIxB fModProg fCoreProg Core.dispatch defaultCpiHandler
    qSpecs qDpairs 10 (totalAccsBytes qSpecs) hSp (by decide) ?_ (by decide) rfl
  intro j _ hj'
  have hB := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp hD ⟨j, hj'⟩ (List.mem_finRange _)))
  match j, hj' with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ => exact ⟨hB, rfl, rfl⟩
private def qBuf : Ptr := STACK_MEM_HI - 832
private def qPre : SvmState := stepPost (withdrawPreK 1 qFast)
private abbrev qV (k : Nat) : Ptr := accPtr ACC_MEM_LO qSpecs k
private def qRegions : List MemRegion := [snapRegion qPre.mem qBuf 736] ++ slotRegions qSpecs qPostPre
private theorem q_pre_ok :
    withdrawPreK 1 qFast = .ok [qBuf, qBuf + 152, qBuf + 640, 100, 200, 1900, 4000] qPre :=
  of_stepOkVal (by decide +kernel)
private theorem q_pre_alloc : qPre.txDataAllocated = 0 := by decide +kernel
private theorem q_pre_handler : qPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch
    defaultCpiHandler := by cpi_kernel_rfl
private theorem qFast_valid : ValidSerializedInput qFast ACC_MEM_LO qSpecs 9 :=
  valid_of_chk (by decide) (by decide) (by decide +kernel)
private theorem qPre_slots : regionsOk qPre.mem (slotRegions qSpecs qPostPre) = true := by decide +kernel
private theorem qPre_reg : regionsOk qPre.mem qRegions = true :=
  regionsOk_append (regionsOk_snap qPre.mem qBuf 736) qPre_slots
private abbrev qPreN : SvmState := over qPre qRegions
private abbrev qUN : SvmState := over qU (slotRegions qcSpecs qcPostDpairs)
private theorem q_checks : cpiMarshalChecks fCoreProg qPreN qBuf (qBuf + 152) 7 (qBuf + 640) 1 qcSpecs qcDpairs
    qIxCore = true ∧ cpiWritebackChecks qPreN qUN (cpiInv qPreN qBuf (qBuf + 152) 7 (qBuf + 640) 1) qcSpecs = true ∧
    commitCheck bChain1 bMetasB bSgB (cpiPostMem qPreN qUN (cpiInv qPreN qBuf (qBuf + 152) 7 (qBuf + 640) 1)
      qcSpecs) bChain2 [fBufPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true := by decide +kernel
private theorem q_bundle : CpiStepBundle fCoreProg Core.dispatch defaultCpiHandler qPre qU qBuf (qBuf + 152) 7
    (qBuf + 640) 1 qcSpecs qcDpairs qIxCore :=
  ⟨q_pre_handler, over_eq qPre_reg ▸ q_checks.1, q_pre_alloc ▸ qCore_ok, q_pre_alloc ▸ qCore_checks.1,
    over_eq qCore_checks.2 ▸ over_eq qPre_reg ▸ q_checks.2.1⟩
private theorem lpB_commit : ∃ postB, InsuranceModule.dispatch ACC_MEM_LO qFast = .ok () postB ∧
    commitTx bChain1 bMetasB bSgB postB = bChain2 := by
  have hComChk : commitCheck bChain1 bMetasB bSgB (cpiPostMem qPre qU (cpiInv qPre qBuf (qBuf + 152) 7 (qBuf + 640)
      1) qcSpecs) bChain2 [fBufPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey] = true :=
    over_eq qCore_checks.2 ▸ over_eq qPre_reg ▸ q_checks.2.2
  exact (withdrawK_linkedCpiTx (valid_dispatch_eq_withdrawK qFast_valid (by decide) (by decide) (by decide +kernel))
    q_pre_ok (by decide) q_bundle).commit hComChk (fun k hw =>
      let z {t : Pubkey} (h : k = t) := Bool.noConfusion (h ▸ hw)
      bAccts_eq_except_lpB k z z z z z z)
/-- Concrete 2-step delay trace after Bob's `RequestWithdraw(400)`: LP B's linked `Withdraw(100)` commits `bSnap1`
    to the closed `bSnap2` with no buffer charge, then the clock ticks `2900 -> 5700` to `bSnap3`. -/
theorem bLpB_tick_trace : CompiledInsBufQueueTrace fTrack bProtInsRec fRecA bSnap1
    [(bSnap1, bSnap2), (bSnap2, bSnap3)] bSnap3 := by
  obtain ⟨postB, hDispB, hCom⟩ := lpB_commit
  have hStEq : TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx concreteTypedWorld.progId bSnap1.chain bMetasB
      bSgB bIxB fTrack.moduleId fAuthCpi = qFast := qFast_eq
  let hExec : LinkedBufWithdrawExec fTrack bSnap1 bSnap2 := {
    metas := bMetasB, sg := bSgB, ix := bIxB, hCpi := fAuthCpi, post := postB, env := bEnv, hInv := bChain1_inv,
    hDex := by decide +kernel, bounds := bBoundsB0, authentic := rfl, hLen := by decide, hOp := by decide +kernel,
    hPool0 := rfl, hRetain := fun _ hp => Option.some.inj (hp.symm.trans (acctEqB_eq (by decide +kernel) :
      bChain1.accts fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 2000)))) ▸ by decide +kernel,
    hDisp := hStEq.symm ▸ hDispB, commit := hCom.symm, hChg := rfl }
  exact .snoc (.snoc (.refl _) (.bufLiquidityLinked hExec bBothProtRO_B))
    (.slotTick (show (2900 : UInt64) ≤ 5700 by decide) rfl ⟨rfl, rfl, rfl⟩)
end Percolator.Verify.AbstractBufDelayedStepB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedStepB."
