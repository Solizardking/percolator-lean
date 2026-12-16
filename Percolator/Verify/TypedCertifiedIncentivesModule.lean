import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractIncClaimStory

/-!
Certified-ELF composition leaf for `Percolator.IncentivesModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `IncentivesModule.entrypoint` /
`IncentivesModule.dispatch` reachable claim liveness (`inc_reachable_claim_liveness`),
unknown-opcode rejection, and `Chain` commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIncentivesModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimTrace Percolator.Verify.AbstractIncClaimStory
def expectedElfSize : Nat := 38760
def expectedSha256Hex : String :=
  "36c38222afeb5c38f306da7b2a212e22a8621beafdab2c2583535d5f9a721cbe"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    IncentivesModule.entrypoint input s = (0, post) ↔
      IncentivesModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    IncentivesModule.dispatch input s =
      (if op == 0 then handleInitWithGenesisTargets input
       else if op == 1 then handleInitEpochPool input
       else if op == 2 then handleSubmitReceipt input
       else if op == 3 then handleClaimEpoch input
       else if op == 4 then handleApplyGovProposal input
       else if op == 5 then handleAllocRecord input
       else if op == 6 then handleCloseReceiptCheckpoint input
       else if op == 7 then handleCloseAppliedProposal input
       else if op == 8 then handleVetoPendingActivation input
       else SolanaM.fail IErr.badOp) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold IncentivesModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF non-circular reachable claim liveness theorem (Op 3). -/
theorem certified_incentivesModule_reachable_claim_liveness
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {cfg : IncPoolCfg}
    {chkKey ownerKey destTokKey : Pubkey} {c0 c : Chain} {initSp : UInt64} {x : Input}
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x
      (serializeTxSp c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg initSp))
    (hSp : StackSpAccAgreement IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg)
      (serializeTxSp c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg initSp))
    (hFit : ∀ sPost,
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
          claimIx cfg.incProg) = .ok () sPost →
      CommitSlotsInAccMem c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost)
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c)
    (hK : IncChkLive cfg chkKey ownerKey c) (hM : IncMintLive cfg c)
    (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64) :
    let metas := claimMetas cfg chkKey ownerKey destTokKey
    let payout : UInt64 := UInt64.ofNat
      ((chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec art x a z ∧
      let cZ := commitTx c metas [ownerKey] (machineSvmState z)
      IncPoolTrace cfg c0 cZ ∧
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = cZ ∧
      payout.toNat = (chkRecord c chkKey).epochScore.toNat *
        (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ∧
      chkRecord cZ chkKey = { chkRecord c chkKey with hasClaimed := 1 } ∧
      poolRecord cZ cfg.poolKey =
        { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } ∧
      (splMintSupply cZ cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount cZ destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat ∧
      IncMintLive cfg cZ ∧
      (∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey →
        cZ.accts k = c.accts k) := by
  obtain ⟨sPost, _, hDisp, hTrace', hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩ :=
    inc_reachable_claim_liveness hBirth hTrace hK hM hD hDist hSz hSlot hUncl hScPos hCapPos
      hSupFit hDstFit
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hDisp
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (hPtr ▸ hDispSp)
  have hCommit := (hMemZ.trans hAccSp).commitTx_eq (hFit sPost hDisp)
  refine ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩, ?_⟩
  rw [hCommit]
  exact ⟨hTrace', hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩

/-- Full replay-certificate reachable claim liveness theorem directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_incentivesModule_full_cursor_replay_claim_liveness
    (cert : FullCursorReplayCertificate)
    (hSzC : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      IncentivesModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c0 c : Chain} {x : Input}
    (hIn : CursorRuntimeInput cert x
      (serializeTxSp c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hSp : StackSpAccAgreement IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg)
      (serializeTxSp c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg sbpfInitStackSp))
    (hFit : ∀ sPost,
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
          claimIx cfg.incProg) = .ok () sPost →
      CommitSlotsInAccMem c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost)
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c)
    (hK : IncChkLive cfg chkKey ownerKey c) (hM : IncMintLive cfg c)
    (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64) :
    let metas := claimMetas cfg chkKey ownerKey destTokKey
    let payout : UInt64 := UInt64.ofNat
      ((chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      let cZ := commitTx c metas [ownerKey] (machineSvmState z)
      IncPoolTrace cfg c0 cZ ∧
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = cZ ∧
      payout.toNat = (chkRecord c chkKey).epochScore.toNat *
        (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ∧
      chkRecord cZ chkKey = { chkRecord c chkKey with hasClaimed := 1 } ∧
      poolRecord cZ cfg.poolKey =
        { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } ∧
      (splMintSupply cZ cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount cZ destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat ∧
      IncMintLive cfg cZ ∧
      (∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey →
        cZ.accts k = c.accts k) := by
  obtain ⟨sPost, _, hDisp, hTrace', hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩ :=
    inc_reachable_claim_liveness hBirth hTrace hK hM hD hDist hSz hSlot hUncl hScPos hCapPos
      hSupFit hDstFit
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hDisp
  have hRun : SolanaM.runEntry (IncentivesModule.dispatch x.ptr)
      (serializeTxSp c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg sbpfInitStackSp) = (0, sPostSp) := by
    rw [hIn.contract.ptrEq]
    exact runEntry_ok_iff.mpr hDispSp
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    checkedCursor_halts_of_spec cert cfg.incProg IncentivesModule.dispatch hSource hIn hSrc hRun
  have hCommit := (hMemZ.trans hAccSp).commitTx_eq (hFit sPost hDisp)
  refine ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩,
    hSzE.trans hSzC, hSha.trans hHex, ?_⟩
  rw [hCommit]
  exact ⟨hTrace', hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩

/-- Unknown opcodes (`op ≥ 9`) halt with `IErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_incentivesModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 9 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x IErr.badOp s ∧ IErr.badOp ≠ 0 := by
  have hErr : IncentivesModule.dispatch x.ptr s = .err IErr.badOp s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      op_ne_of_lt_le hGe (k := 6) (by decide), op_ne_of_lt_le hGe (k := 7) (by decide),
      op_ne_of_lt_le hGe (k := 8) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `IncentivesModule.dispatch` transaction. -/
theorem certified_incentivesModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId IncentivesModule.dispatch metas signers ix cpi
      initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedIncentivesModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
