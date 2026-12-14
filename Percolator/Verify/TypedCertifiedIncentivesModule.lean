import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedIncClaimStory

/-!
Certified-ELF composition leaf for `Percolator.IncentivesModule` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `IncentivesModule.entrypoint` /
`IncentivesModule.dispatch` non-circular reachable claim liveness (`inc_reachable_claim_liveness`),
unknown-opcode rejection (`op ≥ 9`), and persistent `Chain` (`commitTx`) lifting.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedIncentivesModule

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimTrace
open Percolator.Verify.TypedIncClaimStory

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 38760

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "36c38222afeb5c38f306da7b2a212e22a8621beafdab2c2583535d5f9a721cbe"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    IncentivesModule.entrypoint input s = (0, post) ↔
      IncentivesModule.dispatch input s = .ok () post := by
  unfold IncentivesModule.entrypoint SolanaM.runEntry
  cases h : IncentivesModule.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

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
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold IncentivesModule.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF non-circular reachable claim liveness theorem for
`IncentivesModule.entrypoint` Op 3 (`handleClaimEpoch`): from pool birth and any compiled trace
across all 9 opcodes, any live unclaimed checkpoint with positive score at `slot ≥ claimOpenSlot`
succeeds on the exact strict-certified sBPF ELF binary (bound to its SHA-256 digest), minting
exact `score * cap / totalScore` and extending the trace. -/
theorem certified_incentivesModule_reachable_claim_liveness {env opts}
    (art : StrictElfArtifact env ``IncentivesModule.entrypoint opts)
    {lowerPriv : Input → Ptr → Prop} {cfg : IncPoolCfg}
    {chkKey ownerKey destTokKey : Pubkey} {c0 c : Chain} {x : Input}
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art IncentivesModule.dispatch lowerPriv x
      (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg))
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
    let s0 := serializeTx c metas [ownerKey] claimIx cfg.incProg
    let payout : UInt64 := UInt64.ofNat
      ((chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    ∃ sPost,
      IncentivesModule.entrypoint ACC_MEM_LO s0 = (0, sPost) ∧
      CertifiedMachineOutcome art x 0 sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      IncPoolTrace cfg c0 c' ∧
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = c' ∧
      payout.toNat = (chkRecord c chkKey).epochScore.toNat *
        (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ∧
      chkRecord c' chkKey = { chkRecord c chkKey with hasClaimed := 1 } ∧
      (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount c' destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat := by
  obtain ⟨sPost, _, hDisp, hTrace', hExec, hPayNat, hChk, _, hSup, hDst, _, _⟩ :=
    inc_reachable_claim_liveness hBirth hTrace hK hM hD hDist hSz hSlot hUncl hScPos hCapPos
      hSupFit hDstFit
  have hDisp' : IncentivesModule.dispatch x.ptr
      (serializeTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey]
        claimIx cfg.incProg) = .ok () sPost := by
    rwa [hPtr]
  exact ⟨sPost, entry_ok_iff.mpr hDisp, certified_elf_refines_dispatch_ok art obs hDisp',
    hTrace', hExec, hPayNat, hChk, hSup, hDst⟩

/-- Unknown opcodes (`op ≥ 9`) deterministically halt with `IErr.badOp` (`≠ 0`) on the certified
sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_incentivesModule_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``IncentivesModule.entrypoint opts)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 9 ≤ op.toNat) :
    CertifiedMachineOutcome art x IErr.badOp s ∧ IErr.badOp ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 9 → op ≠ k := fun k hk heq => by
    subst heq
    omega
  have hErr : IncentivesModule.dispatch x.ptr s = .err IErr.badOp s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
      hNe 8 (by decide), SolanaM.fail]
  have hNorm : (if IErr.badOp == 0 then Err.customBase else IErr.badOp) = IErr.badOp := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `IncentivesModule.dispatch` transaction. -/
theorem certified_incentivesModule_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``IncentivesModule.entrypoint opts)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art IncentivesModule.dispatch lowerPriv x
      (serializeTxWithCpi c metas signers ix progId cpi))
    (hOk : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.sha256Hex = toHex art.elfSha256 ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpi c progId IncentivesModule.dispatch metas signers ix cpi ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedIncentivesModule

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
