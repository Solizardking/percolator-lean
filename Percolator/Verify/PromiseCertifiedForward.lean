/-
  Percolator.Verify.PromiseCertifiedForward
  Forward certified-ELF headlines for all 12 certified targets (#200 item 15, S16).

  PROVED here: `routes_dispatch_ok` (every listed handler success is a `dispatch` success: 80 opcode rows
  over 11 dispatching programs plus `EvilMatcher.handleEvil`), and seven lifts of a HANDLER success to the
  checked sBPF ELF: the machine halts with return code `0`, never traps, is deterministic, and
  * agrees with the handler post-state on account memory (`AccMemEq`) and host observation
    (`certified_handler_forward`, `certified_handler_forward_direct`),
  * commits exactly the handler post-state (`certified_handler_forward_commit`, `..._canonical_commit`,
    `..._replay_commit`, and for the direct ABI `..._direct_commit`, `..._direct_replay_commit`).
  Each headline is generic in the target `t`. Its obligations are meant for the ABI the target is certified
  under (`CertifiedTarget.abiMode`): cursor-scratch for the 11 production targets, direct for `EvilMatcher`.
  Every headline starts from a handler SUCCESS: no forward existence (`*_exists`) theorem is restored here.
  "Same post-state" always means `AccMemEq` and the `commitTx` image, never equality of `SvmState`.

  ASSUMED (hypotheses of each statement, NOT constructed anywhere in this repository): the `CheckedArtifact`
  of the pinned size and digest (or a replay certificate with `SourceCorrespondenceOn`), the
  per-input runtime obligations, `CommitSlotsInAccMem`, and for the canonical-stack lift
  `StackSpAccAgreement`. Obligations are taken on the `serializeTxWithCpiSp` state rather than
  `serializeTxWithCpi` (unsatisfiable for helper-calling witnesses: `helperCall_serializeTxWithCpi_unsatisfiable`).
-/
import Percolator.Verify.TypedCertifiedIndex

set_option autoImplicit false
namespace Percolator.Verify.PromiseCertifiedForward
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedCertifiedIndex
open Percolator.Verify.TypedChainComposition (LiveOp dispatch_eq_route)

/-! ## 1. Entrypoint bodies and opcode routing of the 12 certified targets -/

/-- The source program each certified ELF was compiled from (the body run by `t.entry`). -/
def dispatchOf : CertifiedTarget → Ptr → SolanaM Unit
  | .core => Percolator.Core.dispatch
  | .percolatorVault => PercolatorVault.dispatch
  | .insuranceModule => InsuranceModule.dispatch
  | .rewardModule => RewardModule.dispatch
  | .governanceModule => GovernanceModule.dispatch
  | .incentivesModule => IncentivesModule.dispatch
  | .oracleAdapter => OracleAdapter.dispatch
  | .oracleAmmMatcher => OracleAmmMatcher.dispatch
  | .ewmaOracle => EwmaOracle.dispatch
  | .matcher => Matcher.dispatch
  | .limitMatcher => LimitMatcher.dispatch
  | .evilMatcher => EvilMatcher.handleEvil

/-- Opcode rows `(opcode, handler)` of the ten companion programs that dispatch on the first data byte.
    Core's 21 rows are `LiveOp.code` / `LiveOp.handler`, and `EvilMatcher` has a single body. -/
def table : CertifiedTarget → List (UInt8 × (Ptr → SolanaM Unit))
  | .percolatorVault => [(0, PercolatorVault.handleInitVault), (1, PercolatorVault.handleSetVaultMatcher),
      (2, PercolatorVault.handleDepositVault), (3, PercolatorVault.handleWithdrawVault),
      (4, PercolatorVault.handleVaultTakeoverLiquidate), (5, PercolatorVault.handleRequestWithdrawVault),
      (6, PercolatorVault.handleCancelWithdrawVault), (7, PercolatorVault.handleRequestVaultAmmExit),
      (8, PercolatorVault.handleCancelVaultAmmExit), (9, PercolatorVault.handleSettleMaturedWithdrawVault)]
  | .insuranceModule => [(0, InsuranceModule.handleInitPool), (1, InsuranceModule.handleDeposit),
      (2, InsuranceModule.handleWithdraw), (3, InsuranceModule.handleCloseReceipt),
      (4, InsuranceModule.handleRequestWithdraw), (5, InsuranceModule.handleCancelWithdraw)]
  | .rewardModule => [(0, RewardModule.handleInitReward), (1, RewardModule.handleStartEpoch),
      (2, RewardModule.handleSubmitBid), (3, RewardModule.handleSettleEpoch), (4, RewardModule.handleClaimQuote)]
  | .governanceModule => [(0, GovernanceModule.handleInitGovRealm), (1, GovernanceModule.handleLockVoteCoins),
      (2, GovernanceModule.handleUnlockVoteCoins), (3, GovernanceModule.handleCreateProposal),
      (4, GovernanceModule.handleCastVote), (5, GovernanceModule.handleFinalizeProposal),
      (6, GovernanceModule.handleAllocVoteRecord), (7, GovernanceModule.handleCloseVoteEscrow),
      (8, GovernanceModule.handleCloseVoteRecord), (9, GovernanceModule.handleCloseProposal),
      (10, GovernanceModule.handleVetoProposal)]
  | .incentivesModule => [(0, IncentivesModule.handleInitWithGenesisTargets),
      (1, IncentivesModule.handleInitEpochPool), (2, IncentivesModule.handleSubmitReceipt),
      (3, IncentivesModule.handleClaimEpoch), (4, IncentivesModule.handleApplyGovProposal),
      (5, IncentivesModule.handleAllocRecord), (6, IncentivesModule.handleCloseReceiptCheckpoint),
      (7, IncentivesModule.handleCloseAppliedProposal), (8, IncentivesModule.handleVetoPendingActivation)]
  | .oracleAdapter => [(0, OracleAdapter.handleInitAdapter), (1, OracleAdapter.handleCrank)]
  | .oracleAmmMatcher => [(0, OracleAmmMatcher.handleInitOracleAmm), (2, OracleAmmMatcher.handleOracleAmmQuote),
      (3, OracleAmmMatcher.handleRequestAmmExit), (4, OracleAmmMatcher.handleCancelAmmExit)]
  | .ewmaOracle => [(0, EwmaOracle.handleInitEwmaOracle), (1, EwmaOracle.handleCrank),
      (2, EwmaOracle.handleTriggerSettle)]
  | .matcher => [(0, Matcher.handleInitPropAmm), (1, Matcher.handleUpdatePropAmm), (2, Matcher.handlePropAmmQuote)]
  | .limitMatcher => [(0, LimitMatcher.handleInitBook), (1, LimitMatcher.handlePlaceOrder),
      (2, LimitMatcher.handleFillOrders), (3, LimitMatcher.handleCancelOrder), (4, LimitMatcher.handleCancelAll),
      (5, LimitMatcher.handleCrankTrailing)]
  | _ => []

/-- `h` is the handler that target `t` routes the parsed input `(input, s)` to. -/
def Routes (t : CertifiedTarget) (input : Ptr) (s : SvmState) (h : Ptr → SolanaM Unit) : Prop :=
  match t with
  | .core => ∃ o : LiveOp, OpcodeInput o.code input s ∧ h = o.handler
  | .evilMatcher => h = EvilMatcher.handleEvil
  | t => ∃ op : UInt8, OpcodeInput op input s ∧ (op, h) ∈ table t

/-- Closes one companion target: rewrite `dispatch` by its opcode chain, then try every table row. -/
local macro "route_rows " hR:ident hRun:ident lem:ident : tactic => `(tactic| (
  obtain ⟨op, hOp, hMem⟩ := $hR
  refine ($lem hOp).trans ?_
  simp only [table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  repeat' rcases hMem with ⟨rfl, rfl⟩ | hMem
  all_goals subst_vars
  all_goals exact $hRun))

/-- **Routing is sound for every certified target.** If `t` routes `(input, s)` to handler `h` and `h`
    succeeds with `post`, then the whole compiled `dispatch` of `t` succeeds with the same `post`. -/
theorem routes_dispatch_ok {t : CertifiedTarget} {input : Ptr} {s post : SvmState} {h : Ptr → SolanaM Unit}
    (hR : Routes t input s h) (hRun : h input s = .ok () post) : dispatchOf t input s = .ok () post := by
  cases t
  case core =>
    obtain ⟨o, ⟨n, acc, ix, pid, hP, hLen, hByte⟩, rfl⟩ := hR
    refine (dispatch_eq_route hP hLen).trans ?_
    rw [hByte]
    cases o
    all_goals exact hRun
  case evilMatcher =>
    cases hR
    exact hRun
  case percolatorVault => route_rows hR hRun TypedCertifiedPercolatorVault.dispatch_eq_of_opcode
  case insuranceModule => route_rows hR hRun TypedCertifiedInsuranceModule.dispatch_eq_of_opcode
  case rewardModule => route_rows hR hRun TypedCertifiedRewardModule.dispatch_eq_of_opcode
  case governanceModule => route_rows hR hRun TypedCertifiedGovernanceModule.dispatch_eq_of_opcode
  case incentivesModule => route_rows hR hRun TypedCertifiedIncentivesModule.dispatch_eq_of_opcode
  case oracleAdapter => route_rows hR hRun TypedCertifiedOracleAdapter.dispatch_eq_of_opcode
  case oracleAmmMatcher => route_rows hR hRun TypedCertifiedOracleAmmMatcher.dispatch_eq_of_opcode
  case ewmaOracle => route_rows hR hRun TypedCertifiedEwmaOracle.dispatch_eq_of_opcode
  case matcher => route_rows hR hRun TypedCertifiedMatcher.dispatch_eq_of_opcode
  case limitMatcher => route_rows hR hRun TypedCertifiedLimitMatcher.dispatch_eq_of_opcode

/-- Row counts of `table` per target, in `CertifiedTarget.all` order: 59 companion rows, which with Core's 21
    `LiveOp`s makes 80. Each row is proved to route by `routes_dispatch_ok`. That the rows are ALL the
    opcodes of each program is by inspection of its `dispatch_eq_of_opcode`, not a theorem of this file. -/
theorem table_row_count :
    (CertifiedTarget.all.map fun t => (table t).length) = [0, 10, 6, 5, 11, 9, 2, 4, 3, 3, 6, 0] := rfl

/-! ## 2. Handler success implies the certified ELF halts with the same post-state -/

section Forward
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
  {h : Ptr → SolanaM Unit}

/-- **Cursor-scratch forward headline** (obligations of the 11 production targets). A handler success lifts to
    the checked ELF: it halts with return code `0`, never traps, is deterministic, and its final account
    memory and observable host state are those of the handler post-state `post`. -/
theorem certified_handler_forward (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x s)
    (hR : Routes t x.ptr s h) (hRun : h x.ptr s = .ok () post) :
    SolanaM.runEntry (dispatchOf t x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  have hOk := routes_dispatch_ok hR hRun
  ⟨runEntry_ok_iff.mpr hOk, checked_cursor_refines_dispatch_ok art obs hOk⟩

/-- **Direct-ABI forward headline** (obligations of `EvilMatcher`): as above, with the final host state
    equal to `post.toMeta` exactly. -/
theorem certified_handler_forward_direct (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (obs : DirectRuntimeObligations art (dispatchOf t) lowerPriv x s)
    (hR : Routes t x.ptr s h) (hRun : h x.ptr s = .ok () post) :
    SolanaM.runEntry (dispatchOf t x.ptr) s = (0, post) ∧ CheckedExactMachineOutcome art x 0 post :=
  have hOk := routes_dispatch_ok hR hRun
  ⟨runEntry_ok_iff.mpr hOk, checked_refines_dispatch_ok art obs hOk⟩

end Forward

section Commit
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input}
  {post : SvmState} {h : Ptr → SolanaM Unit}

/-- **Committed-state forward headline** (cursor-scratch, 11 production targets). For a transaction
    serialized at stack pointer `initSp`, a handler success makes the checked ELF halt and commit exactly the
    handler post-state: the chain written back from
    the machine's final memory is `commitTx c metas signers post`. -/
theorem certified_handler_forward_commit {initSp : UInt64} (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
        commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit
  have hExec : executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Canonical-chain forward headline** (cursor-scratch, 11 production targets). A handler success on
    the canonical `serializeTxWithCpi` state, the state every `executeChainTxnWithCpi` trace theorem of this
    repository is about, makes the checked ELF
    commit exactly that transaction's result. The ELF itself runs on the `initSp` serialization, the two
    runs are tied by the hypothesis `StackSpAccAgreement`. -/
theorem certified_handler_forward_canonical_commit {initSp : UInt64}
    (art : CheckedArtifact t.expectedSize t.expectedDigest) (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hAgree : StackSpAccAgreement (dispatchOf t) ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi)
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_canon_cursor_to_checked_elf art hPtr obs hOk hAgree hFit
  have hExec : executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpi, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Replay-certificate forward headline** (cursor-scratch, 11 production targets). The same committed-state
    statement directly from a `FullCursorReplayCertificate` whose size and digest are the pinned ones of target
    `t`, with the
    source-simulation hypothesis `SourceCorrespondenceOn` instead of a pre-built `CheckedArtifact`. -/
theorem certified_handler_forward_replay_commit (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = t.expectedSize) (hHex : cert.expectedSha256Hex = t.expectedDigest)
    (hSource : SourceCorrespondenceOn RuntimeInputContract (dispatchOf t) cert.lowerReplay.monoProg
      cert.lowerReplay.rodata)
    (hIn : CursorRuntimeInput cert x (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = t.expectedSize ∧ a.sha256Hex = t.expectedDigest ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId (dispatchOf t) hSource hIn hSrc hOk hFit
  refine ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hSzE.trans hSz, hSha.trans hHex, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]

/-- **Direct-ABI committed-state forward headline** (obligations of `EvilMatcher`): a handler success makes
    the checked ELF halt and commit exactly the handler post-state. -/
theorem certified_handler_forward_direct_commit {initSp : UInt64}
    (art : CheckedArtifact t.expectedSize t.expectedDigest) (hPtr : x.ptr = ACC_MEM_LO)
    (obs : DirectRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_to_checked_elf art hPtr obs hOk hFit
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, ?_⟩
  rw [hCommit]
  simp only [CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]

/-- **Direct-ABI replay-certificate forward headline** (obligations of `EvilMatcher`), directly from a
    `FullReplayCertificate` of the pinned size and digest and `SourceCorrespondenceOn`. -/
theorem certified_handler_forward_direct_replay_commit (cert : FullReplayCertificate)
    (hSz : cert.expectedSize = t.expectedSize) (hHex : cert.expectedSha256Hex = t.expectedDigest)
    (hSource : SourceCorrespondenceOn RuntimeInputContract (dispatchOf t) cert.lowerReplay.monoProg
      cert.lowerReplay.rodata)
    (hContract : RuntimeInputContract x (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSp : x.initStackSp = sbpfInitStackSp) (hPriv : x.privateRegion = backendPrivate)
    (hRodata : RodataMirror x.initMem x.rodataBase cert.optReplay.optProg.rodata)
    (hCpiPriv : RuntimeHostSafety.HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions cert.toLowerEvidence cert.lowerReplay.target
      (abiObservationInput x))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = t.expectedSize ∧ a.sha256Hex = t.expectedDigest ∧ z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hExec, hHost, hCommit⟩ := fullReplay_chain_step cert c progId (dispatchOf t) hSource hContract
    hSp hPriv hRodata hCpiPriv hLower hOk hFit
  refine ⟨a, z, hExec, hExec.2.1.trans hSz, hExec.2.2.1.trans hHex, hHost, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, CertifiedProgramAuto.executeChainTxnWithCpiSp, hOk]

end Commit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCertifiedForward."

end Percolator.Verify.PromiseCertifiedForward
