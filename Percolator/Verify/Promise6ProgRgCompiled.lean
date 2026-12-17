/-
  Percolator.Verify.Promise6ProgRgCompiled
  Rely-guarantee assembly over the COMPILED programs (#176): interleaved traces whose every step is
  `executeChainTxnWithCpi` of a real compiled entrypoint (`Core.dispatch`, `LimitMatcher.dispatch`,
  `OracleAmmMatcher.dispatch`, `InsuranceModule.dispatch`, `PercolatorVault.dispatch`, `IncentivesModule.dispatch`,
  `GovernanceModule.dispatch`, `RewardModule.dispatch`). No constructor is a stub or a modelled step. A transaction
  whose dispatch fails reverts, as in `executeChainTxnWithCpi`. `OracleAdapter` and `EwmaOracle` are NOT included.
  What each step class contributes:
  * `core`: Core's GUARANTEE. Consumes `WaveHandlers w` (the 21 per-handler obligations of
    `TypedChainComposition`, a HYPOTHESIS of both headline theorems) through `typed_of_exec`.
  * `limitMatcher`, `oracleAmm`: PROVED outright from the compiled footprints (`Promise6ProgRgBridge`), for any CPI
    handler, successful or reverted. Side conditions: `AgaveTxBounds`, and a program id that is not Core's, not the
    System program and not SPL Token v1.
  * `companion` (the five CPI-bearing programs): the step runs the real dispatch under ANY CPI handler, and carries
    the RELY `CoreRely w c c'` as a per-step PREMISE. `CoreRely` PERMITS lamport-only changes to Core-owned
    accounts while preserving their key, owner, executable flag, and data (so length and magic), requiring any
    Core-owned post-account with nonzero 4-byte magic to have been that Core account before (up to lamports), and
    preserving an initialized SPL v1 vault account's init status, mint, owner, delegate, close authority, and
    balance lower bound. It is ASSUMED, not derived from the compiled code: no footprint of these five programs
    exists (`PromiseCompanionFootprintsD` proves only the program-independent CPI write wall). `CoreRely` is
    implied by every `AgaveExternalIxStep` of another program (`coreRely_of_external`) and by every step that
    keeps the account map (`coreRely_of_accts_eq`).
  NOT covered: a linked `InsuranceModule`/`PercolatorVault` transaction whose CPI really runs `Core.dispatch` and
  mutates Core account data (such as market or portfolio bytes). `CoreRely` fails for any Core data mutation, and
  `WaveHandlers` speaks about top-level `serializeTxWithCpi` states only, so nothing here lifts Core's guarantee
  to the marshalled CPI callee state.
-/
import Percolator.InsuranceModule
import Percolator.IncentivesModule
import Percolator.RewardModule
import Percolator.Verify.Promise6ProgRgBridge

namespace Percolator.Verify.Promise6ProgRgCompiled

open LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.Promise6ProgRgBridge

/-- The eight compiled programs covered here (`OracleAdapter` and `EwmaOracle` are not). -/
inductive Prog where
  | core | limitMatcher | oracleAmm | insurance | vault | incentives | governance | reward
  deriving DecidableEq
/-- The compiled entrypoint a step of program `p` executes. -/
def Prog.dispatch : Prog → SvmProgram
  | .core => Percolator.Core.dispatch
  | .limitMatcher => LimitMatcher.dispatch
  | .oracleAmm => OracleAmmMatcher.dispatch
  | .insurance => InsuranceModule.dispatch
  | .vault => PercolatorVault.dispatch
  | .incentives => IncentivesModule.dispatch
  | .governance => GovernanceModule.dispatch
  | .reward => RewardModule.dispatch
/-- The five programs that perform CPIs and have no compiled footprint yet. -/
def Prog.cpiBearing : Prog → Bool
  | .insurance | .vault | .incentives | .governance | .reward => true
  | _ => false

/-! ### The rely: what a transaction of another program must leave of Core's footprint -/
/-- **Core's rely** on a step `c → c'` of another program:
    1. every Core-owned account is kept up to its lamports: its key, owner, executable flag, and data (hence length
       and magic) are unchanged, while its lamports MAY change freely (credits and debits are both permitted),
    2. an account that ends Core-owned with a nonzero 4-byte magic was that Core account before (up to lamports),
    3. the vault token account, while owned by the vault PDA with no delegate and no close authority, keeps its
       mint, owner, delegate and close-authority options and is not debited. -/
def CoreRely (w : TypedWorld) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → a.owner = w.progId → ∃ lam', c'.accts k = some { a with lamports := lam' }) ∧
  (∀ k a', c'.accts k = some a' → a'.owner = w.progId → byteArrayReadU32 a'.data 0 ≠ 0 →
    ∃ a lam', c.accts k = some a ∧ a' = { a with lamports := lam' }) ∧
  (∀ vA, c.accts w.vaultKey = some vA → vA.isInitSplTokenV1 → vA.splOwner = w.vaultKey →
    vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 →
    ∃ vA', c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
      vA'.splCloseAuthOpt = vA.splCloseAuthOpt ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat)

/-- A step that keeps the account map satisfies the rely. -/
theorem coreRely_of_accts_eq {w : TypedWorld} {c c' : AccountDb} (hAccts : c'.accts = c.accts) :
    CoreRely w c c' := by
  unfold CoreRely
  rw [hAccts]
  exact ⟨fun _ a h _ => ⟨a.lamports, h⟩, fun _ a' h _ _ => ⟨a', a'.lamports, h, rfl⟩,
    fun vA h hi _ _ _ => ⟨vA, h, hi, rfl, rfl, rfl, rfl, Nat.le_refl _⟩⟩
/-- Every Agave external step of another program satisfies the rely. -/
theorem coreRely_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
    CoreRely w c c' := by
  refine ⟨fun k a h ow => ?_, fun k a' h ow mag => ?_, fun vA hV hVi hOwn hDel hCls => ?_⟩
  · obtain ⟨lam', -, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h ow
    exact ⟨lam', h'⟩
  · obtain ⟨a, lam', h1, -, e⟩ := ext_backtrack hNe hExt h ow mag
    exact ⟨a, lam', h1, e⟩
  · obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', -, hCls', -, hAmt⟩ :=
      (agaveExternalIxStep_to_agaveExternalEffects hNe hExt).2.2.1 w.vaultKey vA hV hVi
        (Or.inl ⟨hOwn ▸ w.hVaultOff, hOwn⟩) (Or.inl hDel) (Or.inl hCls)
    exact ⟨vA', hV', hVi', hMint', hOwn', hDel', hCls', hAmt⟩

/-- **Rely implies the idle step facts**: a step that satisfies `CoreRely` preserves Core's global invariant and
    frozen authorities, keeps the ledger's vault balance and does not debit the vault token account. -/
theorem stepFacts_of_rely {w : TypedWorld} {c c' : AccountDb} (rely : CoreRely w c c') (hInv : w.Inv c) :
    StepFacts w .idle c c' := by
  obtain ⟨keep, back, vault⟩ := rely
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hCls, hBack, hMk, hPf⟩ := hInv
  obtain ⟨lamD, hD'⟩ := keep w.dexKey dA hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', hCls', hAmt⟩ := vault vA hV hVi hOwn hDel hCls
  have hVb : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hD', AgaveAuto.acctOrEmpty_eq_of_lookup hD]
    rfl
  have hSb : w.splBal c' = vA'.splAmount.toNat := by
    unfold TypedWorld.splBal
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hV']
  have hSb0 : w.splBal c = vA.splAmount.toNat := by
    unfold TypedWorld.splBal
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hV]
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', hVi', hMint'.trans hMint,
      hOwn'.trans hOwn, hDel'.trans hDel, hCls'.trans hCls, Nat.le_trans hBack hAmt,
      fun k a2 h2 hl hd => ?_, fun k a2 h2 hl hd => ?_⟩,
    ⟨fun _ h _ => ?_, fun k a h hl hd => ?_, fun k a h hr => ?_⟩, by omega, fun _ => by omega⟩
  · obtain ⟨a1, _, h1, rfl⟩ := back k a2 h2 hl.1 fun h =>
      absurd (hl.2.2.symm.trans h) (show MAGIC_MARKET ≠ 0 by decide)
    exact hMk k a1 h1 hl hd
  · obtain ⟨a1, _, h1, rfl⟩ := back k a2 h2 hl.1 fun h =>
      absurd (hl.2.2.symm.trans h) (show MAGIC_PORTFOLIO ≠ 0 by decide)
    exact hPf k a1 h1 hl hd
  · rw [hD] at h
    cases h
    exact ⟨_, hD', hDl, rfl, rfl⟩
  · obtain ⟨_, h'⟩ := keep k a h hl.1
    exact ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩
  · obtain ⟨_, h'⟩ := keep k a h hr.1
    exact ⟨_, h', hr⟩

/-! ### Compiled steps and interleaved traces -/
/-- One transaction of a compiled program. The post-state of every constructor is `executeChainTxnWithCpi` of the
    program's real `dispatch`. `companion` carries the rely as a PREMISE (assumed per step). -/
inductive CompiledPercolator6Step (w : TypedWorld) : Prog → AccountDb → AccountDb → Prop where
  | core (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (h22 : Token2022NoOwnerEscalation w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hScope : w.TxVaultScope c metas signers ix hCpi) :
      CompiledPercolator6Step w .core c
        (executeChainTxnWithCpi c w.progId Prog.core.dispatch metas signers ix hCpi)
  | limitMatcher (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix) :
      CompiledPercolator6Step w .limitMatcher c
        (executeChainTxnWithCpi c pid Prog.limitMatcher.dispatch metas signers ix hCpi)
  | oracleAmm (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix) :
      CompiledPercolator6Step w .oracleAmm c
        (executeChainTxnWithCpi c pid Prog.oracleAmm.dispatch metas signers ix hCpi)
  | companion (p : Prog) (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (hp : p.cpiBearing = true)
      (rely : CoreRely w c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)) :
      CompiledPercolator6Step w p c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)

/-- **Per-step facts**: under Core's handler obligations every compiled step from an invariant state preserves
    Core's invariant and frozen authorities, moves the vault token balance by at least the ledger movement, and
    debits the vault token account only if it is a `Core.dispatch` step. -/
theorem CompiledPercolator6Step.facts {w : TypedWorld} (H : WaveHandlers w) {p : Prog} {c c' : AccountDb}
    (h : CompiledPercolator6Step w p c c') (hInv : w.Inv c) :
    w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
      (p ≠ .core → w.splBal c ≤ w.splBal c') := by
  have idle : ∀ {p : Prog}, StepFacts w .idle c c' → w.Inv c' ∧ w.Frozen c c' ∧
      w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧ (p ≠ .core → w.splBal c ≤ w.splBal c') :=
    fun f => ⟨f.1, f.2.1, f.2.2.1, fun _ => f.2.2.2 rfl⟩
  cases h with
  | core _ _ _ _ _ hB hPol h22 hSign hScope =>
    obtain ⟨_, hk⟩ := typed_of_exec w hB hPol h22 hSign hScope
    obtain ⟨hI, hF, hS, -⟩ := hk.facts H hInv
    exact ⟨hI, hF, hS, fun ne => absurd rfl ne⟩
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact idle (stepFacts_of_rely (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB _ _ _)) hInv)
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact idle (stepFacts_of_rely (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB _ _ _)) hInv)
  | companion _ _ _ _ _ _ _ _ rely => exact idle (stepFacts_of_rely rely hInv)

/-- Log entry of a compiled trace: which program ran, and the chain before and after. -/
structure StepLog where
  prog : Prog
  pre : AccountDb
  post : AccountDb
/-- Arbitrary interleaving of compiled steps of all eight programs, with its log. -/
inductive CompiledPercolator6Trace (w : TypedWorld) : List StepLog → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : CompiledPercolator6Trace w [] c c
  | step {log : List StepLog} {c0 c1 c2 : AccountDb} {p : Prog} (tr : CompiledPercolator6Trace w log c0 c1)
      (h : CompiledPercolator6Step w p c1 c2) : CompiledPercolator6Trace w (log ++ [⟨p, c1, c2⟩]) c0 c2

/-- Trace induction behind both headline theorems. -/
theorem compiled_6prog_trace_facts {w : TypedWorld} (H : WaveHandlers w) {log : List StepLog}
    {c0 cN : AccountDb} (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 ∧
      ∀ r ∈ log, w.Inv r.pre ∧ (w.splBal r.post < w.splBal r.pre → r.prog = .core) := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, Nat.le_refl _, fun _ hr => absurd hr List.not_mem_nil⟩
  | step _ h ih =>
    obtain ⟨hI, hF, hS, hL⟩ := ih h0
    obtain ⟨hI', hF', hS', hOut⟩ := h.facts H hI
    refine ⟨hI', hF.trans hF', by omega, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with old | new
    · exact hL r old
    · cases List.mem_singleton.mp new
      exact ⟨hI, fun debit => Decidable.byContradiction fun ne => Nat.not_le.mpr debit (hOut ne)⟩

/-- **Compiled rely-guarantee, invariant**: along ANY interleaving of compiled transactions of the eight
    programs, Core's global invariant holds at the end and Core's authorities and rules stay frozen.
    Hypotheses: `WaveHandlers w` (Core's handler obligations) and, inside the trace, `CoreRely` for each step of a
    CPI-bearing companion. -/
theorem compiled_6prog_trace_preserves_core_inv {w : TypedWorld} (H : WaveHandlers w) {log : List StepLog}
    {c0 cN : AccountDb} (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c0 cN :=
  (compiled_6prog_trace_facts H tr h0).elim fun hI h => ⟨hI, hI.toInv, h.1⟩
/-- **Compiled rely-guarantee, vault custody**: at the end the five buckets equal the ledger vault balance, the
    vault token account backs it, the token balance moved by at least the ledger movement, and every logged step
    that debited the vault token account is a `Core.dispatch` transaction. -/
theorem compiled_6prog_trace_vault_custody {w : TypedWorld} (H : WaveHandlers w) {log : List StepLog}
    {c0 cN : AccountDb} (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
      w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 ∧
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre → r.prog = .core :=
  (compiled_6prog_trace_facts H tr h0).elim fun hI h =>
    ⟨(TypedWorld.inv_ledger hI).1, (TypedWorld.inv_ledger hI).2, h.2.1, fun r hr => (h.2.2 r hr).2⟩

end Percolator.Verify.Promise6ProgRgCompiled
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgRgCompiled."
