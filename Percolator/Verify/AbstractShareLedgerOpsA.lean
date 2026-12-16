import Percolator.Verify.AbstractShareLedgerTraceD
import Percolator.Verify.AbstractInsuranceSpecs
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.AbstractVaultWithdrawFullM
import Percolator.Verify.TypedSimpleWire
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.DispatchFrameTactic
/-!
Additional execution-environment lemmas for compiled share-ledger traces.
The step relations contain execution, transaction bounds, CPI policy, and deployment
conditions only. They do not contain ledger preservation assumptions.
The strict CPI environment pins canonical System and SPL behavior, rejects successful
self invocation, and requires zero data when an external noncanonical callee assigns
an account to the caller. Both built-in and external-identity callbacks inhabit it.
The imported trace module provides preservation for external, frame, and reverted
steps. This module also proves compiled init, close, request, and cancellation preservation,
with exact rollback for short instructions and unsupported opcodes. Deposit and withdraw
handler ledger refinements remain outstanding.
-/
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
/-- Program key read at the time of a CPI, before any callee writes. -/
def cpiTarget (mem : UInt64 → UInt8) (inv : CpiInvocation) : Pubkey :=
  readPubkey { mem := mem } inv.progKeyPtr
/-- Successful callbacks must target a program distinct from their caller. -/
def CpiNoSelfCpi (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv mem', h mem inv = (0, mem') → cpiTarget mem inv ≠ progId
/-- External noncanonical callees assigning an account to the caller must zero its data.
    Canonical System and SPL behavior is already fixed by `CpiPolicyAgave`. -/
def CpiExternalAssignZero (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv mem', ¬ isSystemProgInv mem inv → ¬ isSplTokenV1Inv mem inv →
    h mem inv = (0, mem') → cpiTarget mem inv ≠ progId →
    ∀ info ∈ inv.infos,
      readPubkey { mem := mem } info.ownerPtr ≠ progId →
      readPubkey { mem := mem' } info.ownerPtr = progId →
      ∀ j : Nat, j < (memReadU64 mem' (info.lamportsPtr + 8)).toNat → mem' (info.dataPtr + UInt64.ofNat j) = 0
/-- Execution-environment conditions only. In particular, this predicate contains
    no receipt magic, receipt enumeration, share equation, or ledger invariant. -/
structure CpiAgaveStrict (progId : Pubkey) (h : VerifyCpiHandler) : Prop where
  policy : CpiPolicyAgave progId h
  noSelf : CpiNoSelfCpi progId h
  assignZero : CpiExternalAssignZero progId h
/-- The built-in callback rejects every program other than System and SPL Token v1. -/
theorem defaultCpiHandler_external_rejects {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (notToken : ¬ isSplTokenV1Inv mem inv) (notSystem : ¬ isSystemProgInv mem inv) :
    defaultCpiHandler mem inv = (1, mem) := by
  have systemFalse : memIsZero32 mem inv.progKeyPtr = false := Bool.eq_false_iff.mpr notSystem
  have tokenFalse : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false :=
    Bool.eq_false_iff.mpr fun eq => notToken (by
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      exact ⟨eq.1.1.1, eq.1.1.2, eq.1.2, eq.2⟩)
  simp only [defaultCpiHandler, memIsZero32] at systemFalse ⊢
  split
  · rfl
  · simp only [systemFalse, tokenFalse, Bool.false_eq_true, ite_false]
theorem defaultCpiHandler_noSelf {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiNoSelfCpi progId defaultCpiHandler := by
  intro mem inv mem' run self
  have notToken : ¬ isSplTokenV1Inv mem inv := fun token =>
    tokenDistinct (self.symm.trans ((isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp token))
  have notSystem : ¬ isSystemProgInv mem inv := fun system =>
    systemDistinct (self.symm.trans ((isSystemProgInv_iff_readPubkey { mem := mem } inv).mp system))
  rw [defaultCpiHandler_external_rejects notToken notSystem] at run
  exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
/-- The built-in callback is a concrete inhabitant of the strict environment. -/
theorem defaultCpiHandler_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId defaultCpiHandler := by
  refine ⟨defaultCpiHandler_satisfies_cpiPolicyAgave progId, defaultCpiHandler_noSelf systemDistinct tokenDistinct, ?_⟩
  intro mem inv mem' notSystem notToken run
  rw [defaultCpiHandler_external_rejects notToken notSystem] at run
  exact False.elim ((by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1)
/-- A concrete callback adapter rejecting self invocation. External calls retain
    precisely the supplied handler, including canonical SPL and System semantics. -/
def rejectSelfCpi (progId : Pubkey) (h : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv => if cpiTarget mem inv = progId then (1, mem) else h mem inv
theorem rejectSelfCpi_noSelf (progId : Pubkey) (h : VerifyCpiHandler) :
    CpiNoSelfCpi progId (rejectSelfCpi progId h) := by
  intro mem inv mem' run eq
  simp only [rejectSelfCpi, eq, ite_true, Prod.mk.injEq] at run
  exact (by decide : (1 : UInt64) ≠ 0) run.1
theorem rejectSelfCpi_assignZero {progId : Pubkey} {h : VerifyCpiHandler}
    (assignZero : CpiExternalAssignZero progId h) :
    CpiExternalAssignZero progId (rejectSelfCpi progId h) := by
  intro mem inv mem' notSystem notToken run external
  simp only [rejectSelfCpi, external, ite_false] at run
  exact assignZero mem inv mem' notSystem notToken run external
theorem rejectSelfCpi_policy {progId : Pubkey} {h : VerifyCpiHandler} (policy : CpiPolicyAgave progId h)
    (tokenDistinct : progId ≠ splTokenProgId) (systemDistinct : progId ≠ systemProgId) :
    CpiPolicyAgave progId (rejectSelfCpi progId h) := by
  apply cpiPolicyAgave_of_external_agreement policy
  · intro mem inv canonical
    have distinct : cpiTarget mem inv ≠ progId := fun eq => canonical.elim
      (fun t => tokenDistinct (eq.symm.trans ((isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp t)))
      (fun s => systemDistinct (eq.symm.trans ((isSystemProgInv_iff_readPubkey { mem := mem } inv).mp s)))
    simp only [rejectSelfCpi, distinct, ite_false]
  · intro mem inv external
    have distinct : cpiTarget mem inv ≠ progId := fun eq =>
      external ((isProgInv_iff_readPubkey progId { mem := mem } inv).mpr eq)
    simp only [rejectSelfCpi, distinct, ite_false]
theorem rejectSelfCpi_strict {progId : Pubkey} {h : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h) (assignZero : CpiExternalAssignZero progId h)
    (tokenDistinct : progId ≠ splTokenProgId) (systemDistinct : progId ≠ systemProgId) :
    CpiAgaveStrict progId (rejectSelfCpi progId h) :=
  ⟨rejectSelfCpi_policy policy tokenDistinct systemDistinct,
    rejectSelfCpi_noSelf progId h, rejectSelfCpi_assignZero assignZero⟩
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance
/-- Canonical callbacks use the runtime implementation and all other callbacks preserve memory. -/
def externalIdentityCpi : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)
theorem externalIdentityCpi_policy (progId : Pubkey) : CpiPolicyAgave progId externalIdentityCpi := by
  apply cpiPolicy_implies_cpiPolicyAgave
  constructor
  · intro mem inv canonical
    simp only [externalIdentityCpi, canonical, ite_true]
  · intro mem mem' inv notToken notSystem _ run
    simp only [externalIdentityCpi, not_or.mpr ⟨notToken, notSystem⟩, ite_false] at run
    have same := (Prod.mk.inj run).2
    subst mem'
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩
theorem externalIdentityCpi_assignZero (progId : Pubkey) :
    CpiExternalAssignZero progId externalIdentityCpi := by
  intro mem inv mem' notSystem notToken run _ info _ before after
  simp only [externalIdentityCpi, not_or.mpr ⟨notToken, notSystem⟩, ite_false, Prod.mk.injEq] at run
  exact False.elim (before (run.2 ▸ after))
/-- Identity callbacks with self calls rejected also inhabit the strict environment. -/
theorem externalIdentityCpi_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId (rejectSelfCpi progId externalIdentityCpi) :=
  rejectSelfCpi_strict (externalIdentityCpi_policy progId)
    (externalIdentityCpi_assignZero progId) tokenDistinct systemDistinct
/-- The callback condition discharges the actual non-self premise of Agave's
    owner-write frame rule at every successful runtime CPI. -/
theorem successful_cpi_not_self {progId : Pubkey} {s t : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (noSelf : CpiNoSelfCpi progId s.cpiHandler)
    (run : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) : ¬ isProgInv progId s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) := by
  obtain ⟨_, _, _, proposed, callback, _⟩ := sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s t run
  intro self
  exact noSelf s.mem _ proposed callback ((isProgInv_iff_readPubkey progId s _).mp self)
inductive InsCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
      (tokenDistinct : progId ≠ splTokenProgId) :
      InsCompiledStepNoSelf progId c (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      InsCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : InsCompiledStepNoSelf progId c c'
inductive VaultCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
      (tokenDistinct : progId ≠ splTokenProgId) :
      VaultCompiledStepNoSelf progId c (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStepNoSelf progId c c'
theorem InsCompiledStepNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (step : InsCompiledStepNoSelf progId c c') : InsCompiledStep progId c c' := by
  cases step with
  | execute metas signers ix hCpi bounds env _ =>
    exact .execute c metas signers ix hCpi bounds env.policy
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact .external ext hne isOffCurve isProgPda allowedSigners run
  | frame accounts => exact .frame accounts
theorem VaultCompiledStepNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (step : VaultCompiledStepNoSelf progId c c') : VaultCompiledStep progId c c' := by
  cases step with
  | execute metas signers ix hCpi bounds env _ =>
    exact .execute c metas signers ix hCpi bounds env.policy
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact .external ext hne isOffCurve isProgPda allowedSigners run
  | frame accounts => exact .frame accounts
inductive InsCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : InsCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : InsCompiledTraceNoSelf progId c0 c1 →
      InsCompiledStepNoSelf progId c1 c2 → InsCompiledTraceNoSelf progId c0 c2
inductive VaultCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTraceNoSelf progId c0 c1 →
      VaultCompiledStepNoSelf progId c1 c2 → VaultCompiledTraceNoSelf progId c0 c2
theorem InsCompiledTraceNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (trace : InsCompiledTraceNoSelf progId c c') : InsCompiledTrace progId c c' := by
  induction trace with
  | refl => exact .refl c
  | snoc _ step ih => exact .snoc ih step.forget
theorem VaultCompiledTraceNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (trace : VaultCompiledTraceNoSelf progId c c') : VaultCompiledTrace progId c c' := by
  induction trace with
  | refl => exact .refl c
  | snoc _ step ih => exact .snoc ih step.forget
theorem ins_noSelf_trace_complete {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : InsCompiledTraceNoSelf progId c c') (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' :=
  ins_compiled_trace_complete trace.forget receipts
theorem vault_noSelf_trace_complete {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : VaultCompiledTraceNoSelf progId c c')
    (receipts : ReceiptEnumeration vaultReceiptLayout progId vault keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId vault keys' c' :=
  vault_compiled_trace_complete trace.forget receipts
/-- An unsupported opcode cannot reach any compiled handler. -/
theorem ins_dispatch_unsupported {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (unsupported : 6 ≤ (s.readU8 ix.ptr).toNat) :
    ∃ error, InsuranceModule.dispatch input s = .err error s := by
  unfold InsuranceModule.dispatch
  by_cases enough : ix.len ≥ 1
  · have neOp (k : UInt8) (hk : k.toNat < 6) : (s.readU8 ix.ptr == k) = false :=
      beq_false_of_ne fun eq => Nat.not_le_of_lt hk (eq ▸ unsupported)
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0,
        neOp 0 (by decide), neOp 1 (by decide), neOp 2 (by decide),
        neOp 3 (by decide), neOp 4 (by decide), neOp 5 (by decide), Bool.false_eq_true, ite_false, SolanaM.fail]⟩
  · exact ⟨Err.invalidInstructionData, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_false,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩
/-- Empty instruction data fails before reading an opcode or touching account memory. -/
theorem ins_dispatch_short {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (short : ix.len = 0) :
    InsuranceModule.dispatch input s = .err Err.invalidInstructionData s := by
  unfold InsuranceModule.dispatch
  simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, short, UInt64.le_iff_toNat_le]
  rfl
/-- Short instructions and unsupported opcodes preserve the whole chain by atomic rollback. -/
theorem ins_compiled_invalid_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (invalid : ix.size = 0 ∨ 6 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  by_cases short : ix.size = 0
  · exact compiled_revert (ins_dispatch_short parsed (by
      change UInt64.ofNat ix.size = 0
      rw [short]
      rfl))
  · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
    have op : 6 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
      change 6 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
      rw [read]
      exact invalid.resolve_left short
    exact compiled_revert (ins_dispatch_unsupported parsed op).choose_spec
theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold InsuranceModule.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."
