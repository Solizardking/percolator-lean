import Percolator.Verify.TypedShareLedgerTrace
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedSimpleWire
import LeanSVM.Verify.LinkedCpiAuto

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

namespace Percolator.Verify.TypedShareLedgerOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedShareLedgerTrace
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
      ∀ j : Nat, j < (memReadU64 mem' (info.lamportsPtr + 8)).toNat →
        mem' (info.dataPtr + UInt64.ofNat j) = 0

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
  have systemFalse : memIsZero32 mem inv.progKeyPtr = false := by
    cases eq : memIsZero32 mem inv.progKeyPtr
    · rfl
    · exact False.elim (notSystem eq)
  have tokenFalse : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
    cases eq : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
    · rfl
    · apply False.elim
      apply notToken
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      exact ⟨eq.1.1.1, eq.1.1.2, eq.1.2, eq.2⟩
  change ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false
    at systemFalse
  unfold defaultCpiHandler
  simp only [systemFalse, tokenFalse, Bool.false_eq_true, ite_false]

theorem defaultCpiHandler_noSelf {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiNoSelfCpi progId defaultCpiHandler := by
  intro mem inv mem' run self
  have notToken : ¬ isSplTokenV1Inv mem inv := by
    intro token
    exact tokenDistinct (self.symm.trans ((isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp token))
  have notSystem : ¬ isSystemProgInv mem inv := by
    intro system
    exact systemDistinct (self.symm.trans ((isSystemProgInv_iff_readPubkey { mem := mem } inv).mp system))
  rw [defaultCpiHandler_external_rejects notToken notSystem] at run
  exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1

/-- The built-in callback is a concrete inhabitant of the strict environment. -/
theorem defaultCpiHandler_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId defaultCpiHandler := by
  refine ⟨defaultCpiHandler_satisfies_cpiPolicyAgave progId,
    defaultCpiHandler_noSelf systemDistinct tokenDistinct, ?_⟩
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

theorem rejectSelfCpi_policy {progId : Pubkey} {h : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h)
    (tokenDistinct : progId ≠ splTokenProgId) (systemDistinct : progId ≠ systemProgId) :
    CpiPolicyAgave progId (rejectSelfCpi progId h) := by
  apply cpiPolicyAgave_of_external_agreement policy
  · intro mem inv canonical
    have distinct : cpiTarget mem inv ≠ progId := by
      intro eq
      rcases canonical with token | system
      · have target := (isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp token
        exact tokenDistinct (eq.symm.trans target)
      · have target := (isSystemProgInv_iff_readPubkey { mem := mem } inv).mp system
        exact systemDistinct (eq.symm.trans target)
    simp only [rejectSelfCpi, distinct, ite_false]
  · intro mem inv external
    have distinct : cpiTarget mem inv ≠ progId := by
      intro eq
      exact external ((isProgInv_iff_readPubkey progId { mem := mem } inv).mpr eq)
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
    have external := not_or.mpr ⟨notToken, notSystem⟩
    simp only [externalIdentityCpi, external, ite_false] at run
    have same := (Prod.mk.inj run).2
    subst mem'
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem externalIdentityCpi_assignZero (progId : Pubkey) :
    CpiExternalAssignZero progId externalIdentityCpi := by
  intro mem inv mem' notSystem notToken run _ info _ before after
  have external := not_or.mpr ⟨notToken, notSystem⟩
  simp only [externalIdentityCpi, external, ite_false, Prod.mk.injEq] at run
  exact False.elim (before (run.2 ▸ after))

/-- Identity callbacks with self calls rejected also inhabit the strict environment. -/
theorem externalIdentityCpi_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId (rejectSelfCpi progId externalIdentityCpi) :=
  rejectSelfCpi_strict (externalIdentityCpi_policy progId)
    (externalIdentityCpi_assignZero progId) tokenDistinct systemDistinct

/-- The callback condition discharges the actual non-self premise of Agave's
    owner-write frame rule at every successful runtime CPI. -/
theorem successful_cpi_not_self {progId : Pubkey} {s t : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (noSelf : CpiNoSelfCpi progId s.cpiHandler)
    (run : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    ¬ isProgInv progId s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) := by
  obtain ⟨_, _, _, proposed, callback, _⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s t run
  intro self
  exact noSelf s.mem _ proposed callback
    ((isProgInv_iff_readPubkey progId s _).mp self)

inductive InsCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
      (tokenDistinct : progId ≠ splTokenProgId) :
      InsCompiledStepNoSelf progId c
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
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
      VaultCompiledStepNoSelf progId c
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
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
    (trace : InsCompiledTraceNoSelf progId c c')
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c) :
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
  · have b0 : (s.readU8 ix.ptr == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b1 : (s.readU8 ix.ptr == 1) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b2 : (s.readU8 ix.ptr == 2) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b3 : (s.readU8 ix.ptr == 3) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b4 : (s.readU8 ix.ptr == 4) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b5 : (s.readU8 ix.ptr == 5) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0, b0, b1, b2, b3, b4, b5,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩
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
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 6 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  rcases invalid with short | unsupported
  · apply compiled_revert (ins_dispatch_short parsed ?_)
    change UInt64.ofNat ix.size = 0
    rw [short]
    rfl
  · by_cases short : ix.size = 0
    · apply compiled_revert (ins_dispatch_short parsed ?_)
      change UInt64.ofNat ix.size = 0
      rw [short]
      rfl
    · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      have op : 6 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
        change 6 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
        rw [read]
        exact unsupported
      obtain ⟨error, run⟩ := ins_dispatch_unsupported parsed op
      exact compiled_revert run

private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold InsuranceModule.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

/-- Cancellation writes only the queue and timer region of an authenticated receipt. -/
theorem ins_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleCancelWithdraw input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0) := by
  unfold InsuranceModule.handleCancelWithdraw at run
  svm_symexec run using [ins_clock]
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3, hreq_4, ?_⟩
  intro valid
  constructor
  · svm_pres_close
  · svm_pres_close

private theorem request_nav_readonly {kind : UInt8} {base : Ptr} {s t : SvmState} {v : UInt64}
    (run : InsuranceModule.requestNav kind base s = .ok v t) : t = s := by
  unfold InsuranceModule.requestNav at run
  split at run
  · svm_symexec run
    exact hpost
  · svm_symexec run
    exact hpost

private theorem request_nav_branch {β : Type} {cond : Bool} {kind : UInt8} {base : Ptr}
    {f : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (run : (if cond then InsuranceModule.requestNav kind base >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  cases cond
  · exact ⟨0, run⟩
  · obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨v, request_nav_readonly head ▸ tail⟩

/-- Requests write only the authenticated receipt queue, with a covered amount and positive delay. -/
theorem ins_request_effect {input : Ptr} {kind : UInt8} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleRequestWithdrawK kind input s = .ok () t) :
    ∃ (pool receipt owner market : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, market, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (receipt.dataPtr + InsRecOff.pool) = accKey s pool ∧
      s.readU64 (pool + ABI.accDataLenOffset) ≥ InsPoolOff.size ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
      9 ≤ ix.len.toNat ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        (t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1)) := by
  unfold InsuranceModule.handleRequestWithdrawK at run
  svm_symexec run using [InsuranceModule.checkInsPool]
  obtain ⟨nav, run⟩ := request_nav_branch run
  have stackRoom : MathSpecs.StackRoom s 8 := ⟨by omega, stackHi⟩
  svm_symexec run using [ins_clock]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_1, hreq_6, hreq_7, hreq_8,
    hreq_9, hreq_4, UInt64.lt_iff_toNat_lt.mp hreq_12, UInt64.le_iff_toNat_le.mp hreq, ?_⟩
  intro valid
  constructor
  · svm_pres_close
  · have same : t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        s.readU64 (ix.ptr + 1) := by svm_pres_close
    exact ⟨same ▸ UInt64.le_iff_toNat_le.mp hreq_15, same⟩

private theorem strict4_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool receipt owner market : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (pool, receipt, owner, market, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 4,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, rfl, nd0, nd1, nd2, nd3⟩ := valid.parseStrict4_ok parsed
  let b : TxSlotBundle c metas signers ix progId 4 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases cases with eq | eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2
      · simpa only [eq] using nd3 }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩

/-- Closing authenticates an empty receipt, stamps it closed, and transfers only lamports. -/
theorem ins_close_effect {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleCloseReceipt input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      s.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 ∧
      (SpanValid receipt.dataPtr InsRecOff.size → SpanValid receipt 88 → SpanValid owner 88 →
        spansDisjoint receipt.dataPtr InsRecOff.size (owner + ABI.accLamportsOffset) 8 →
        spansDisjoint receipt.dataPtr InsRecOff.size (receipt + ABI.accLamportsOffset) 8 →
        MemStackOr s t (fun x => inSpan receipt.dataPtr InsRecOff.size x ∨
          inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) ∧
        t.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at run
  svm_symexec run
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_3, hreq_4, hreq_5, hreq_7, ?_⟩
  intro valid recSpan ownerSpan ownerDisj recDisj
  constructor
  · svm_pres_close
  · svm_pres_close

private theorem strict2_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {receipt owner : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (receipt, owner, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 2,
      (∀ i, b.nonDup i = true) ∧ receipt = b.slotPtr 0 ∧ owner = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, rfl, nd0, nd1⟩ := valid.parseStrict2_ok parsed
  let b : TxSlotBundle c metas signers ix progId 2 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases cases with eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1 }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩

private theorem handler_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

private theorem handler_readU32 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    SvmState.readU32 { s with cpiHandler := h } p = s.readU32 p := rfl

private theorem handler_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    SvmState.readU64 { s with cpiHandler := h } p = s.readU64 p := rfl

private theorem handler_readU8 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    SvmState.readU8 { s with cpiHandler := h } p = s.readU8 p := rfl

private theorem ins_pending_commit_core {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {t : SvmState}
    (nd : b.nonDup j = true)
    (writableGuard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr j.val) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (len : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size)
    (magic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (b.dataPtr j.val + InsRecOff.magic) = MAGIC_INS_RECPT)
    (frame : SpanValid (b.dataPtr j.val) InsRecOff.size →
      MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
        (inSpan (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) 40)) :
    ∃ (a a' : ChainAcct),
      c.accts (b.key j) = some a ∧ (commitTx c metas signers t).accts (b.key j) = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat =
        t.readU64 (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) ∧
      byteArrayReadU64 a.data InsRecOff.shares.toNat =
        b.sPre.readU64 (b.dataPtr j.val + InsRecOff.shares) ∧
      byteArrayReadPubkey a.data InsRecOff.pool.toNat =
        readPubkey b.sPre (b.dataPtr j.val + InsRecOff.pool) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) ∧
      (metas[j.val]?).map TxAccMeta.key = some (b.key j) ∧
      SpanValid (b.dataPtr j.val) InsRecOff.size := by
  have own : accOwner b.sPre (b.slotPtr j.val) = progId := by
    simp only [accOwner, serializeTxWithCpi, handler_readPubkey] at owned
    change accOwner (serializeTx c metas signers ix progId) (b.slotPtr j.val) = _ at owned
    have idEq : readPubkey (serializeTx c metas signers ix progId) b.progIdPtr = progId := by
      simpa only [TxSlotBundle.progIdPtr, TxSlotBundle.specs] using
        serializeTx_progId_eq c metas signers ix progId b.hB
    simpa only [TxSlotBundle.sPre] using owned.trans idEq
  have mag : b.sPre.readU32 (b.dataPtr j.val) = MAGIC_INS_RECPT := by
    simpa only [InsRecOff.magic, u64_add_0, serializeTxWithCpi, handler_readU32,
      TxSlotBundle.sPre, TxSlotBundle.dataPtr] using magic
  have lenPre : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size := by
    simpa only [TxSlotBundle.sPre, serializeTxWithCpi, handler_readU64] using len
  obtain ⟨a, old, ao, size, am, span⟩ := b.unpack_owned_magic_slot nd (by decide) own lenPre mag
  have acct : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have hFrame := frame span
  have dataFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
      (b.inDirtyDataSlots [j.val]) := by
    apply hFrame.weaken
    intro x hx
    refine ⟨j, List.mem_singleton.mpr rfl, nd, ?_⟩
    have inside := span.inSpan_sub (by decide : InsRecOff.pendingWithdrawShares.toNat + (40 : UInt64).toNat ≤
      InsRecOff.size.toNat) hx
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) x
    rw [acct, size]
    refine ⟨inside.1, ?_⟩
    have upper := inside.2
    change x.toNat < (b.dataPtr j.val).toNat + 136 at upper
    change x.toNat < (b.dataPtr j.val).toNat + (136 + 10240)
    omega
  have writable : metaIsWritable metas (b.key j) = true := by
    apply (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp
    simpa only [TxSlotBundle.sPre, serializeTxWithCpi, handler_readU8, SvmState.readU8] using writableGuard
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, readKey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites
      (s0 := serializeTxWithCpi c metas signers ix progId hCpi) rfl dataFrame nd old writable
  have frozen32 : t.readU32 (b.dataPtr j.val + 0) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr j.val + 0) :=
    hFrame.readU32_outside span (by decide) fun x hx =>
      not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 0) (w₁ := 4) (o₂ := 88) (w₂ := 40)
        span (by decide) (by decide) (by decide)).symm hx
  have frozenKey : readPubkey t (b.dataPtr j.val + InsRecOff.pool) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr j.val + InsRecOff.pool) :=
    hFrame.readPubkey_outside span (by decide) fun x hx =>
      not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 16) (w₁ := 32) (o₂ := 88) (w₂ := 40)
        span (by decide) (by decide) (by decide)).symm hx
  have frozen64 : t.readU64 (b.dataPtr j.val + InsRecOff.shares) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr j.val + InsRecOff.shares) :=
    hFrame.readU64_outside span (by decide) fun x hx =>
      not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 8) (w₁ := 8) (o₂ := 88) (w₂ := 40)
        span (by decide) (by decide) (by decide)).symm hx
  simp only [serializeTxWithCpi, handler_readU32] at frozen32
  simp only [serializeTxWithCpi, handler_readPubkey] at frozenKey
  simp only [serializeTxWithCpi, handler_readU64] at frozen64
  have fit32 : 0 + 4 ≤ a.data.size := by
    rw [size]
    decide
  have fitKey : InsRecOff.pool.toNat + 32 ≤ a.data.size := by
    rw [size]
    decide
  have fitShares : InsRecOff.shares.toNat + 8 ≤ a.data.size := by
    rw [size]
    decide
  have fitPending : InsRecOff.pendingWithdrawShares.toNat + 8 ≤ a.data.size := by
    rw [size]
    decide
  have preKey := ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix progId b.hB
    (j := j.val) (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old InsRecOff.pool fitKey
  have preShares := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := j.val) (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old InsRecOff.shares fitShares
  refine ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, ?_, ?_, ?_,
    read64 _ fitPending, preShares.symm, preKey.symm, ?_, ?_, span⟩
  · have before : b.sPre.readU32 (b.dataPtr j.val + 0) = MAGIC_INS_RECPT := by
      simpa only [u64_add_0] using mag
    exact (read32 0 fit32).trans ((frozen32.trans before).trans am.symm)
  · rw [readKey _ fitKey, UInt64.ofNat_toNat, frozenKey]
    exact preKey
  · rw [read64 _ fitShares, UInt64.ofNat_toNat, frozen64]
    exact preShares
  · apply AgaveAuto.accountFrame_of_avoid
      (s := serializeTxWithCpi c metas signers ix progId hCpi) b.hB rfl dataFrame
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i hi
    have eq : i = j := Fin.ext (List.mem_singleton.mp hi)
    subst i
    rfl
  · simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le j.isLt b.hLen)]
    rfl

/-- The chain-level effect of a successful cancellation, including accounts absent from the metas. -/
theorem ins_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0 ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[0]?).map TxAccMeta.key = some rec := by
  have room : 41 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, effect⟩ :=
    ins_cancel_effect room (Nat.le_refl _) run
  obtain ⟨b, nd, rfl, _, rfl⟩ := strict2_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq, _, _,
      accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 0 (nd 0) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  exact ⟨b.key 0, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq,
    pendEq.trans (effect span).2, accFrame, metaKey⟩

private theorem acct_present_of_size {c : Chain} {key : Pubkey}
    (positive : 0 < (c.acctOrEmpty key).data.size) : c.accts key = some (c.acctOrEmpty key) := by
  cases eq : c.accts key with
  | none =>
    simp only [Chain.acctOrEmpty, eq] at positive
    exact False.elim (Nat.not_lt_zero 0 positive)
  | some a =>
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup eq]

private theorem slot_delay {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 4) (nd : b.nonDup 0 = true)
    (poolLen : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size)
    (delay : 0 < (b.sPre.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat) :
    0 < insDelayOf c (b.key 0) := by
  have lenEq := (b.slot_info nd).2.2.2.2.2.2.1
  simp only [Fin.val_zero] at lenEq
  have lenBound := b.hB.2.1 (b.accMeta 0)
    (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen))
  change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at lenBound
  have natLen := UInt64.le_iff_toNat_le.mp poolLen
  rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  have fit : InsPoolOff.withdrawDelaySlots.toNat + 8 ≤ (b.acct 0).data.size :=
    Nat.le_trans (by decide) natLen
  have old : c.accts (b.key 0) = some (b.acct 0) := acct_present_of_size (by
    change 0 < (b.acct 0).data.size
    exact Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) natLen)
  have read := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen) (b.hNonDup 0 nd)
    old InsPoolOff.withdrawDelaySlots fit
  change 0 < (byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat).toNat
  rw [← read]
  exact delay

/-- The chain-level effect of a successful request, including accounts absent from the metas. -/
theorem ins_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
        (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat ∧
      0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[1]?).map TxAccMeta.key = some rec ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = byteArrayReadU64 ix 1 := by
  have room : 49 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 49 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨pool, receipt, owner, market, slice, pid, parsed, writableGuard, owned, len, magic,
    binding, poolLen, delay, ixLength, effect⟩ :=
    ins_request_effect room (Nat.le_refl _) run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict4_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq,
      preShares, preKey, accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 1 (nd 1) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  obtain ⟨_, pending, exactPending⟩ := effect span
  simp only [serializeTxWithCpi, handler_readPubkey, accKey] at binding
  have delayChain : 0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) := by
    rw [preKey]
    simp only [TxSlotBundle.sPre, TxSlotBundle.dataPtr, Fin.val_one]
    rw [binding.trans (b.slot_info (nd 0)).2.2.2.1]
    apply slot_delay b (nd 0)
    · simpa only [serializeTxWithCpi, handler_readU64, TxSlotBundle.sPre] using poolLen
    · simpa only [serializeTxWithCpi, handler_readU64, TxSlotBundle.sPre, TxSlotBundle.dataPtr] using delay
  refine ⟨b.key 1, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq,
    by
      rw [pendEq, preShares]
      simpa only [serializeTxWithCpi, handler_readU64, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
        Fin.val_one] using pending,
    delayChain, accFrame, metaKey, ?_⟩
  rw [pendEq]
  change t.readU64 (AccountView.dataPtr (b.slotPtr 1) + InsRecOff.pendingWithdrawShares) = _
  rw [exactPending]
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, _, _, _, _, _, sliceEq, _⟩ := valid.parseStrict4_ok parsed
  rw [sliceEq] at ixLength ⊢
  have length : 9 ≤ ix.size := by
    change 9 ≤ (UInt64.ofNat ix.size).toNat at ixLength
    rw [UInt64.toNat_ofNat'] at ixLength
    exact Nat.le_trans ixLength (Nat.mod_le _ _)
  exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) length
/-- Successful close commits a retired receipt and frames every other account's owner and data. -/
theorem ins_close_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCloseReceipt ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 ∧
      byteArrayReadU32 a'.data 0 = MAGIC_CLOSED ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) := by
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, zero, effect⟩ :=
    ins_close_effect run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict2_bundle bounds parsed
  have own : accOwner b.sPre (b.slotPtr 0) = progId := by
    simp only [accOwner, serializeTxWithCpi, handler_readPubkey] at owned
    have idEq : readPubkey (serializeTx c metas signers ix progId) b.progIdPtr = progId := by
      simpa only [TxSlotBundle.progIdPtr, TxSlotBundle.specs] using
        serializeTx_progId_eq c metas signers ix progId bounds
    exact owned.trans idEq
  have mag : b.sPre.readU32 (b.dataPtr 0) = MAGIC_INS_RECPT := by
    simpa only [InsRecOff.magic, u64_add_0, serializeTxWithCpi, handler_readU32,
      TxSlotBundle.sPre, TxSlotBundle.dataPtr] using magic
  have lenPre : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = InsRecOff.size := by
    simpa only [TxSlotBundle.sPre, serializeTxWithCpi, handler_readU64] using len
  obtain ⟨a, old, ao, size, am, span⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) own lenPre mag
  have acct : b.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have recSpan : SpanValid (b.slotPtr 0) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 0) (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease]))
      (nd 0)
  have ownerSpan : SpanValid (b.slotPtr 1) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 1) (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease]))
      (nd 1)
  have ownerDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 1 + ABI.accLamportsOffset) 8 := by
    apply FrameAuto.slots_disjoint (i := 0) (j := 1)
      (FrameAuto.slot_data_span (nd 0) ?_)
      (FrameAuto.slot_subspan (nd 1) ?_) (by decide) (nd 0) (nd 1)
    · rw [acct, size]
      decide
    · change 72 + 8 ≤ 88 + (b.acct 1).data.size + 10240
      omega
  have recDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 0 + ABI.accLamportsOffset) 8 := by
    have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
    have lam := recSpan.field_noWrap (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 88)
    apply Or.inr
    change _ ≤ (AccountView.dataPtr (b.slotPtr 0)).toNat
    rw [lam.1, pd]
    change (b.slotPtr 0).toNat + 72 + 8 ≤ (b.slotPtr 0).toNat + 88
    omega
  obtain ⟨frame, closed⟩ := effect span recSpan ownerSpan ownerDisj recDisj
  let W := fun x => b.inDirtyDataSlots [0] x ∨
    inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x
  have dataSub {x} (hx : inSpan (b.dataPtr 0) InsRecOff.size x) : b.inDirtyDataSlots [0] x := by
    refine ⟨0, by simp, nd 0, hx.1, ?_⟩
    change x.toNat < (b.dataPtr 0).toNat + ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
    rw [acct, size]
    exact Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have full : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t W :=
    frame.weaken fun _ hit => hit.elim (fun h => Or.inl (dataSub h)) Or.inr
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [0]) (by
      intro i hi
      exact congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))).union
      ((TypedSimpleWire.lamports_avoid b (nd 1)).union (TypedSimpleWire.lamports_avoid b (nd 0)))
  have keep (x : Ptr) (hx : inSlotOwnerDataLen (b.slotPtr 0) x) : t.mem x = b.sPre.mem x := by
    apply frame x
    have info := b.slot_info (nd 0)
    have header := inSlotOwnerDataLen_sub_inSlotHeaderOrData (dataSize := a.data.size) hx
    have lo := inSlotHeaderOrData_ge_accLo info.1 (by simpa only [acct] using info.2.1) header
    have sep (i : Fin 2) := TypedSimpleWire.lamports_avoid b (nd i) (D := fun _ => False)
      0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) (b.hNonDup 0 (nd 0)) id x
      (by
        change inSlotHeaderOrData (b.slotPtr 0) (b.acct 0).data.size x
        rw [acct]
        exact header)
    rintro (stack | data | lam1 | lam0)
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide) lo) stack
    · have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0)
        (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      have h40 := recSpan.field_noWrap (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 88)
      have h80 := recSpan.field_noWrap (by decide : (80 : UInt64).toNat + (8 : UInt64).toNat ≤ 88)
      unfold inSlotOwnerDataLen inSpanNat at hx
      have add40 := h40.1
      have add80 := h80.1
      change (b.slotPtr 0 + 40).toNat = _ at add40
      change (b.slotPtr 0 + 80).toNat = _ at add80
      unfold inSpan at data
      rw [pd] at data
      change (b.slotPtr 0 + 40).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0 + 40).toNat + 32 ∨
        (b.slotPtr 0 + 80).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0 + 80).toNat + 8 at hx
      change (b.slotPtr 0 + 40).toNat = (b.slotPtr 0).toNat + 40 at add40
      change (b.slotPtr 0 + 80).toNat = (b.slotPtr 0).toNat + 80 at add80
      rcases hx with hx | hx
      · rw [add40] at hx
        omega
      · rw [add80] at hx
        omega
    · exact sep 1 lam1
    · exact sep 0 lam0
  have writable : metaIsWritable metas (b.key 0) = true := by
    apply (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp
    simpa only [TxSlotBundle.sPre, serializeTxWithCpi, handler_readU8, SvmState.readU8,
      Fin.val_zero] using writableGuard
  obtain ⟨a', post, _, _, _, _, _, read32, _⟩ := b.commitTx_dirty_readback t (nd 0) old writable
    (fun x hx => keep x (Or.inl hx)) (fun x hx => keep x (Or.inr hx))
  have fit : InsRecOff.shares.toNat + 8 ≤ a.data.size := by
    rw [size]
    decide
  have before := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId bounds
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) (b.hNonDup 0 (nd 0)) old InsRecOff.shares fit
  simp only [serializeTxWithCpi, handler_readU64] at zero
  have empty : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 := before.symm.trans zero
  have fit32 : 0 + 4 ≤ a.data.size := by
    rw [size]
    decide
  refine ⟨b.key 0, a, a', old, post, ao, size, am, empty, ?_, ?_⟩
  · simpa only [Fin.val_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsRecOff.magic] using
      (read32 0 fit32).trans closed
  · exact AgaveAuto.accountFrame_of_avoid bounds rfl full avoid

private theorem clean_receipt_iff {layout : ReceiptLayout} {progId pool rec k : Pubkey} {c c' : Chain}
    (sizePositive : 0 < layout.size)
    (frame : AgaveAuto.AccountFrame c c' (fun key => key = rec)) (clean : k ≠ rec) :
    isLiveReceiptFor layout progId pool c' k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨a', post, owner, size, magic, binding⟩
    cases old : c.accts k with
    | none =>
      have zero := (frame.absent k clean old a' post).2
      omega
    | some a =>
      obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      have eq := Option.some.inj (post.symm.trans hb)
      subst b
      exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
  · rintro ⟨a, old, owner, size, magic, binding⟩
    obtain ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    exact ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩

/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_queue_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat =
      byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat =
      byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat)
    (delayPositive : rec ∈ keys → insPendingOf c' rec ≠ 0 → insDelayOf c pool ≠ 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have live : InsRecBound progId (byteArrayReadPubkey a.data InsRecOff.pool.toNat) c rec :=
    ⟨a, old, owner, size, magic, rfl⟩
  have different := inv.poolLive.ne_receipt live
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = rec
    · subst k
      constructor
      · rintro ⟨b, hb, _, _, _, binding⟩
        have eq := Option.some.inj (post.symm.trans hb)
        subst b
        exact ⟨a, old, owner, size, magic, bindingEq.symm.trans binding⟩
      · rintro ⟨b, hb, _, _, _, binding⟩
        have eq := Option.some.inj (old.symm.trans hb)
        subst b
        exact ⟨a', post, ownerEq.trans owner, sizeEq.trans size, magicEq.trans magic,
          bindingEq.trans binding⟩
    · exact clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.poolLive
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present pool pa different hpa
  have poolData : (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa, AgaveAuto.acctOrEmpty_eq_of_lookup hpb]
    exact pbd
  have total : insTotalShares c' pool = insTotalShares c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) poolData
  have delay : insDelayOf c' pool = insDelayOf c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData
  have cleanData (k : Pubkey) (member : k ∈ keys) (clean : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨b, hb, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨d, hd, _, eq, _⟩ := frame.present k b clean hb
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb, AgaveAuto.acctOrEmpty_eq_of_lookup hd]
    exact eq
  have shares (k : Pubkey) (member : k ∈ keys) : insSharesOf c' k = insSharesOf c k := by
    by_cases eq : k = rec
    · subst k
      unfold insSharesOf
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, sharesEq]
    · exact congrArg (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat)
        (cleanData k member eq)
  have cleanPending (k : Pubkey) (member : k ∈ keys) (clean : k ≠ rec) :
      insPendingOf c' k = insPendingOf c k :=
    congrArg (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat)
      (cleanData k member clean)
  refine ⟨⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩, ⟨pb, hpb⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpb, pbo, po]
  · exact ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩
  · rw [total, show insSharesSum c' keys = insSharesSum c keys from sumMap_congr shares]
    exact inv.totalShares_eq
  · rw [total]
    exact inv.phase
  · intro k hk
    rw [shares k hk]
    by_cases eq : k = rec
    · subst k
      simpa only [insPendingOf, insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
        AgaveAuto.acctOrEmpty_eq_of_lookup post] using pending
    · rw [cleanPending k hk eq]
      exact inv.pending_le k hk
  · intro k hk hn
    rw [delay]
    by_cases eq : k = rec
    · subst k
      exact delayPositive hk hn
    · exact inv.pending_delay k hk ((cleanPending k hk eq) ▸ hn)

/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_cancel_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat =
      byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat =
      byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  apply ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq
    (by
      rw [pending]
      exact Nat.zero_le _) ?_ frame inv
  intro _ nonzero
  apply False.elim
  apply nonzero
  simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending]
  rfl

private theorem ins_seed_frame {s t : SvmState} {buf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64}
    (valid : buf.toNat + 176 ≤ 2 ^ 64)
    (run : InsuranceModule.writeInsPoolPdaSeedsD buf mk cd dl bump tag s = .ok () t) :
    memEqOutside t.mem s.mem (inSpanNat buf 176) ∧ MathSpecs.StackStep s t 0 ∧ t.cpiHandler = s.cpiHandler := by
  unfold InsuranceModule.writeInsPoolPdaSeedsD InsuranceModule.writeInsPoolPdaSeeds
    InsuranceModule.writeInsPoolPdaSeeds5 at run
  svm_symexec +split run
  all_goals
    constructor
    · svm_pres_close
    · constructor
      · exact hstack
      · first
        | solve
          | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
            rfl
        | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
          rfl

private theorem ins_allocate_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 312) (poolMem : SpanValid pool 256) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size mk cd delay bump tag s =
      .ok () t) :
    MemStackOr s t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) ∧ t.stackSp = s.stackSp - 312 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolLo := poolMem.1
  have poolHi : pool.toNat + 256 < 2 ^ 64 := poolMem.2
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  unfold InsuranceModule.systemAllocateInsPoolSigned at run
  svm_symexec run 4
  obtain ⟨⟨⟩, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s8, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, _, _, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s7.stackSp = buf := by
    rw [sp7, sp6, sp5, hs₄, hs₃, hs₂, hs₁]
    rfl
  have bufHi : buf.toNat + 312 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨sf8, st8, hc8⟩ := ins_seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s8.mem s7.mem (inSpanNat (buf + 128) 176) := sf8
  have prep : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := 256) ⟨poolLo, poolHi⟩)
    (fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close)
    orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 128 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have prog : inv.progKeyPtr = system.keyPtr := by
    change s8.readU64 buf = _
    exact (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  have dataPtr : inv.dataPtr = buf + 112 := by
    change s8.readU64 (buf + 24) = _
    exact (show s8.readU64 (buf + 24) = s7.readU64 (buf + 24) by svm_frame_close).trans dp7
  have dataLen : inv.dataLen = 12 := by
    change s8.readU64 (buf + 32) = _
    exact (show s8.readU64 (buf + 32) = s7.readU64 (buf + 32) by svm_frame_close).trans dl7
  have systemKey : readPubkey s8 system.keyPtr = systemProgId := by
    apply Eq.trans _ sysId
    apply prep.readPubkey_outside sysMem (by decide)
    intro x _ impossible
    exact impossible
  have systemInv : isSystemProgInv s8.mem inv :=
    (isSystemProgInv_iff_readPubkey s8 inv).mpr (prog ▸ systemKey)
  have handler : s8.cpiHandler = s.cpiHandler := by
    rw [hc8, hc7, hc6, hc5, hs₄, hs₃, hs₂, hs₁]
    rfl
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have canonical : defaultCpiHandler s8.mem inv = (0, proposed) := by
    rw [handler] at callback
    exact (policy.1 _ _ (Or.inr systemInv)).symm.trans callback
  simp only [u64_add_0] at hs₃
  have op : memReadU32 s8.mem inv.dataPtr = 8 := by
    rw [dataPtr, memReadU32_eq_readU32]
    svm_frame_close
  have space : memReadU64 s8.mem (inv.dataPtr + 4) = InsPoolOff.size := by
    rw [dataPtr, memReadU64_eq_readU64]
    svm_frame_close
  have decoded : inv.infos = [expectedCpiInfo s (buf + 56) pool] := infos
  obtain ⟨_, _, _, _, _, _, _, proposalFrame⟩ := defaultCpiHandler_systemAllocate_frame_ok
    s8.mem proposed inv _ [] systemInv (by
      rw [dataLen]
      decide) op decoded
    (by
      change (buf + 56 + 16).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith) (by
      change (pool + 72 + 8).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith) (by
      rw [space]
      have pd := dataPtr_toNat_of_lt (a := pool) (by omega)
      change (AccountView.dataPtr pool).toNat + 168 ≤ 2 ^ 64
      rw [pd]
      omega)
    canonical
  simp only [space, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] at proposalFrame
  have cpiFrame : MemStackOr s8 t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) := by
    intro x hx
    rw [writeback x]
    split
    · apply proposalFrame x
      rintro (scratch | length | data)
      · have low : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hx (Or.inl h))
        unfold inSpan at scratch
        have ptr : (buf + 72).toNat = buf.toNat + 72 := by svm_frame_arith
        rw [ptr] at scratch
        change _ ∧ x.toNat < buf.toNat + 72 + 8 at scratch
        omega
      · exact hx (Or.inr (Or.inl length))
      · exact hx (Or.inr (Or.inr data))
    · rfl
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have sp8 : s8.stackSp = s7.stackSp := by
    apply UInt64.toNat_inj.mp
    exact Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1)
  refine ⟨MemStackOr.stack_then prep cpiFrame, ?_, metadata.2.2.2.2.2.2.2.2.trans handler⟩
  rw [metadata.1, sp8, sp7Eq, hbuf]


private theorem ins_assign_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd newOwner : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 336) (poolMem : SpanValid pool 88) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAssignInsPoolSigned system pool newOwner mk cd delay bump tag s =
      .ok () t) :
    MemStackOr s t (inSpan pool.ownerPtr 32) ∧ t.stackSp = s.stackSp - 336 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolLo := poolMem.1
  have poolHi : pool.toNat + 88 < 2 ^ 64 := poolMem.2
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  unfold InsuranceModule.systemAssignInsPoolSigned at run
  svm_symexec run 4
  have sp4 := PeelFrameAuto.pubkeyCopy_stackSp hcopy
  have hc4 : s₄.cpiHandler = s₃.cpiHandler := by
    cases hcopy
    rfl
  obtain ⟨⟨⟩, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s8, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, _, _, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s7.stackSp = buf := by
    rw [sp7, sp6, sp5, sp4, hs₃, hs₂, hs₁]
    rfl
  have bufHi : buf.toNat + 336 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨sf8, st8, hc8⟩ := ins_seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s8.mem s7.mem (inSpanNat (buf + 152) 176) := sf8
  have prep : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := 88) ⟨poolLo, poolHi⟩)
    (fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close)
    orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 152 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have prog : inv.progKeyPtr = system.keyPtr := by
    change s8.readU64 buf = _
    exact (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  have dataPtr : inv.dataPtr = buf + 112 := by
    change s8.readU64 (buf + 24) = _
    exact (show s8.readU64 (buf + 24) = s7.readU64 (buf + 24) by svm_frame_close).trans dp7
  have dataLen : inv.dataLen = 36 := by
    change s8.readU64 (buf + 32) = _
    exact (show s8.readU64 (buf + 32) = s7.readU64 (buf + 32) by svm_frame_close).trans dl7
  have systemKey : readPubkey s8 system.keyPtr = systemProgId := by
    apply Eq.trans _ sysId
    apply prep.readPubkey_outside sysMem (by decide)
    intro x _ impossible
    exact impossible
  have systemInv : isSystemProgInv s8.mem inv :=
    (isSystemProgInv_iff_readPubkey s8 inv).mpr (prog ▸ systemKey)
  have handler : s8.cpiHandler = s.cpiHandler := by
    rw [hc8, hc7, hc6, hc5, hc4, hs₃, hs₂, hs₁]
    rfl
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have canonical : defaultCpiHandler s8.mem inv = (0, proposed) := by
    rw [handler] at callback
    exact (policy.1 _ _ (Or.inr systemInv)).symm.trans callback
  simp only [u64_add_0] at hs₃
  have op : memReadU32 s8.mem inv.dataPtr = 1 := by
    rw [dataPtr, memReadU32_eq_readU32]
    svm_frame_close
  have decoded : inv.infos = [expectedCpiInfo s (buf + 56) pool] := infos
  have assigned := defaultCpiHandler_systemAssign_exact_ok s8.mem proposed inv _ [] systemInv
    (by
      rw [dataLen]
      decide) op decoded canonical
  have proposalFrame : memEqOutside proposed s8.mem (inSpanNat pool.ownerPtr 32) := by
    rcases assigned with same | changed
    · rw [same.2]
      exact fun _ _ => rfl
    · exact changed.2.2.2.2 (by
        have ptr := sysMem.2
        have owner := poolMem.field_noWrap (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 88)
        exact owner.2.1)
  have cpiFrame : MemStackOr s8 t (inSpan pool.ownerPtr 32) := by
    intro x hx
    rw [writeback x]
    split
    · exact proposalFrame x (fun hit => hx (Or.inr hit))
    · rfl
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have sp8 : s8.stackSp = s7.stackSp := by
    apply UInt64.toNat_inj.mp
    exact Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1)
  refine ⟨MemStackOr.stack_then prep cpiFrame, ?_, metadata.2.2.2.2.2.2.2.2.trans handler⟩
  rw [metadata.1, sp8, sp7Eq, hbuf]


private theorem optional_u64 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (run : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, (SvmPeel.bind_loadU64_ok run)⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩

private theorem optional_u8 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt8 → SolanaM β} {r : β}
    (run : (if cond then loadU8 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, (SvmPeel.bind_loadU8_ok run)⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩

private def ins_fill (pool market dex mint core : AccountView) (bump kind : UInt8)
    (cooldown delay marketId : UInt64) : SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cooldown
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots delay
  storeU64 data InsPoolOff.marketId marketId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0

private theorem ins_fill_frame {pool market dex mint core : AccountView} {bump kind : UInt8}
    {cooldown delay marketId : UInt64} {s t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size)
    (run : ins_fill pool market dex mint core bump kind cooldown delay marketId s = .ok () t) :
    MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧
      t.readU32 (pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold ins_fill at run
  svm_symexec run
  constructor
  · svm_pres_close
  · svm_pres_close

private theorem ins_init_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleInitPool input s = .ok () t) :
    ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      ∃ (delay : UInt64) (kind : UInt8) (top allocated assigned : SvmState),
        (if s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10) then
          CPI.systemTransfer system payer pool
            (s.readU64 (ix.ptr + 10) - s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () top
        else top = s) ∧
        InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
        InsuranceModule.systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧
        ins_fill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
          (s.readU64 (ix.ptr + 2)) delay (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  obtain ⟨delay, run⟩ := optional_u64 run
  obtain ⟨kind, run⟩ := optional_u8 run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg,
    hreq_10, delay, kind, ?_⟩
  split at run
  · rename_i hc
    obtain ⟨⟨⟩, top, transfer, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨top, allocated, assigned, by simpa only [hc, ite_true] using transfer, allocate, assign, fill⟩
  · rename_i hc
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨s, allocated, assigned, by simp only [hc, ite_false], allocate, assign, fill⟩

private theorem strict7_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool payer market dex mint core system : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok
        (pool, payer, market, dex, mint, core, system, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 7,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ payer = b.slotPtr 1 ∧ system = b.slotPtr 6 := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    valid.parseStrict7_ok parsed
  let b : TxSlotBundle c metas signers ix progId 7 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2
      · simpa only [eq] using nd3
      · simpa only [eq] using nd4
      · simpa only [eq] using nd5
      · simpa only [eq] using nd6 }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩

private theorem init_key_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 7) (nd : ∀ i, b.nonDup i = true)
    {s u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) :
    accKey u (b.slotPtr 6) = accKey s (b.slotPtr 6) := by
  have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
  have valid := (b.slot_spanValid (nd 6)).2
  have read := kept.readPubkey valid (off := ABI.accKeyOffset) (by
    change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
    have sz := (b.slot_info (nd 6)).2.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)
  exact read.symm

private theorem ins_init_commit_effect {progId trackedPool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧
      (¬ InsRecBound progId trackedPool (commitTx c metas signers t) fresh) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = fresh) := by
  obtain ⟨pool, payer, market, dex, mint, core, system, slice, pid, parsed, writableGuard, sysId, empty,
    delay, kind, top, allocated, assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict7_bundle bounds parsed
  let s := serializeTxWithCpi c metas signers ix progId hCpi
  have room : MathSpecs.StackRoom s 848 := ⟨by
    change 848 ≤ STACK_MEM_HI.toNat
    decide, Nat.le_refl _⟩
  have header (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)) (nd i)
  have poolMem : SpanValid (b.slotPtr 0) 256 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 0) (by
      change 256 ≤ 88 + (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid
    (FrameAuto.slot_data_span (b := b) (i := 0) (nd 0) (by
      change 168 ≤ (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have systemLo := (b.slot_info (nd 6)).1
  have payerLo := (b.slot_info (nd 1)).1
  have poolLo := (b.slot_info (nd 0)).1
  have topEffect : MemStackOr s top (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) ∧ MathSpecs.StackRoom top 648 ∧
      top.cpiHandler = hCpi := by
    split at topup
    · obtain ⟨stackEq, hc, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok policy rfl
        (Nat.le_trans (by decide) room.1) room.2 systemLo (Nat.le_of_lt (header 6).2) sysId payerLo
        (Nat.le_of_lt (header 1).2) poolLo (Nat.le_of_lt (header 0).2) (by
          exact FrameAuto.slots_disjoint (FrameAuto.slot_subspan (nd 1) (by
            change 72 + 8 ≤ 88 + (b.acct 1).data.size + 10240
            omega)) (FrameAuto.slot_subspan (nd 0) (by
            change 72 + 8 ≤ 88 + (b.acct 0).data.size + 10240
            omega)) (by decide) (nd 1) (nd 0)) topup
      refine ⟨fr, ?_, hc⟩
      unfold MathSpecs.StackRoom
      rw [stackEq]
      have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 200) (by
        change 200 ≤ s.stackSp.toNat
        exact Nat.le_trans (by decide) room.1)
      constructor
      · rw [sub]
        change 648 ≤ STACK_MEM_HI.toNat - 200
        decide
      · rw [sub]
        exact Nat.le_trans (Nat.sub_le _ _) room.2
    · subst top
      exact ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, rfl⟩
  obtain ⟨topFrame, topRoom, topHandler⟩ := topEffect
  have lamDirty (i : Fin 7) (hi : i.val ∈ [0, 1]) {x : Ptr}
      (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) : b.inDirtySlots [0, 1] x := by
    refine ⟨i, hi, nd i, ?_⟩
    have within := FrameAuto.slot_subspan (b := b) (i := i) (w := 8) (off := ABI.accLamportsOffset)
      (nd i) (by
        change 72 + 8 ≤ 88 + (b.acct i).data.size + 10240
        omega)
    unfold FrameAuto.WithinSlot FrameAuto.slotSize at within
    exact ⟨Nat.le_trans within.1 hx.1, Nat.lt_of_lt_of_le hx.2 within.2⟩
  have topDirty : MemStackOr s top (b.inDirtySlots [0, 1]) := topFrame.weaken fun _ hit =>
    hit.elim (fun h => lamDirty 1 (by decide) h) (fun h => lamDirty 0 (by decide) h)
  have sysTop := (init_key_frame b nd topDirty).trans sysId
  have polTop : CpiPolicyAgave progId top.cpiHandler := topHandler ▸ policy
  obtain ⟨allocFrame, allocSp, allocHandler⟩ := ins_allocate_frame polTop
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ poolMem (header 6) sysTop allocate
  have slot0Sub {x : Ptr} (hx : inSpan (b.slotPtr 0) 256 x) : b.inDirtySlots [0] x := by
    refine ⟨0, by decide, nd 0, hx.1, ?_⟩
    exact Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by
      change 256 ≤ 88 + (b.acct 0).data.size + 10240
      omega) _)
  have allocateDirty : MemStackOr top allocated (b.inDirtySlots [0]) := by
    apply allocFrame.weaken
    intro x hit
    apply slot0Sub
    rcases hit with length | data
    · exact poolMem.inSpan_sub (by decide : ABI.accDataLenOffset.toNat + (8 : UInt64).toNat ≤ 256) length
    · have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 256
      change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 168 at data
      change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
      omega
  have beforeAssign := topDirty.trans_same (allocateDirty.weaken fun _ hit => by
    obtain ⟨i, hi, ni, hx⟩ := hit
    exact ⟨i, (by simpa only [List.mem_singleton.mp hi] using (by decide : 0 ∈ [0, 1])), ni, hx⟩)
  have sysAllocated := (init_key_frame b nd beforeAssign).trans sysId
  have topLo := topRoom.1
  have topHi := topRoom.2
  have allocRoom : MathSpecs.StackRoom allocated 336 := by
    unfold MathSpecs.StackRoom
    rw [allocSp]
    have sub := u64_sub_toNat_noWrap (a := top.stackSp) (b := 312) (by
      change 312 ≤ top.stackSp.toNat
      omega)
    constructor
    · rw [sub]
      change 336 ≤ top.stackSp.toNat - 312
      omega
    · rw [sub]
      exact Nat.le_trans (Nat.sub_le _ _) topRoom.2
  have polAllocated : CpiPolicyAgave progId allocated.cpiHandler := (allocHandler.trans topHandler) ▸ policy
  obtain ⟨assignFrame, _, _⟩ := ins_assign_frame polAllocated allocRoom (header 0) (header 6)
    sysAllocated assign
  have assignDirty : MemStackOr allocated assigned (b.inDirtySlots [0]) := assignFrame.weaken fun _ hit =>
    slot0Sub (poolMem.inSpan_sub (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 256) hit)
  obtain ⟨fillFrame, magic⟩ := ins_fill_frame poolData fill
  have fillDirty : MemStackOr assigned t (b.inDirtySlots [0]) := by
    apply fillFrame.weaken
    intro x hit
    refine ⟨0, by decide, nd 0, ?_⟩
    have within := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
      (by
        change 168 ≤ (b.acct 0).data.size + 10240
        omega)
    unfold FrameAuto.WithinSlot FrameAuto.slotSize at within
    exact ⟨Nat.le_trans within.1 hit.1, Nat.lt_of_lt_of_le hit.2 within.2⟩
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have topW : MemStackOr s top W := topFrame.weaken fun _ hit => hit.elim Or.inr (fun h => Or.inl (by
    exact slot0Sub (poolMem.inSpan_sub
      (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 256) h)))
  have allFrame : MemStackOr s t W := ((topW.trans_same
    (allocateDirty.weaken fun _ => Or.inl)).trans_same
    (assignDirty.weaken fun _ => Or.inl)).trans_same (fillDirty.weaken fun _ => Or.inl)
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := [0]) (by
      intro i hi
      exact congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))).union
      (TypedSimpleWire.lamports_avoid b (nd 1))
  have writable : metaIsWritable metas (b.key 0) = true := by
    apply (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp
    simpa only [TxSlotBundle.sPre, serializeTxWithCpi, handler_readU8, SvmState.readU8,
      Fin.val_zero] using writableGuard
  have initialSize : (b.acct 0).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have sizeBound := bounds.2.1 (b.accMeta 0)
      (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at sizeBound
    have natLen := congrArg UInt64.toNat empty
    simp only [serializeTxWithCpi, handler_readU64] at natLen
    change (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 0 at natLen
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
    exact natLen
  refine ⟨b.key 0, initialSize, ?_, AgaveAuto.accountFrame_of_avoid bounds rfl allFrame avoid⟩
  rintro ⟨a, post, _, size, receiptMagic, _⟩
  have read := commitTx_slot_readU32 c metas signers t
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl (b.hNonDup 0 (nd 0)) writable post
    0 (by
      rw [size]
      decide) (by
      change (b.dataPtr 0).toNat + a.data.size < 2 ^ 64
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : insReceiptLayout.size ≤
        InsPoolOff.size.toNat) _) poolData.2)
  have poolMagic : byteArrayReadU32 a.data 0 = MAGIC_INS_POOL := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using read.trans magic
  rw [poolMagic] at receiptMagic
  exact (by decide : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT) receiptMagic


/-- Initializing an empty account frames every pre-existing live pool and receipt. -/
theorem ins_init_ledger {progId pool fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (empty : (c.acctOrEmpty fresh).data.size = 0)
    (noReceipt : ¬ InsRecBound progId pool c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead c' := by
  have notReceipt : ¬ InsRecBound progId pool c fresh := by
    rintro ⟨a, old, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
    contradiction
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = fresh
    · subst k
      exact iff_of_false noReceipt notReceipt
    · exact clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.poolLive
  have different : pool ≠ fresh := by
    intro eq
    subst fresh
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa] at empty
    change pa.data.size = InsPoolOff.size.toNat at ps
    rw [empty] at ps
    contradiction
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present pool pa different hpa
  have poolData : (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa, AgaveAuto.acctOrEmpty_eq_of_lookup hpb]
    exact pbd
  have total : insTotalShares c' pool = insTotalShares c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) poolData
  have delay : insDelayOf c' pool = insDelayOf c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData
  have receiptData (k : Pubkey) (member : k ∈ keys) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have neq : k ≠ fresh := by
      intro eq
      exact notReceipt (eq ▸ inv.receipts.sound k member)
    obtain ⟨a, old, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨b, post, _, same, _⟩ := frame.present k a neq old
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact same
  have shares (k : Pubkey) (member : k ∈ keys) : insSharesOf c' k = insSharesOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat) (receiptData k member)
  have pending (k : Pubkey) (member : k ∈ keys) : insPendingOf c' k = insPendingOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat) (receiptData k member)
  refine ⟨⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩, ⟨pb, hpb⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpb, pbo, po]
  · exact ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩
  · rw [total, show insSharesSum c' keys = insSharesSum c keys from sumMap_congr shares]
    exact inv.totalShares_eq
  · rw [total]
    exact inv.phase
  · intro k hk
    rw [pending k hk, shares k hk]
    exact inv.pending_le k hk
  · intro k hk nonzero
    rw [delay]
    exact inv.pending_delay k hk ((pending k hk) ▸ nonzero)

/-- Successful dispatch of opcode 0 reaches exactly the initialization handler. -/
theorem ins_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleInitPool input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Op 0 leaves every existing pool ledger intact, with the same keys and exact dead shares. -/
theorem ins_compiled_init_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := ins_dispatch_init_run parsed read run
    obtain ⟨fresh, empty, noReceipt, frame⟩ := ins_init_commit_effect (trackedPool := pool) bounds policy selected
    exact ins_init_ledger empty noReceipt frame inv

private theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (zero : f k = 0) : ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a tail ih =>
    by_cases eq : a = k
    · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, zero, Nat.zero_add, ih]
    · have neq : (a != k) = true := by simpa using eq
      simp only [List.filter_cons, neq, ite_true, List.map_cons, List.sum_cons, ih]

/-- Closing a zero-share receipt removes exactly that key and keeps the exact dead-share amount. -/
theorem ins_close_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (zero : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0)
    (closed : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool (keys.filter (fun x => x != rec)) dead c' ∧
      (byteArrayReadPubkey a.data InsRecOff.pool.toNat ≠ pool →
        keys.filter (fun x => x != rec) = keys) := by
  have live : InsRecBound progId (byteArrayReadPubkey a.data InsRecOff.pool.toNat) c rec :=
    ⟨a, old, owner, size, magic, rfl⟩
  have different := inv.poolLive.ne_receipt live
  have retired : ¬ InsRecBound progId pool c' rec := by
    rintro ⟨b, hb, _, _, magic, _⟩
    have eq := Option.some.inj (post.symm.trans hb)
    subst b
    rw [closed] at magic
    exact (by decide : MAGIC_CLOSED ≠ MAGIC_INS_RECPT) magic
  have enumeration := inv.receipts.close retired
    (fun k clean => clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame clean)
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.poolLive
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present pool pa different hpa
  have poolData : (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa, AgaveAuto.acctOrEmpty_eq_of_lookup hpb]
    exact pbd
  have total : insTotalShares c' pool = insTotalShares c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) poolData
  have delay : insDelayOf c' pool = insDelayOf c pool := congrArg
    (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData
  have cleanData (k : Pubkey) (member : k ∈ keys.filter (fun x => x != rec)) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨mem, neq⟩ := List.mem_filter.mp member
    obtain ⟨b, hb, _, _, _, _⟩ := inv.receipts.sound k mem
    obtain ⟨d, hd, _, eq, _⟩ := frame.present k b (by simpa using neq) hb
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb, AgaveAuto.acctOrEmpty_eq_of_lookup hd]
    exact eq
  have shares (k : Pubkey) (member : k ∈ keys.filter (fun x => x != rec)) :
      insSharesOf c' k = insSharesOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat) (cleanData k member)
  have pending (k : Pubkey) (member : k ∈ keys.filter (fun x => x != rec)) :
      insPendingOf c' k = insPendingOf c k := congrArg
    (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat) (cleanData k member)
  have zeroShares : insSharesOf c rec = 0 := by
    simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero]
    rfl
  constructor
  · refine ⟨enumeration, ⟨pb, hpb⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpb, pbo, po]
    · exact ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩
    · rw [total, show insSharesSum c' (keys.filter (fun x => x != rec)) =
          insSharesSum c (keys.filter (fun x => x != rec)) from sumMap_congr shares]
      rw [show insSharesSum c (keys.filter (fun x => x != rec)) = insSharesSum c keys from
        sumMap_filter_zero zeroShares]
      exact inv.totalShares_eq
    · rw [total]
      exact inv.phase
    · intro k member
      rw [pending k member, shares k member]
      exact inv.pending_le k (List.mem_filter.mp member).1
    · intro k member nonzero
      rw [delay]
      exact inv.pending_delay k (List.mem_filter.mp member).1 ((pending k member) ▸ nonzero)
  · intro otherPool
    apply List.filter_eq_self.mpr
    intro k member
    have neq : k ≠ rec := by
      intro eq
      subst k
      obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec member
      have same := Option.some.inj (old.symm.trans hb)
      subst b
      exact otherPool binding
    simpa using neq

/-- Successful dispatch of opcode 3 reaches exactly the close handler. -/
theorem ins_dispatch_close_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 3) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCloseReceipt input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Op 3 preserves the ledger, removing only a successfully closed zero-share receipt. -/
theorem ins_compiled_close_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', (keys' = keys ∨ ∃ rec, insSharesOf c rec = 0 ∧
      keys' = keys.filter (fun x => x != rec) ∧ (¬ InsRecBound progId pool c rec → keys' = keys)) ∧
      InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact ⟨keys, Or.inl rfl, inv⟩
  | ok result t =>
    cases result
    have selected := ins_dispatch_close_run parsed read run
    obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ :=
      ins_close_commit_effect bounds selected
    obtain ⟨ledger, other⟩ := ins_close_ledger old post owner size magic zero closed frame inv
    refine ⟨_, Or.inr ⟨rec, ?_, rfl, ?_⟩, ledger⟩
    · simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero]
      rfl
    · intro absent
      apply other
      intro binding
      exact absent ⟨a, old, owner, size, magic, binding⟩

/-- Successful dispatch of opcode 5 reaches exactly the cancellation handler. -/
theorem ins_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCancelWithdraw input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Op 5 preserves the complete share ledger, with the same keys and exact dead-share slack. -/
theorem ins_compiled_cancel_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := ins_dispatch_cancel_run parsed read run
    obtain ⟨rec, a, a', old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
      sharesEq, pending, frame, _⟩ := ins_cancel_commit_effect bounds selected
    exact ins_cancel_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending frame inv

/-- Successful dispatch of opcode 4 reaches exactly the request handler. -/
theorem ins_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleRequestWithdraw input s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

private theorem peek_readonly {input : Ptr} {s t : SvmState} {v : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok v t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl

/-- Op 4 preserves every pool ledger with exactly the same keys and dead-share slack. -/
theorem ins_compiled_request_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := ins_dispatch_request_run parsed read run
    obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
    have same := peek_readonly peek
    subst u
    obtain ⟨rec, a, a', old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
      sharesEq, pending, delay, frame, _, _⟩ := ins_request_commit_effect bounds handler
    apply ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending
      ?_ frame inv
    intro bound _
    have binding : byteArrayReadPubkey a.data InsRecOff.pool.toNat = pool := by
      obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec bound
      have eq := Option.some.inj (old.symm.trans hb)
      subst b
      exact binding
    rw [binding] at delay
    exact Nat.ne_of_gt delay

/-- The strict compiled-step relation admits cancellation and invalid instructions,
    and both preserve the ledger with exactly the same keys and dead-share amount. -/
theorem ins_noSelf_cancel_or_invalid_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (tokenDistinct : progId ≠ splTokenProgId)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let c' := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    InsCompiledStepNoSelf progId c c' ∧ InsShareLedgerInv progId pool keys dead c' := by
  refine ⟨.execute c metas signers ix hCpi bounds env tokenDistinct, ?_⟩
  rcases opcode with short | cancel | unsupported
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  · by_cases short : ix.size = 0
    · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
      exact inv
    · exact ins_compiled_cancel_preserves bounds (by omega) cancel inv
  · rw [ins_compiled_invalid_eq bounds (Or.inr unsupported)]
    exact inv

/-- Commit frames give exact aggregate queue accounting, including targets outside the tracked pool. -/
theorem insPendingSum_accountFrame {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {rec : Pubkey}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec)) :
    insPendingSum c' keys + (if rec ∈ keys then insPendingOf c rec else 0) =
      insPendingSum c keys + (if rec ∈ keys then insPendingOf c' rec else 0) := by
  apply insPendingSum_delta inv.receipts.nodup
  intro k hk different
  obtain ⟨a, old, _⟩ := inv.receipts.sound k hk
  obtain ⟨b, post, _, data, _⟩ := frame.present k a different old
  unfold insPendingOf
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, data]

/-- A queue account frame preserves every other account's interpreted pending word. -/
theorem insPendingOf_accountFrame {c post : Chain} {rec k : Pubkey}
    (frame : AgaveAuto.AccountFrame c post (fun x => x = rec)) (different : k ≠ rec) :
    insPendingOf post k = insPendingOf c k := by
  cases old : c.accts k with
  | some a =>
    obtain ⟨a', lookup, _, data, _⟩ := frame.present k a different old
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
      AgaveAuto.acctOrEmpty_eq_of_lookup lookup, data]
  | none =>
    cases lookup : post.accts k with
    | none => simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
    | some a =>
      have empty := (frame.absent k different old a lookup).2
      simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
      simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead, empty]

/-- Initialization frames every listed receipt, so the aggregate queue is unchanged. -/
theorem ins_compiled_init_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys =
      insPendingSum c keys := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => rfl
  | ok result t =>
    cases result
    obtain ⟨fresh, empty, _, frame⟩ :=
      ins_init_commit_effect (trackedPool := pool) bounds policy (ins_dispatch_init_run parsed read run)
    apply sumMap_congr
    intro k member
    apply insPendingOf_accountFrame frame
    intro eq
    obtain ⟨a, old, _, size, _⟩ := inv.receipts.sound k member
    rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
    contradiction

/-- Close removes a zero-pending receipt and preserves the aggregate on the remaining keys. -/
theorem ins_compiled_close_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys' =
        insPendingSum c keys := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact ⟨keys, inv, rfl⟩
  | ok result t =>
    cases result
    obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ :=
      ins_close_commit_effect bounds (ins_dispatch_close_run parsed read run)
    have ledger := (ins_close_ledger old post owner size magic zero closed frame inv).1
    refine ⟨keys.filter (fun x => x != rec), ledger, ?_⟩
    have clean : insPendingSum (commitTx c metas signers t) (keys.filter (fun x => x != rec)) =
        insPendingSum c (keys.filter (fun x => x != rec)) := by
      apply sumMap_congr
      intro k member
      apply insPendingOf_accountFrame frame
      exact bne_iff_ne.mp (List.mem_filter.mp member).2
    rw [clean]
    by_cases member : rec ∈ keys
    · have shares : insSharesOf c rec = 0 := by
        simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero, UInt64.reduceToNat]
      have pending : insPendingOf c rec = 0 := Nat.eq_zero_of_le_zero (shares ▸ inv.pending_le rec member)
      exact sumMap_filter_zero pending
    · have same : keys.filter (fun x => x != rec) = keys := by
        apply List.filter_eq_self.mpr
        intro k hk
        exact bne_iff_ne.mpr (fun eq => member (eq ▸ hk))
      rw [same]

/-- Successful requests bind the actual receipt and the exact instruction amount, including other pools. -/
theorem ins_compiled_request_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {kind : UInt8} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[1]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
        insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, _, _, frame, target, amount⟩ :=
    ins_request_commit_effect bounds run
  have exactAmount : insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, amount]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, exactAmount, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [exactAmount] using insPendingSum_accountFrame inv frame

/-- Successful cancellation binds metadata slot zero and removes exactly its old pending amount. -/
theorem ins_compiled_cancel_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[0]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = 0 ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys +
        (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) = insPendingSum c keys := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, pending, frame, target⟩ :=
    ins_cancel_commit_effect bounds run
  have zero : insPendingOf (commitTx c metas signers t) receiptKey = 0 := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending, UInt64.reduceToNat]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, zero, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [zero, ite_self, Nat.add_zero] using insPendingSum_accountFrame inv frame

/-- Request dispatch either rolls back completely or satisfies exact target and amount accounting. -/
theorem ins_compiled_request_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        insPendingOf post receiptKey = (byteArrayReadU64 ix 1).toNat ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact ⟨rfl, rfl⟩
  | ok result t =>
    cases result
    have selected := ins_dispatch_request_run parsed read run
    obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
    have same := peek_readonly peek
    subst u
    exact ins_compiled_request_pendingSum bounds handler inv

/-- Cancellation dispatch either rolls back or clears the actual target, framing every other word. -/
theorem ins_compiled_cancel_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some receiptKey ∧ insPendingOf post receiptKey = 0 ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact ⟨rfl, rfl⟩
  | ok result t =>
    cases result
    exact ins_compiled_cancel_pendingSum bounds (ins_dispatch_cancel_run parsed read run) inv

/-- Slot ticks and other account frames preserve the complete aggregate queue. -/
theorem ins_frame_pendingSum {c c' : Chain} (accounts : c'.accts = c.accts) (keys : List Pubkey) :
    insPendingSum c' keys = insPendingSum c keys := by
  apply sumMap_congr
  intro k _
  unfold insPendingOf Chain.acctOrEmpty
  rw [accounts]

/-- Non-owner external transactions preserve every enumerated pending word and hence their sum. -/
theorem ins_external_pendingSum {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : InsShareLedgerInv progId pool keys dead c) : insPendingSum c' keys = insPendingSum c keys := by
  apply sumMap_congr
  intro k hk
  obtain ⟨a, old, owner, _⟩ := inv.receipts.sound k hk
  have own : (c.acctOrEmpty k).owner = progId := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
    exact owner
  have data := (external_owned_data different run own ⟨a, old⟩).2
  exact congrArg (fun d => (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat) data

/-- A nonzero supply cannot return to the virgin phase while exact dead shares
    remain fixed and the complete live receipt sum is nonnegative. -/
theorem deadPhase_supply_positive {minimum total dead : Nat}
    (phase : DeadPhase minimum total dead)
    (totalPositive : 0 < total) : minimum ≤ dead := by
  rcases phase with virgin | fixed
  · omega
  · exact fixed

/-- Once the dead-share amount is fixed, no burn covered by live shares can
    reduce the supply below that amount. -/
theorem covered_burn_keeps_dead {total live dead burn : Nat}
    (supply : total = live + dead) (covered : burn ≤ live) :
    total - burn = (live - burn) + dead := by
  omega

/-! ### Shared Cross-Tower CPI Frame, Readback, and External-Assignment Helpers -/

theorem zeroWords_linked (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs :=
  ((LeanSVM.Verify.LinkedCpiAuto.SwapCpiFree.zeroWords base off count).preserves_cfg run).2

theorem cpi_noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := b.slot_info nd
  have mems (a : AccountView) (ha : a ∈ views) : WireAuto.CpiBufAuto.inAccMem a 88 := by
    obtain ⟨i, ndi, rfl⟩ := mapped a ha
    exact (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1
    (fun a ha => CpiInvokeAuto.AccWindow.of_inAccMem (mems a ha))
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := b.slot_info ndi
  have hdrI := b.slot_hdr_info_of_unchanged ndi (headers i ndi)
  have mi := mems (b.slotPtr i.val) ha
  have ai := CpiInvokeAuto.AccWindow.field_addrs mi
  have point := inside x hx
  have j40 : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
    have := slotJ.2.1
    omega
  have j80 : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
    have := slotJ.2.1
    omega
  have jData : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 := by
    apply dataPtr_toNat_of_lt
    have := slotJ.2.1
    omega
  have loc : (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size := by
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := slotI.2.1
      omega), ai.2.2.2]
    exact slotI.2.1
  right
  by_cases eq : i = j
  · subst i
    have notOwned' := wire.not_owned_of_accOwner hi (CpiInvokeAuto.AccWindow.of_inAccMem mi)
      programWindow notOwned
    refine ⟨?_, Or.inl ⟨notOwned', direct⟩⟩
    rw [ai.1]
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  · have separate := TxCommitFrame.slotDisjoint (b := b) eq ndi nd
    rcases separate with before | after
    · exact CpiInvokeAuto.AccWindow.disjoint_above mi dataBound (by
        rw [ai.2.2.2]
        change (b.slotPtr i.val).toNat + 88 +
          (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat
        rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := slotI.2.1
          omega)]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact CpiInvokeAuto.AccWindow.disjoint_below mi (by
        change x.toNat < (b.slotPtr i.val).toNat
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))

theorem cpi_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := b.slot_info nd
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have mem : WireAuto.CpiBufAuto.inAccMem (b.slotPtr j.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot nd).mono (by omega)
  have addrs := CpiInvokeAuto.AccWindow.field_addrs mem
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have ownedFrame {p len : Ptr} (valid : SpanValid p len)
      (inside : ∀ x, inSpan p len x →
        inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
      AccMemUnchanged s t p len :=
    cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct valid inside
  have ownerNat : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := addrs.2.1
  have lengthNat : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using addrs.2.2.1
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 := by
    unfold SpanValid
    rw [ownerNat]
    exact ⟨Nat.le_trans mem.1 (Nat.le_add_right _ _), by
      change (b.slotPtr j.val).toNat + 40 + 32 < 2 ^ 64
      have := slot.2.1
      omega⟩
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 := by
    unfold SpanValid
    rw [lengthNat]
    exact ⟨Nat.le_trans mem.1 (Nat.le_add_right _ _), by
      change (b.slotPtr j.val).toNat + 80 + 8 < 2 ^ 64
      have := slot.2.1
      omega⟩
  have ownerFrame := ownedFrame ownerSpan (fun _ hx => Or.inl hx)
  have lengthFrame := ownedFrame lengthSpan (fun _ hx => Or.inr (Or.inl hx))
  have dataFrame := ownedFrame (b.slot_spanValid nd).1 (by
    intro x hx
    right
    right
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr j.val).toNat + (b.acct j).data.size
    simpa only [inSpan, sizeNat] using hx)
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_, dataFrame⟩
  · have eq := (ownerFrame.readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := (lengthFrame.readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]

theorem cpi_info_member (s : SvmState) (p : Ptr) (views : List AccountView)
    {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons v vs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p, List.mem_cons_self⟩
    · obtain ⟨q, found⟩ := ih (p + 56) tail
      exact ⟨q, List.mem_cons_of_mem _ found⟩

theorem cpi_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (signed : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange n).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi (by
    intro a ha p wr
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := by
      intro same
      subst i
      obtain ⟨q, found⟩ := cpi_info_member s call.infosPtr views ha
      rw [← wire.infos] at found
      rw [eq] at found wr
      exact readonly q found wr
    refine ⟨i, ?_, nd, eq, ?_⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩
    · rw [eq]
      exact (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1)
  have clean : j.val ∉ dirty := by
    intro member
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := b.slot_info writable.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := by
    apply (headers j writable.1).trans
    intro x hit
    apply full x
    simp only [inSpan, len]
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
      change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
      omega)⟩
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩

theorem receipt_bound_frame {layout : ReceiptLayout} {progId pool k : Pubkey} {c post : Chain}
    (pos : 0 < layout.size)
    (present : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    isLiveReceiptFor layout progId pool post k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      omega
    | some a =>
      obtain ⟨d, hd, owner, data⟩ := present a old
      have eq := Option.some.inj (hb.symm.trans hd)
      subst d
      exact ⟨a, old, owner ▸ bo, data ▸ bs, data ▸ bm, data ▸ bv⟩
  · rintro ⟨a, ha, ao, az, am, av⟩
    obtain ⟨b, hb, bo, bd⟩ := present a ha
    exact ⟨b, hb, bo.trans ao, bd ▸ az, bd ▸ am, bd ▸ av⟩

theorem cpi_other_accounts {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (s0 s1 : Fin n) {s t : SvmState}
    (pos : 0 < layout.size)
    (nd : ∀ i, b.nonDup i = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key s0 ∨ k = b.key s1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun k => ∃ i : Fin n, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j →
      (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ progId ∧
          ¬ isLiveReceiptFor layout progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key s0 → k ≠ b.key s1 →
      (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔
        isLiveReceiptFor layout progId pool c k)) ∧
    (∀ k a, k ≠ b.key s0 → k ≠ b.key s1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (not0 : k ≠ b.key s0) (not1 : k ≠ b.key s1) :
      (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔
        isLiveReceiptFor layout progId pool c k) ∧
      (∀ a, c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
    by_cases writable : metaIsWritable metas k = true
    · by_cases parsed : ∃ j : Fin n, k = b.key j
      · obtain ⟨j, rfl⟩ := parsed
        rcases slots j ⟨nd j, writable⟩ with ⟨post, bytes⟩ | ⟨foreign, noReceipt⟩
        · have pre := (TxCommitFrame.readback_of_header ⟨nd j, writable⟩ (headers j (nd j))).1
          have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
            UInt64.toNat_ofNat_of_lt' (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega)
          have sameData : ((commitTx c metas signers t).acctOrEmpty (b.key j)).data =
              ((commitTx c metas signers s).acctOrEmpty (b.key j)).data := by
            rw [post.data_eq, pre.data_eq]
            apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
            intro off fit
            rw [readByteArray_size] at fit
            rw [byteArrayRead_readByteArray _ _ _ _ fit, byteArrayRead_readByteArray _ _ _ _ fit]
            apply (bytes _ ?_).symm
            have off64 := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fit (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega))
            rw [inSpan, sizeNat, u64_add_toNat_noWrap (by
              rw [off64]
              have := post.span_valid.2
              omega), off64]
            omega
          have present (a : ChainAcct) (old : c.accts (b.key j) = some a) :
              ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧
                a'.owner = a.owner ∧ a'.data = a.data := by
            obtain ⟨mid, lookup, owner, data, _⟩ := before.present _ a
              (fun hit => hit.elim not0 not1) old
            have eq := Option.some.inj (pre.lookup.symm.trans lookup)
            exact ⟨_, post.lookup, post.owner_eq.trans (pre.owner_eq.symm.trans (eq ▸ owner)),
              sameData.trans (eq ▸ data)⟩
          have absent (old : c.accts (b.key j) = none) (a' : ChainAcct)
              (lookup : (commitTx c metas signers t).accts (b.key j) = some a') : a'.data.size = 0 := by
            have eq := Option.some.inj (post.lookup.symm.trans lookup)
            have zero := (before.absent _ (fun hit => hit.elim not0 not1) old _ pre.lookup).2
            rw [← eq, sameData]
            exact zero
          exact ⟨receipt_bound_frame pos present absent, fun a old _ => present a old⟩
        · have noOld : ¬ isLiveReceiptFor layout progId pool c (b.key j) := by
            rintro ⟨a, old, owner, _⟩
            have eq : (b.acct j).owner = a.owner := by
              change (c.acctOrEmpty (b.key j)).owner = a.owner
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
            exact foreign (eq.trans owner)
          refine ⟨iff_of_false noReceipt noOld, ?_⟩
          intro a old owner
          have eq : (b.acct j).owner = a.owner := by
            change (c.acctOrEmpty (b.key j)).owner = a.owner
            rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
          exact (foreign (eq.trans owner)).elim
      · have present (a : ChainAcct) (old : c.accts k = some a) := outside.present k a parsed old
        exact ⟨receipt_bound_frame pos
          (fun a old => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩)
          (fun old a' lookup => (outside.absent k parsed old a' lookup).2),
          fun a old _ => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩⟩
    · have same := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr writable)
      refine ⟨?_, fun a old _ => ⟨a, same.trans old, rfl, rfl⟩⟩
      change (∃ a, (commitTx c metas signers t).accts k = some a ∧ _) ↔ _
      simp only [same]
      rfl
  exact ⟨fun k h0 h1 => (perKey k h0 h1).1, fun k a h0 h1 old owner => (perKey k h0 h1).2 a old owner⟩

theorem cpi_owned_header_shared {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) =
        memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) := by
  constructor
  · apply readPubkey_eq_of_memEqRange ownerFit
    intro x hx
    have inside : x - info.ownerPtr < 32 := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap hx.1]
      change _ < 32
      have := hx.2
      change x.toNat < info.ownerPtr.toNat + 32 at this
      omega
    have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) x = true := by
      apply List.any_eq_true.mpr
      refine ⟨info, member, ?_⟩
      simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
        Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
    rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    rfl
  · change t.readU64 (info.lamportsPtr + 8) =
      ({ mem := CpiInvokeAuto.proposal call s } : SvmState).readU64 (info.lamportsPtr + 8)
    apply readU64_eq_of_memEqRange lengthFit
    intro x hx
    have inside : x - (info.lamportsPtr + 8) < 8 := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap hx.1]
      change _ < 8
      have := hx.2
      change x.toNat < (info.lamportsPtr + 8).toNat + 8 at this
      omega
    have allow := cpiAddrWritable_of_owned_dataLen s.mem (CpiInvokeAuto.proposal call s)
      (call.inv s) info x member writable owned inside
    rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    rfl

theorem external_cpi_assigned_zero_shared {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := cpi_owned_header_shared ok member writable owned ownerFit lengthFit
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    notSystem notToken ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have newLen := lengths.1.1.2
  have growth := lengths.1.2
  have maxLen := lengths.2
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← newLen]
    have oldMax := lengths.1.1.1.2
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      exact growth
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, maxLen]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, oldMax, ite_true]
      apply UInt64.le_iff_toNat_le.mpr
      have ng := grow
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at ng
      omega
  have bytes (j : Nat) (fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat) :
      t.mem (info.dataPtr + UInt64.ofNat j) = 0 := by
    have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat := by
      rwa [header.2] at fit
    have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
      omega)
    have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
        cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
      have sub : info.dataPtr + UInt64.ofNat j - info.dataPtr = UInt64.ofNat j := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel]
      rw [sub, UInt64.lt_iff_toNat_lt, j64]
      have := UInt64.le_iff_toNat_le.mp bound
      omega
    have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s)
        (info.dataPtr + UInt64.ofNat j) = true := by
      apply List.any_eq_true.mpr
      refine ⟨info, member, ?_⟩
      simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
        Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
    rw [ok.writeback _, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    exact zero j jFit
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · rw [byteArrayRead_readByteArray _ _ _ _ fit]
      exact bytes j fit
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl

theorem external_cpi_commit_zero_shared {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (nd : b.nonDup j = true)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hdr : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) :
    byteArrayReadU32 a.data 0 = 0 := by
  by_cases wr : metaIsWritable metas (b.key j) = true
  · have committed := commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)
    rw [committed] at lookup
    cases lookup
    have infoHdr := b.slot_hdr_info_of_unchanged nd hdr
    have slot := b.slot_info nd
    have dataNat : info.dataLen.toNat = (b.acct j).data.size := by
      rw [dataLen, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by
        have := slot.2.1
        omega)
    have op : info.ownerPtr.toNat = (b.slotPtr j.val).toNat + 40 := by
      rw [ownerPtr]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 40 < 2 ^ 64
        omega)
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 80 < 2 ^ 64
        omega)
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 := by
      rw [dataPtr]
      exact dataPtr_toNat_of_lt (by
        have := slot.2.1
        omega)
    have before : readPubkey s info.ownerPtr ≠ progId := by
      rw [ownerPtr]
      change accOwner s (b.slotPtr j.val) ≠ progId
      rw [infoHdr.2.1]
      exact foreign
    have after : readPubkey t info.ownerPtr = progId := by
      rw [ownerPtr]
      exact owner
    have zero := external_cpi_assigned_zero_shared env ok notToken notSystem
      member writable owned (by
        rw [op]
        have := slot.2.1
        omega)
      (by
        rw [lp]
        have := slot.2.1
        omega)
      (by
        rw [dp, dataNat]
        exact slot.2.1) before after
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · have readOnly := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)
    rw [readOnly] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim

end Percolator.Verify.TypedShareLedgerOps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerOps."
