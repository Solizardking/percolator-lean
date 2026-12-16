import Percolator.Verify.TypedChainComposition
import Percolator.Verify.AbstractVaultWithdrawFullM
import Percolator.Verify.AbstractInsWithdrawPayment
import Percolator.Verify.AbstractRewardClaimTailE
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedCoreUnconditionalExit
/-!
Dispatcher semantics for the six production binaries. Routing is checked against the actual
program definitions. Protocol lifts retain the hypotheses and final-state facts of their handler
proofs. Binary names and entry functions provide the attachment point for future ELF certificates.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractEntrypointDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto Percolator
open LeanSVM.AccountView OracleAdapter TypedAccounts
/-- Stable keys for the six production artifacts. -/
inductive BinaryEntrypoint where
  | percolator | oracle_adapter | reward_module | insurance_module | oracle_amm_matcher | percolator_vault
  deriving DecidableEq, Repr
/-- The ABI boundary to which a byte-specific refinement certificate can be attached. -/
structure EntrypointSpec where
  name : String
  entry : Ptr → SvmState → UInt64 × SvmState
  dispatch : Ptr → SolanaM Unit
  runs : ∀ input s, entry input s = SolanaM.runEntry (dispatch input) s
def BinaryEntrypoint.spec : BinaryEntrypoint → EntrypointSpec
  | .percolator => ⟨"percolator", Core.entrypoint, Core.dispatch, fun _ _ => rfl⟩
  | .oracle_adapter => ⟨"oracle_adapter", OracleAdapter.entrypoint, OracleAdapter.dispatch, fun _ _ => rfl⟩
  | .reward_module => ⟨"reward_module", RewardModule.entrypoint, RewardModule.dispatch, fun _ _ => rfl⟩
  | .insurance_module => ⟨"insurance_module", InsuranceModule.entrypoint, InsuranceModule.dispatch, fun _ _ => rfl⟩
  | .oracle_amm_matcher => ⟨"oracle_amm_matcher", OracleAmmMatcher.entrypoint,
      OracleAmmMatcher.dispatch, fun _ _ => rfl⟩
  | .percolator_vault => ⟨"percolator_vault", PercolatorVault.entrypoint, PercolatorVault.dispatch, fun _ _ => rfl⟩
/-- Exact opcode-to-handler tables, including Core's retired-opcode gaps. -/
def BinaryEntrypoint.routes : BinaryEntrypoint → List (UInt8 × (Ptr → SolanaM Unit))
  | .percolator => TypedFrozenAndGenesis.liveOps.map fun op => (op.code, op.handler)
  | .oracle_adapter => [(0, OracleAdapter.handleInitAdapter), (1, OracleAdapter.handleCrank)]
  | .reward_module => [(0, RewardModule.handleInitReward), (1, RewardModule.handleStartEpoch),
      (2, RewardModule.handleSubmitBid), (3, RewardModule.handleSettleEpoch), (4, RewardModule.handleClaimQuote)]
  | .insurance_module => [(0, InsuranceModule.handleInitPool), (1, InsuranceModule.handleDeposit),
      (2, InsuranceModule.handleWithdraw), (3, InsuranceModule.handleCloseReceipt),
      (4, InsuranceModule.handleRequestWithdraw), (5, InsuranceModule.handleCancelWithdraw)]
  | .oracle_amm_matcher => [(0, OracleAmmMatcher.handleInitOracleAmm), (2, OracleAmmMatcher.handleOracleAmmQuote),
      (3, OracleAmmMatcher.handleRequestAmmExit), (4, OracleAmmMatcher.handleCancelAmmExit)]
  | .percolator_vault => [(0, PercolatorVault.handleInitVault), (1, PercolatorVault.handleSetVaultMatcher),
      (2, PercolatorVault.handleDepositVault), (3, PercolatorVault.handleWithdrawVault),
      (4, PercolatorVault.handleVaultTakeoverLiquidate), (5, PercolatorVault.handleRequestWithdrawVault),
      (6, PercolatorVault.handleCancelWithdrawVault), (7, PercolatorVault.handleRequestVaultAmmExit),
      (8, PercolatorVault.handleCancelVaultAmmExit), (9, PercolatorVault.handleSettleMaturedWithdrawVault)]
def route : List (UInt8 × (Ptr → SolanaM Unit)) → UInt8 → Ptr → SolanaM Unit
  | [], _, _ => SolanaM.fail PErr.invalidInstruction
  | (code, handler) :: rest, op, input =>
    if op == code then handler input else route rest op input
def lookup : List (UInt8 × (Ptr → SolanaM Unit)) → UInt8 → Option (Ptr → SolanaM Unit)
  | [], _ => none
  | (code, handler) :: rest, op => if op == code then some handler else lookup rest op
private theorem route_lookup (rs) (op) (input) :
    route rs op input = (lookup rs op).getD (fun _ => SolanaM.fail PErr.invalidInstruction) input := by
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨code, handler⟩
    simp only [route, lookup]
    split
    · rfl
    · exact ih
/-- Exact full-dispatch equation for every binary, including parse and length failures. -/
theorem dispatch_shape (b : BinaryEntrypoint) (input : Ptr) :
    b.spec.dispatch input = (do
      let (_, _, ix, _) ← parseIxOnly input
      SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
      let op ← loadU8 ix.ptr 0
      route b.routes op input) := by
  cases b
  all_goals rfl
/-- The entry ABI preserves success and normalizes even a raw zero error to a nonzero error. -/
theorem entry_result (b : BinaryEntrypoint) (input : Ptr) (s : SvmState) :
    b.spec.entry input s = match b.spec.dispatch input s with
      | .ok () t => (0, t)
      | .err code t => (if code == 0 then Err.customBase else code, t) := b.spec.runs input s
theorem entry_ok_iff (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} :
    b.spec.entry input s = (0, t) ↔ b.spec.dispatch input s = .ok () t := by
  rw [entry_result]
  cases h : b.spec.dispatch input s with
  | ok u post =>
    cases u
    simp
  | err code post =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]
theorem entry_error_iff (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} {code : UInt64} (nonzero : code ≠ 0) :
    b.spec.entry input s = (code, t) ↔ ∃ raw,
      b.spec.dispatch input s = .err raw t ∧ code = (if raw == 0 then Err.customBase else raw) := by
  rw [entry_result]
  cases h : b.spec.dispatch input s with
  | ok u post =>
    cases u
    simp [Ne.symm nonzero]
  | err raw post =>
    constructor
    · intro eq
      cases eq
      exact ⟨raw, rfl, rfl⟩
    · rintro ⟨r, hr, hc⟩
      cases hr
      rw [hc]
private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]
/-- A failed parse propagates its state and normalized, nonzero ABI error. -/
theorem entry_parse_error (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} {code : UInt64}
    (parsed : parseIxOnly input s = .err code t) :
    b.spec.entry input s = (if code == 0 then Err.customBase else code, t) ∧
      (if code == 0 then Err.customBase else code) ≠ 0 := by
  rw [entry_result, dispatch_shape]
  simp only [Bind.bind, SolanaM.bind, parsed]
  refine ⟨True.intro, ?_⟩
  by_cases zero : code = 0
  · simp [zero, Err.customBase]
  · simp [zero]
section Parsed
variable (b : BinaryEntrypoint) {input : Ptr} {s : SvmState} {n : UInt64}
  {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
  (parsed : parseIxOnly input s = .ok (n, acc, ix, pid) s) (len : 1 ≤ ix.len.toNat)
include parsed len
private theorem dispatch_route : b.spec.dispatch input s = route b.routes (s.readU8 ix.ptr) input s := by
  rw [dispatch_shape]
  simp only [bind_ok parsed, bind_ok (require_succeeds _ _ s
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr len) : decide (ix.len ≥ 1) = true))]
  exact bind_ok (congrArg (SvmStep.ok · s) (congrArg s.readU8 (u64_add_0 _)))
/-- On any assigned opcode, entry success is equivalent to that exact handler's success. -/
theorem entry_handler_iff {handler : Ptr → SolanaM Unit}
    (assigned : lookup b.routes (s.readU8 ix.ptr) = some handler) {t : SvmState} :
    b.spec.entry input s = (0, t) ↔ handler input s = .ok () t := by
  rw [entry_ok_iff, dispatch_route b parsed len, route_lookup, assigned]
  rfl
/-- Assigned opcodes preserve the entire handler return, including normalized errors. -/
theorem entry_handler_result {handler : Ptr → SolanaM Unit}
    (assigned : lookup b.routes (s.readU8 ix.ptr) = some handler) :
    b.spec.entry input s = SolanaM.runEntry (handler input) s := by
  rw [b.spec.runs]
  unfold SolanaM.runEntry
  rw [dispatch_route b parsed len, route_lookup, assigned]
  rfl
/-- Unknown and retired opcodes fail without changing state and cannot return success. -/
theorem entry_unknown (unknown : lookup b.routes (s.readU8 ix.ptr) = none) :
    b.spec.entry input s = (PErr.invalidInstruction, s) ∧ PErr.invalidInstruction ≠ 0 := by
  rw [entry_result, dispatch_route b parsed len, route_lookup, unknown]
  exact ⟨rfl, by decide⟩
omit len in
/-- Empty instruction data fails before reading an opcode. -/
theorem entry_empty (empty : ¬ 1 ≤ ix.len.toNat) :
    b.spec.entry input s = (Err.invalidInstructionData, s) ∧ Err.invalidInstructionData ≠ 0 := by
  rw [entry_result, dispatch_shape]
  simp only [bind_ok parsed, SolanaM.require,
    (decide_eq_false fun h => empty (UInt64.le_iff_toNat_le.mp h) : decide (ix.len ≥ 1) = false)]
  exact ⟨rfl, by decide⟩
end Parsed
/-- A parsed nonempty instruction carrying a specific opcode. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op
/-- A compact routing rule usable by concrete protocol proofs. -/
theorem entry_opcode_iff (b : BinaryEntrypoint) {op : UInt8} {handler : Ptr → SolanaM Unit} {input : Ptr}
    {s t : SvmState} (opcode : OpcodeInput op input s) (assigned : lookup b.routes op = some handler) :
    b.spec.entry input s = (0, t) ↔ handler input s = .ok () t := by
  obtain ⟨n, acc, ix, pid, parsed, len, byte⟩ := opcode
  exact entry_handler_iff b parsed len (byte ▸ assigned)
/-- Every successful entry identifies a parsed live opcode and its exact successful handler. -/
theorem entry_success_cases (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState}
    (success : b.spec.entry input s = (0, t)) :
    ∃ (op : UInt8) (handler : Ptr → SolanaM Unit), OpcodeInput op input s ∧
      lookup b.routes op = some handler ∧ handler input s = .ok () t := by
  have run := (entry_ok_iff b).mp success
  rw [dispatch_shape] at run
  obtain ⟨⟨n, acc, ix, pid⟩, u, parsed, rest⟩ := (bind_ok_iff ..).mp run
  cases PureM.parseIxOnly input s _ u parsed
  obtain ⟨_, _, req, _⟩ := (bind_ok_iff ..).mp rest
  have len := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff ..).mp req).1)
  have routed := dispatch_route b parsed len |>.symm.trans ((entry_ok_iff b).mp success)
  rw [route_lookup] at routed
  cases found : lookup b.routes (s.readU8 ix.ptr) with
  | none => simp [found, SolanaM.fail] at routed
  | some handler =>
    exact ⟨s.readU8 ix.ptr, handler, ⟨n, acc, ix, pid, parsed, len, rfl⟩,
      found, by simpa only [found, Option.getD_some] using routed⟩
/-- Final-state insurance/buffer payment, including burned shares and exact SPL balance changes. -/
def InsurancePayment (kind : UInt8) (s : SvmState) (input : Ptr)
    (pool receipt mkt destTok vault : AccountView) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  ∃ t, InsuranceModule.entrypoint input s = (0, t) ∧ t.readU64 (pool.dataPtr + InsuranceModule.InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsuranceModule.InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧ t.readU64
    (receipt.dataPtr + InsuranceModule.InsRecOff.shares) = s.readU64
    (receipt.dataPtr + InsuranceModule.InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < AbstractInsWithdrawExists.wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64, payout.toNat =
    AbstractInsWithdrawExists.wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧ splBalance t destTok = splBalance s
    destTok + payout ∧ splBalance t vault = splBalance s vault - payout ∧ t.readU64 (mkt.dataPtr +
    InsuranceModule.poolCashOff kind) = s.readU64 (mkt.dataPtr + InsuranceModule.poolCashOff kind) - payout)
section Insurance
open AbstractInsWithdrawExists AbstractInsWithdrawPayment InsuranceModule
variable {s : SvmState} {input : Ptr} {n : UInt64}
  {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
  {ix : LeanSVM.ByteSlice} {ins : UInt64}
private theorem peek_kind {kind : UInt8}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (byte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    peekPoolKind input s = .ok kind s := by
  have n10 := of_decide_eq_true (Bool.and_eq_true_iff.mp H.parsed.ok).1
  have hn : n ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) n10
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind :=
    UInt64.lt_of_lt_of_le (by decide : InsPoolOff.poolKind < InsPoolOff.size) H.guards.poolLen
  unfold peekPoolKind
  rw [bind_ok H.parsed.parse]
  dsimp only
  rw [bind_ok (show AccountView.dataLen pool s =
    .ok (s.readU64 (pool + ABI.accDataLenOffset)) s from rfl)]
  simp only [hn, hl, decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg (SvmStep.ok · s) byte
theorem insurance_withdraw_insurance_payment_exists
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE → 0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins
    → PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr (wdPayNat s ix
    pool.dataPtr receipt.dataPtr ins)) (opcode : OpcodeInput 2 input s)
    (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 0)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    InsurancePayment 0 s input pool receipt mkt destTok vault ix ins := by
  obtain ⟨t, run, post⟩ := handleWithdrawInsurance_payment_exists H X link
  refine ⟨t, (entry_opcode_iff .insurance_module opcode (by rfl)).mpr ?_, post⟩
  exact (bind_ok (peek_kind H kind)).trans run
theorem insurance_withdraw_buffer_payment_exists
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE → 0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins
    → PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr (wdPayNat s ix
    pool.dataPtr receipt.dataPtr ins)) (opcode : OpcodeInput 2 input s)
    (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    InsurancePayment 1 s input pool receipt mkt destTok vault ix ins := by
  obtain ⟨t, run, post⟩ := handleWithdrawBuffer_payment_exists H X link
  refine ⟨t, (entry_opcode_iff .insurance_module opcode (by rfl)).mpr ?_, post⟩
  exact (bind_ok (peek_kind H kind)).trans run
end Insurance
end Percolator.Verify.AbstractEntrypointDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractEntrypointDispatch."
