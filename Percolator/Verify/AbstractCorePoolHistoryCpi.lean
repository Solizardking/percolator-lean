import Percolator.Verify.AbstractCorePoolNav
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.AbstractGovernanceSpecsStory
import LeanSVM.Verify.CalleeLink
/-!
Committed Core, InsuranceModule and unrelated transactions projected to pool NAV.
Only initialization supplies positive shares and zero resolved fronting. Account identity,
serialization/readback, authentic CPI execution and retained-share withdrawal boundaries
are explicit below. No edge assumes a NAV inequality, a compiled pool edge or `Good`.
The buffer counters are unbounded ghost accounting, not serialized modular counters.
-/
namespace Percolator.Verify.AbstractCorePoolHistory
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator InsuranceModule
open TypedChainComposition AbstractInsuranceSpecs TypedModuleMathAndIns
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveClaim
open AbstractCoreLiveTradeCore
open AbstractCorePoolNav
open TypedInsCpiNonVacuity
/-- Fixed market incarnation and its two distinct, nonzero module authorities. -/
structure Tracking (w : TypedWorld) where
  key : Pubkey
  marketId : UInt64
  insPool : Pubkey
  bufPool : Pubkey
  moduleId : Pubkey
  cap : Nat
  insNonzero : insPool ≠ Pubkey.zero
  bufNonzero : bufPool ≠ Pubkey.zero
  distinct : insPool ≠ bufPool
/-- Serialized pool identity, including kind and market incarnation. Positivity is separate. -/
def PoolBound {w : TypedWorld} (t : Tracking w) (c : Chain) (pool : Pubkey)
    (kind : UInt8) (market : ChainAcct) (shares : Nat) : Prop :=
  ∃ p, c.accts pool = some p ∧ p.owner = t.moduleId ∧
    InsPoolOff.size.toNat ≤ p.data.size ∧ byteArrayReadU32 p.data 0 = MAGIC_INS_POOL ∧
    byteArrayRead p.data InsPoolOff.poolKind.toNat = kind ∧
    byteArrayReadPubkey p.data InsPoolOff.market.toNat = t.key ∧
    byteArrayReadU64 p.data InsPoolOff.marketId.toNat = byteArrayReadU64 market.data MktOff.marketId.toNat ∧
    (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat = shares
/-- Account readback only. This deliberately contains neither positive shares nor zero fronting. -/
structure Bound {w : TypedWorld} (t : Tracking w) (c : Chain) (a : PoolNavState) : Prop where
  market : c.accts t.key = some a.market
  live : isLiveMktAcct w.progId a.market
  marketId : byteArrayReadU64 a.market.data MktOff.marketId.toNat = t.marketId
  insuranceAuthority : acctMktInsuranceAuth a.market = t.insPool
  bufferAuthority : acctMktBufferAuth a.market = t.bufPool
  cap : (acctMktMaxFrontBps a.market).toNat = t.cap
  insurancePool : PoolBound t c t.insPool 0 a.market a.insuranceShares
  bufferPool : PoolBound t c t.bufPool 1 a.market a.buffer.totalShares
  cash : a.buffer.cash = (acctMktBuffer a.market).toNat
/-- A committed chain snapshot with its bound pool reads and ghost buffer accounting. -/
structure Snapshot {w : TypedWorld} (t : Tracking w) where
  chain : Chain
  nav : PoolNavState
  bound : Bound t chain nav
/-- All snapshots of a tracking instance read the same market incarnation. -/
theorem snapshot_marketId {w : TypedWorld} {t : Tracking w} (a b : Snapshot t) :
    byteArrayReadU64 a.nav.market.data MktOff.marketId.toNat =
      byteArrayReadU64 b.nav.market.data MktOff.marketId.toNat :=
  a.bound.marketId.trans b.bound.marketId.symm
/-- Authentic Core CPI execution with the default SPL/System semantics in the fallback.
The separate operation contracts below expose the exact layout and cash-readback obligations
used by the existing compiled module theorems. They are not NAV assumptions. -/
def AuthenticCpi (w : TypedWorld) (h : VerifyCpiHandler) : Prop :=
  h = calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler
/-- Resolve metas and exclude overlap with the market from every other writable info's
data and header-writeback spans (`ownerPtr`, `lamportsPtr`, `infoPtr + 16`).
The market itself is writable, so its own resolved info is explicitly exempted. -/
def WellFormedCoreCpiInv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  cpiMetasResolveOk mem inv = true ∧
    ∀ mi, cpiMetaInfo mem inv 1 = some mi →
      ∀ info ∈ inv.infos, info.isWritable = true → info ≠ mi →
        spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
        spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
        spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
        spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen
/-- Reject invocations outside a syntactic domain before consulting the original handler. -/
noncomputable def restrictCpiHandler (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (h : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv => @ite _ (P mem inv) (Classical.propDecidable _) (h mem inv) (1, mem)
theorem restrictCpiHandler_agrees {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {h : VerifyCpiHandler} {mem : UInt64 → UInt8} {inv : CpiInvocation} (ok : P mem inv) :
    restrictCpiHandler P h mem inv = h mem inv := by
  simp only [restrictCpiHandler, ite_eq_left ok]
/-- An execution derivation exposing every CPI invocation and its actual input memory.
CPI-free fragments and monadic composition hide no calls to the handler. -/
inductive CpiRunWithin (P : (UInt64 → UInt8) → CpiInvocation → Prop) :
    {α : Type} → SolanaM α → SvmState → α → SvmState → Prop
  | free {α : Type} {action : SolanaM α} {s post : SvmState} {value : α}
      (free : CpiHandlerFree action) (run : action s = .ok value post)
      (handler : post.cpiHandler = s.cpiHandler) : CpiRunWithin P action s value post
  | invoke {ix infos n seeds ns rc : UInt64} {s post : SvmState}
      (wellFormed : P s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
      (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc post)
      (handler : post.cpiHandler = s.cpiHandler) :
      CpiRunWithin P (sysInvokeSignedC ix infos n seeds ns) s rc post
  | bind {α β : Type} {action : SolanaM α} {next : α → SolanaM β}
      {s mid post : SvmState} {a : α} {b : β}
      (before : CpiRunWithin P action s a mid) (after : CpiRunWithin P (next a) mid b post) :
      CpiRunWithin P (action >>= next) s b post
/-- The unit-valued execution boundary requires well-formedness at the actual CPI calls. -/
abbrev CpiCallsWithin (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (action : SolanaM Unit) (s post : SvmState) : Prop := CpiRunWithin P action s () post
private theorem invoke_swap {ix infos n seeds ns : UInt64} {s : SvmState} {h : VerifyCpiHandler}
    (agree : h s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) =
      s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)) :
    sysInvokeSignedC ix infos n seeds ns {s with cpiHandler := h} =
      AbstractGovernanceSpecs.swapStep h (sysInvokeSignedC ix infos n seeds ns s) := by
  unfold sysInvokeSignedC cpiModeOf
  dsimp only at agree ⊢
  simp only [agree, apply_ite (AbstractGovernanceSpecs.swapStep h)]
  rfl
/-- Invocation-local agreement preserves a whole execution derivation. -/
theorem CpiRunWithin.replay {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {α : Type} {action : SolanaM α} {s post : SvmState} {value : α}
    (calls : CpiRunWithin P action s value post) :
    post.cpiHandler = s.cpiHandler ∧
      ∀ h : VerifyCpiHandler, (∀ mem inv, P mem inv → h mem inv = s.cpiHandler mem inv) →
        action {s with cpiHandler := h} = .ok value {post with cpiHandler := h} := by
  induction calls with
  | free free run handler => exact ⟨handler, fun h _ => free h _ _ _ run⟩
  | invoke wellFormed run handler =>
    refine ⟨handler, fun h agree => ?_⟩
    rw [invoke_swap (agree _ _ wellFormed), run]
    rfl
  | bind before after ihBefore ihAfter =>
    exact ⟨ihAfter.1.trans ihBefore.1, fun h agree => (bind_ok_iff _ _ _ _ _).mpr
      ⟨_, _, ihBefore.2 h agree, ihAfter.2 h (ihBefore.1 ▸ agree)⟩⟩
noncomputable def restrictCpiState (P : (UInt64 → UInt8) → CpiInvocation → Prop)
    (s : SvmState) : SvmState :=
  {s with cpiHandler := restrictCpiHandler P s.cpiHandler}
theorem CpiRunWithin.restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {action : SolanaM Unit} {s post : SvmState}
    (calls : CpiCallsWithin P action s post) :
    action (restrictCpiState P s) =
      .ok () {post with cpiHandler := (restrictCpiState P s).cpiHandler} :=
  calls.replay.2 _ fun _ _ ok => restrictCpiHandler_agrees ok
/-- Pointwise buffer deposit contract, matching the insurance and withdrawal predicates. -/
def CoreBufDepositAt (pid : Pubkey) (h : VerifyCpiHandler) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  ∀ prop mi, h mem inv = (0, prop) → isProgInv pid mem inv → inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.depositBuffer → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (mi.dataPtr + MktOff.buffer)
    cash.toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 prop (mi.dataPtr + MktOff.buffer) = cash + amt ∧
      memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
      prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)
private theorem restrict_ok {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {h : VerifyCpiHandler} {mem : UInt64 → UInt8} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    (call : restrictCpiHandler P h mem inv = (0, prop)) {Q : Prop}
    (next : P mem inv → h mem inv = (0, prop) → Q) : Q := by
  classical
  by_cases ok : P mem inv
  · exact next ok ((restrictCpiHandler_agrees ok).symm.trans call)
  · exact absurd (congrArg Prod.fst ((ite_eq_right ok).symm.trans call)) (by decide : (1 : UInt64) ≠ 0)
theorem restrict_insDeposit {pid : Pubkey} {h : VerifyCpiHandler} :
    CoreInsDepositCpiContract pid (restrictCpiHandler (CoreInsDepositAt pid h) h) :=
  (coreInsDepositCpiContract_iff_at _ _).mpr fun _ _ _ _ call =>
    restrict_ok call fun ok eq => ok _ _ eq
theorem restrict_withdraw {pid : Pubkey} {h : VerifyCpiHandler} {op : UInt8} {off : UInt64} :
    CoreWithdrawCpiContract pid (restrictCpiHandler (CoreWithdrawAt pid h op off) h) op off :=
  (coreWithdrawCpiContract_iff_at _ _ _ _).mpr fun _ _ _ _ call =>
    restrict_ok call fun ok eq => ok _ _ eq
theorem restrict_bufDeposit {pid : Pubkey} {h : VerifyCpiHandler} :
    CoreBufDepositCpiContract pid (restrictCpiHandler (CoreBufDepositAt pid h) h) :=
  fun _ _ _ _ call =>
    restrict_ok call fun ok eq => ok _ _ eq
/-- A successful authentic Core deposit lies in the disjoint domain, so restriction
preserves the genuine callee execution rather than rejecting every invocation. -/
theorem authenticCpi_f13_wellFormed_compatible :
    WellFormedCoreCpiInv depMem f13Inv ∧
    CoreInsDepositAt pkPerc
      (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler) depMem f13Inv ∧
    restrictCpiHandler
      (CoreInsDepositAt pkPerc (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler))
      (calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler) depMem f13Inv =
      calleeLinkedProgramCpiHandler pkPerc Core.dispatch defaultCpiHandler depMem f13Inv := by
  refine ⟨⟨f13_privileges_valid, fun mi resolved => ?_⟩, f13_faithful_core_satisfies_deposit_at,
    restrictCpiHandler_agrees f13_faithful_core_satisfies_deposit_at⟩
  cases Option.some.inj (f13_meta1_resolves_market ▸ resolved)
  unfold spansDisjoint
  decide
theorem parsed_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {a : InsLiquidityAccounts} {input : Ptr} {s : SvmState}
    (parse : a.Parsed input s) : a.Parsed input (restrictCpiState P s) := by
  obtain ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := parse
  refine ⟨?_, hn, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact (by cpi_free : CpiHandlerFree _) _ _ _ _ ‹_›
theorem kind_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {input : Ptr} {s : SvmState} {kind : UInt8}
    (run : peekPoolKind input s = .ok kind s) :
    peekPoolKind input (restrictCpiState P s) = .ok kind (restrictCpiState P s) := by
  exact (by cpi_free : CpiHandlerFree (peekPoolKind input)) _ _ _ _ run
theorem layout_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {s : SvmState} {pool receipt dex mkt core : AccountView}
    {poolViews receiptViews : List AccountView}
    (layout : LiquidityLayout s pool receipt dex mkt core poolViews receiptViews) :
    LiquidityLayout (restrictCpiState P s) pool receipt dex mkt core poolViews receiptViews := by
  cases layout
  constructor
  all_goals assumption
theorem withdrawLayout_restrict {P : (UInt64 → UInt8) → CpiInvocation → Prop}
    {s : SvmState}
    {pool receipt owner dex mkt token mint vault tokenProgram core : AccountView}
    (layout : InsWithdrawLayoutOk s pool receipt owner dex mkt token mint vault tokenProgram core) :
    InsWithdrawLayoutOk (restrictCpiState P s) pool receipt owner dex mkt token mint vault tokenProgram core :=
  ⟨layout_restrict layout.toLiquidityLayout, layout.poolNotCoreOwned⟩
end Percolator.Verify.AbstractCorePoolHistory
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolHistory."
