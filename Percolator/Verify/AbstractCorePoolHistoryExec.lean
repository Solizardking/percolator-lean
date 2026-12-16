import Percolator.Verify.AbstractCorePoolHistoryCpi
namespace Percolator.Verify.AbstractCorePoolHistory
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator InsuranceModule
open TypedChainComposition AbstractInsuranceSpecs TypedModuleMathAndIns
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveClaim
open AbstractCoreLiveTradeCore
open AbstractCorePoolNav
open TypedInsCpiNonVacuity
/-- Raw kind-zero compiled handler and dispatch evidence, indexed by the same VM endpoints.
Only the actual executed CPI invocation(s) carry the pointwise Core contract (no universal
quantifier over malformed invocations, so this is directly compatible with `AuthenticCpi`). -/
inductive InsuranceExecution (percProgId poolKey trackedKey : Pubkey) (maxFrontBps : Nat) :
    SvmState → SvmState → (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (inputEq : input = ACC_MEM_LO)
      (dispatch : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin (CoreInsDepositAt percProgId s.cpiHandler) (handleDeposit input) s s') :
      InsuranceExecution percProgId poolKey trackedKey maxFrontBps s s'
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (inputEq : input = ACC_MEM_LO)
      (dispatch : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawInsurance MktOff.insurance)
        (handleWithdraw input) s s') :
      InsuranceExecution percProgId poolKey trackedKey maxFrontBps s s'
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
/-- Raw kind-one compiled handler and dispatch evidence, indexed by the same VM endpoints. -/
inductive BufferExecution (percProgId poolKey trackedKey : Pubkey) :
    SvmState → SvmState → BufferState → BufferState → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (inputEq : input = ACC_MEM_LO)
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleDeposit input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (layout : InsDepositLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin (CoreBufDepositAt percProgId s.cpiHandler) (handleDeposit input) s s')
      (dispatchContract : CpiCallsWithin
        (CoreBufDepositAt percProgId s.cpiHandler) (InsuranceModule.dispatch input) s s')
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      BufferExecution percProgId poolKey trackedKey s s' a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (inputEq : input = ACC_MEM_LO)
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleWithdraw input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
        s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (invContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawBuffer MktOff.buffer)
        (handleWithdraw input) s s')
      (dispatchContract : CpiCallsWithin
        (CoreWithdrawAt percProgId s.cpiHandler IxOp.withdrawBuffer MktOff.buffer)
        (InsuranceModule.dispatch input) s s')
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (retain : (s.readU64 (v.ix.ptr + 1)).toNat < a.totalShares) :
      BufferExecution percProgId poolKey trackedKey s s' a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)
/-- Closes the premises of a compiled module step at the handler-restricted endpoints. -/
local macro "restrict_step " c:term ", " P:term ", " s:term ", " post:term : tactic => `(tactic| (
  apply $c (s := restrictCpiState $P $s)
    (s' := {$post with cpiHandler := (restrictCpiState $P $s).cpiHandler})
  all_goals first
    | assumption
    | exact kind_restrict ‹_›
    | exact CpiRunWithin.restrict ‹_›
    | exact parsed_restrict ‹_›
    | exact layout_restrict ‹_›
    | exact withdrawLayout_restrict ‹_›
    | exact restrict_insDeposit
    | exact restrict_withdraw
    | exact restrict_bufDeposit))
/-- Raw module evidence is discharged through the compiled InsuranceModule refinement. -/
theorem InsuranceExecution.compiled {pid pool key : Pubkey} {cap : Nat}
    {s post : SvmState} {a b : Nat × Nat × Nat × Bool}
    (h : InsuranceExecution pid pool key cap s post a b) (positive : 0 < a.2.2.1) :
    PoolInsuranceStep pid pool key cap a b := by
  cases h with
  | @modDeposit _ s post =>
    restrict_step PoolInsuranceStep.modDeposit, CoreInsDepositAt pid s.cpiHandler, s, post
  | @modWithdraw _ s post =>
    restrict_step PoolInsuranceStep.modWithdraw,
      CoreWithdrawAt pid s.cpiHandler IxOp.withdrawInsurance MktOff.insurance, s, post
/-- Raw buffer evidence is discharged through the compiled InsuranceModule refinement. -/
theorem BufferExecution.compiled {pid pool key : Pubkey} {s post : SvmState} {a b : BufferState}
    (h : BufferExecution pid pool key s post a b) : PoolBufferStep pid pool key a b := by
  cases h with
  | @modDeposit _ s post =>
    restrict_step PoolBufferStep.modDeposit, CoreBufDepositAt pid s.cpiHandler, s, post
  | @modWithdraw _ s post =>
    restrict_step PoolBufferStep.modWithdraw,
      CoreWithdrawAt pid s.cpiHandler IxOp.withdrawBuffer MktOff.buffer, s, post
/-- The nonfinancial boundary of a typed Core transaction. Pool PDAs cannot sign a direct
Core call, share ledgers are framed, and the ghost counters record the exact cash delta. -/
inductive TypedBoundary {w : TypedWorld} (t : Tracking w) :
    {k : StepKind} → {c d : Chain} → TypedChainStep w k c d → PoolNavState → PoolNavState → Prop
  | live {op : LiveOp} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      {bounds : AgaveTxBounds c metas sg ix} {policy : CpiPolicyAgave w.progId hCpi}
      {token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi}
      {signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg}
      {run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post}
      {scope : w.VaultSeedScope op metas} {a b : PoolNavState}
      (inv : w.Inv c) (insUnsigned : t.insPool ∉ sg) (bufUnsigned : t.bufPool ∉ sg)
      (shares : b.insuranceShares = a.insuranceShares)
      (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
      TypedBoundary t (.live op c metas sg ix hCpi post bounds policy token2022 signer run scope) a b
  | idle {c d : Chain} (step : TypedChainStep w .idle c d) {a b : PoolNavState}
      (market : d.accts t.key = c.accts t.key)
      (insurance : d.accts t.insPool = c.accts t.insPool)
      (buffer : d.accts t.bufPool = c.accts t.bufPool)
      (counters : b.buffer.cumIn = a.buffer.cumIn ∧ b.buffer.cumOut = a.buffer.cumOut ∧
        b.buffer.cumCharged = a.buffer.cumCharged) : TypedBoundary t step a b
/-- Committed transactions with explicit CPI and lifecycle boundaries. The module VM
endpoints are the actual serialized input and committed output, never detached executions.
Unaffected ledger equalities and readback equalities are account/ghost frame conditions. -/
inductive CommittedPoolStep {w : TypedWorld} (t : Tracking w) : Snapshot t → Snapshot t → Prop
  | typed {a b : Snapshot t} {k : StepKind}
      (step : TypedChainStep w k a.chain b.chain)
      (boundary : TypedBoundary t step a.nav b.nav) : CommittedPoolStep t a b
  | insurance {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : InsuranceExecution w.progId t.insPool t.key t.cap
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post a.nav.insurance b.nav.insurance)
      (buffer : b.nav.buffer = a.nav.buffer) : CommittedPoolStep t a b
  | buffer {a b : Snapshot t} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState}
      (bounds : AgaveTxBounds a.chain metas sg ix)
      (authentic : AuthenticCpi w hCpi)
      (commit : b.chain = commitTx a.chain metas sg post)
      (execution : BufferExecution w.progId t.bufPool t.key
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post a.nav.buffer b.nav.buffer)
      (insurance : b.nav.insurance = a.nav.insurance) : CommittedPoolStep t a b
/-- Stutters follow from unchanged tracked accounts and ghost counters, not from a
hypothesis equating projected states. Unrelated external transactions may change other accounts. -/
theorem bound_stutter {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (market : b.chain.accts t.key = a.chain.accts t.key)
    (insurance : b.chain.accts t.insPool = a.chain.accts t.insPool)
    (buffer : b.chain.accts t.bufPool = a.chain.accts t.bufPool)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧ b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) : b.nav = a.nav := by
  have m : b.nav.market = a.nav.market :=
    Option.some.inj (b.bound.market.symm.trans (market.trans a.bound.market))
  have sharesOf {pool : Pubkey} {k : UInt8} {s1 s2 : Nat}
      (heq : b.chain.accts pool = a.chain.accts pool)
      (h1 : PoolBound t a.chain pool k a.nav.market s1)
      (h2 : PoolBound t b.chain pool k b.nav.market s2) : s2 = s1 := by
    obtain ⟨p, hp, -, -, -, -, -, -, hs⟩ := h1
    obtain ⟨q, hq, -, -, -, -, -, -, ht⟩ := h2
    cases Option.some.inj (hq.symm.trans (heq.trans hp))
    exact ht.symm.trans hs
  have cash : b.nav.buffer.cash = a.nav.buffer.cash :=
    b.bound.cash.trans ((congrArg (fun x => (acctMktBuffer x).toNat) m).trans a.bound.cash.symm)
  show (⟨_, _, ⟨_, _, _, _, _⟩⟩ : PoolNavState) = ⟨_, _, ⟨_, _, _, _, _⟩⟩
  rw [m, sharesOf insurance a.bound.insurancePool b.bound.insurancePool,
    sharesOf buffer a.bound.bufferPool b.bound.bufferPool, cash, counters.1, counters.2.1, counters.2.2]
/-- Typed-chain evidence discharges the compiled market run at its exact chain endpoints. -/
theorem typed_boundary_projection {w : TypedWorld} {t : Tracking w} {k : StepKind}
    {c d : Chain} {a b : PoolNavState} {step : TypedChainStep w k c d}
    (boundary : TypedBoundary t step a b) (before : Bound t c a) (after : Bound t d b) :
    CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a b ∨ b = a := by
  cases boundary with
  | @live op c metas sg ix hCpi post bounds policy token2022 signer run scope x y
      inv insUnsigned bufUnsigned shares buffer =>
    exact .inl (.core
      ⟨c, metas, sg, ix, hCpi, post, op, bounds, inv, policy, token2022, signer, scope, run,
        before.market, after.market, before.live, after.live⟩
      before.insuranceAuthority t.insNonzero insUnsigned
      before.bufferAuthority t.bufNonzero bufUnsigned before.cap shares buffer)
  | idle _ market insurance buffer counters =>
    exact Or.inr (bound_stutter (a := ⟨_, _, before⟩) (b := ⟨_, _, after⟩)
      market insurance buffer counters)
/-- Every committed edge projects to an execution-derived compiled pool edge or an
account-framed stutter. The initial positive share count supplies the deposit precondition,
rather than requiring it separately on every module transaction. -/
theorem committed_step_projection {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (step : CommittedPoolStep t a b) (positive : 0 < a.nav.insuranceShares) :
    CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav ∨ b.nav = a.nav := by
  cases step with
  | typed _ boundary => exact typed_boundary_projection boundary a.bound b.bound
  | insurance _ _ _ execution buffer =>
    exact Or.inl (.insuranceModule (execution.compiled positive) buffer b.bound.cash)
  | buffer _ _ _ execution insurance =>
    exact Or.inl (.bufferModule execution.compiled insurance b.bound.cash)
/-- A committed step either has a compiled execution and derived NAV facts, or stutters.
`initial` is supplied once at genesis and then obtained inductively from the preceding step.
Core laws come from `compiled_core_liveOp_tracked_market_ins_buf_laws` through
`compiledCorePoolStep_facts`, and module laws from the compiled handler refinements. -/
theorem pool_projection_step_or_stutter {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (step : CommittedPoolStep t a b) (initial : a.nav.Good) :
    (CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav ∧
      b.nav.Good ∧ PoolNavEdgeFacts t.cap a.nav b.nav) ∨ b.nav = a.nav :=
  (committed_step_projection step initial.2.2.1).imp_left fun real =>
    ⟨real, compiledCorePoolStep_facts real initial⟩
/-- A snoc history keeps every committed transaction, including stutters. -/
inductive CommittedPoolHistory {w : TypedWorld} (t : Tracking w) :
    Snapshot t → List (Snapshot t × Snapshot t) → Snapshot t → Prop
  | refl (a : Snapshot t) : CommittedPoolHistory t a [] a
  | snoc {a b c : Snapshot t} {log : List (Snapshot t × Snapshot t)}
      (history : CommittedPoolHistory t a log b) (step : CommittedPoolStep t b c) :
      CommittedPoolHistory t a (log ++ [(b, c)]) c
end Percolator.Verify.AbstractCorePoolHistory
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolHistory."
