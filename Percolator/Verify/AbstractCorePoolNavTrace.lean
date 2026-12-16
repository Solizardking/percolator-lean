import Percolator.Verify.AbstractCorePoolNavLiquidate
namespace Percolator.Verify.AbstractCorePoolNav
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveFields
open TypedModuleMathAndIns AbstractCoreInsBufLink
open InsuranceModule LeanSVM.Verify.MathSpecs
/-- Compiled kind-one deposits and exact-share withdrawals, including queued claims. -/
inductive PoolBufferStep (percProgId poolKey trackedKey : Pubkey) : BufferState → BufferState → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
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
      (contract : CoreBufDepositCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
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
      (contract : CoreBufWithdrawCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (retain : (s.readU64 (v.ix.ptr + 1)).toNat < a.totalShares) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)
/-- A compiled module buffer step has fair NAV and preserves its charge counter. -/
theorem poolBufferStep_refines {pid pool key : Pubkey} {a b : BufferState}
    (step : PoolBufferStep pid pool key a b) (positive : 0 < a.totalShares) :
    BufferTrace a b ∧ 0 < b.totalShares ∧
      a.cash * b.totalShares ≤ b.cash * a.totalShares ∧ b.cumCharged = a.cumCharged := by
  cases step with
  | @modDeposit input s post v a dispatch room hi kind run parse poolEq core _ own layout link contract cash shares =>
    obtain ⟨w, parsed, facts⟩ := compiled_bufferDeposit_fair room hi kind run
    cases parse.unique parsed
    subst core
    obtain ⟨hCash, hShares, fair⟩ := facts layout link contract
    simp only [← shares, ← cash] at fair hShares hCash
    refine ⟨combinedBufStep_refines_bufferTrace
      (.modDeposit dispatch room hi kind run parse poolEq rfl own layout link contract cash shares),
      Nat.lt_of_lt_of_le positive hShares, ?_, rfl⟩
    simpa only [moduleBufPost, hCash] using fair positive
  | @modWithdraw input s post v a dispatch room hi kind run parse poolEq core _ own len magic mktId
      layout link contract cash shares retain =>
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    dsimp only at cash shares retain
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hshares, _, _, _, fair⟩ :=
      ref own len magic mktId layout link contract
    simp only [← shares, ← cash] at fair hshares
    exact ⟨combinedBufStep_refines_bufferTrace (.modWithdraw dispatch room hi kind run parse poolEq rfl
      own len magic mktId layout link contract cash shares),
      Nat.lt_of_lt_of_eq (Nat.sub_pos_of_lt retain) hshares.symm, (fair retain).2.1, rfl⟩
/-- A tracked compiled execution contains only transaction and account evidence. -/
structure CompiledMarketRun (w : TypedWorld) (key : Pubkey) (m1 m2 : ChainAcct) where
  chain : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  post : SvmState
  op : LiveOp
  bounds : AgaveTxBounds chain metas signers ix
  inv : w.Inv chain
  policy : CpiPolicyAgave w.progId cpi
  token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi
  signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  scope : w.VaultSeedScope op metas
  run : op.handler ACC_MEM_LO (serializeTxWithCpi chain metas signers ix w.progId cpi) = .ok () post
  old : chain.accts key = some m1
  new : (commitTx chain metas signers post).accts key = some m2
  live1 : isLiveMktAcct w.progId m1
  live2 : isLiveMktAcct w.progId m2
/-- Both pools track the same market, with independent share ledgers. -/
structure PoolNavState where
  market : ChainAcct
  insuranceShares : Nat
  buffer : BufferState
/-- The kind-zero accounting projection uses all existing shares. -/
def PoolNavState.insurance (a : PoolNavState) : Nat × Nat × Nat × Bool :=
  ((acctMktInsurance a.market).toNat, (acctMktInsFronted a.market).toNat, a.insuranceShares,
    decide (acctMktStatus a.market = STATUS_RESOLVED))
/-- The node invariant binds the buffer ledger to the actual market cash. -/
def PoolNavState.Good (a : PoolNavState) : Prop :=
  ResolvedFrontedZero a.market ∧ a.buffer.cash = (acctMktBuffer a.market).toNat ∧
    0 < a.insuranceShares ∧ 0 < a.buffer.totalShares
/-- Interleaving uses compiled unsigned Core executions and compiled pool-side executions.
A module's unaffected ledger is linked explicitly to the same endpoint market. -/
inductive CompiledCorePoolStep (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → PoolNavState → Prop
  | core {a b : PoolNavState} (execution : CompiledMarketRun w key a.market b.market)
      (authority : acctMktInsuranceAuth a.market = insPool) (nonzero : insPool ≠ Pubkey.zero)
      (unsigned : insPool ∉ execution.signers)
      (bufferAuthority : acctMktBufferAuth a.market = bufPool) (bufferNonzero : bufPool ≠ Pubkey.zero)
      (bufferUnsigned : bufPool ∉ execution.signers)
      (bps : (acctMktMaxFrontBps a.market).toNat = cap)
      (shares : b.insuranceShares = a.insuranceShares)
      (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | insuranceModule {a b : PoolNavState}
      (execution : PoolInsuranceStep w.progId insPool key cap a.insurance b.insurance)
      (buffer : b.buffer = a.buffer)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | bufferModule {a b : PoolNavState} (execution : PoolBufferStep w.progId bufPool key a.buffer b.buffer)
      (insurance : b.insurance = a.insurance)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
/-- Every edge is retained in the trace, so the theorem can quantify over every intermediate market. -/
inductive CompiledCorePoolTrace (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → List (PoolNavState × PoolNavState) → PoolNavState → Prop
  | refl (a : PoolNavState) : CompiledCorePoolTrace w key insPool bufPool cap a [] a
  | snoc {a b c : PoolNavState} {log : List (PoolNavState × PoolNavState)}
      (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
      (step : CompiledCorePoolStep w key insPool bufPool cap b c) :
      CompiledCorePoolTrace w key insPool bufPool cap a (log ++ [(b, c)]) c
/-- A single insurance accounting step preserves arbitrary positive shares. -/
theorem insPoolStep_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : InsPoolStep cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  cases step
  all_goals grind
/-- Exact insurance traces preserve positive shares across resolution as well. -/
theorem insPoolTrace_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (trace : InsPoolTrace cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  induction trace with
  | refl => exact positive
  | snoc trace step ih => exact insPoolStep_positive step ih
private theorem insurance_view_zero {a b : PoolNavState} {cap : Nat}
    (trace : InsPoolTrace cap a.insurance b.insurance) (zero : ResolvedFrontedZero a.market) :
    ResolvedFrontedZero b.market := fun resolved =>
  UInt64.toNat_inj.mp (insPoolTrace_res_implies_f_zero trace
    (fun status => congrArg UInt64.toNat (zero (of_decide_eq_true status))) (decide_eq_true resolved))
/-- Each edge has exact loss accounting, fair non-charge buffer NAV, and the Core fronting-event cap. -/
def PoolNavEdgeFacts (cap : Nat) (a b : PoolNavState) : Prop :=
  InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
    (b.buffer.cumCharged = a.buffer.cumCharged →
      a.buffer.cash * b.buffer.totalShares ≤ b.buffer.cash * a.buffer.totalShares) ∧
    ((acctMktInsFronted a.market).toNat < (acctMktInsFronted b.market).toNat →
      (acctMktInsFronted b.market).toNat * 10000 ≤
        ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * cap)
/-- All financial evidence on a Core edge is derived from its actual compiled execution. -/
theorem compiledCorePoolStep_facts
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    (step : CompiledCorePoolStep w key insPool bufPool cap a b) (good : a.Good) :
    b.Good ∧ PoolNavEdgeFacts cap a b := by
  obtain ⟨zero, cash, positive, bufferPositive⟩ := good
  cases step with
  | core e authority nonzero unsigned _ _ _ bps shares buffer =>
    obtain ⟨ins, -, zero2⟩ := compiled_core_liveOp_tracked_market_ins_buf_laws w key e.op
      e.bounds e.inv e.policy e.token2022 e.signer e.scope e.run e.old e.new e.live1 e.live2 zero
    have result := unsigned_insurance_law_endpoints a.insuranceShares ins e.live1 e.live2
      authority nonzero unsigned zero
    refine ⟨⟨zero2, congrArg BufferState.cash buffer, shares ▸ positive, buffer ▸ bufferPositive⟩,
      by simpa only [PoolNavState.insurance, shares, bps] using result.2.1,
      buffer ▸ (buffer_law_accounting a.buffer b.market).1, fun noCharge => ?_,
      by simpa only [bps] using result.2.2.2⟩
    rw [buffer] at noCharge ⊢
    dsimp only [bufferLawPost] at noCharge ⊢
    exact Nat.mul_le_mul_right _ (by omega)
  | insuranceModule execution buffer endpoint =>
    obtain ⟨insurance, front⟩ := poolInsuranceStep_refines execution
    exact ⟨⟨insurance_view_zero insurance zero, endpoint, insPoolTrace_positive insurance positive,
      buffer ▸ bufferPositive⟩, insurance, buffer ▸ .refl _, fun _ => buffer ▸ Nat.le_refl _,
      fun lt => absurd front (Nat.ne_of_gt lt)⟩
  | bufferModule execution insurance endpoint =>
    have insTrace : InsPoolTrace cap a.insurance b.insurance := insurance ▸ .refl _
    obtain ⟨bufferTrace, bufferPositive2, fair, -⟩ := poolBufferStep_refines execution bufferPositive
    exact ⟨⟨insurance_view_zero insTrace zero, endpoint, insPoolTrace_positive insTrace positive,
      bufferPositive2⟩, insTrace, bufferTrace, fun _ => fair,
      fun lt => absurd (congrArg (·.2.1) insurance) (Nat.ne_of_gt lt)⟩
/-- Compiled interleavings refine both exact accounting traces for arbitrary existing positive shares.
Every logged endpoint retains zero resolved fronting and exact buffer cash.
Each non-charge edge preserves buffer NAV, while cumulative charges telescope exactly. -/
theorem compiled_core_and_pool_trace_nav
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    {log : List (PoolNavState × PoolNavState)}
    (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
    (zero : ResolvedFrontedZero a.market)
    (cash : a.buffer.cash = (acctMktBuffer a.market).toNat)
    (positive : 0 < a.insuranceShares) (bufferPositive : 0 < a.buffer.totalShares) :
    InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧ b.Good ∧
      (∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2) ∧
      (acctMktStatus a.market ≠ STATUS_RESOLVED → acctMktStatus b.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance a.market).toNat + (acctMktInsFronted a.market).toNat) * b.insuranceShares ≤
          ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * a.insuranceShares) ∧
      a.buffer.cash + (b.buffer.cumIn - a.buffer.cumIn) =
        b.buffer.cash + (b.buffer.cumOut - a.buffer.cumOut) +
          (b.buffer.cumCharged - a.buffer.cumCharged) := by
  obtain ⟨ins, buf, good, edges⟩ : InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
      b.Good ∧ ∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2 := by
    induction trace with
    | refl => exact ⟨.refl _, .refl _, ⟨zero, cash, positive, bufferPositive⟩, by simp⟩
    | @snoc mid last _ _ step ih =>
      obtain ⟨ins, buf, good, edges⟩ := ih
      obtain ⟨lastGood, facts⟩ := compiledCorePoolStep_facts step good
      exact ⟨ins.trans facts.1, bufferTrace_trans buf facts.2.1, lastGood, fun edge member =>
        (List.mem_append.mp member).elim (edges edge) fun h =>
          (List.mem_singleton.mp h) ▸ ⟨good, lastGood, facts⟩⟩
  refine ⟨ins, buf, good, edges, fun active1 active2 => ?_, bufferTrace_cash_conservation buf⟩
  simp only [PoolNavState.insurance, decide_eq_false active1, decide_eq_false active2] at ins
  exact (insPoolTrace_nav_nondecreasing positive ins).2 rfl
/-- The compiled insurance withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_insurance_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 0 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
  obtain ⟨w, parsed, facts⟩ := insModule_withdraw_share_burn room hi kind run
  cases parse.unique parsed
  subst core
  exact (facts own len magic mktId layout link contract).2.2.2.2.2.2.1
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
