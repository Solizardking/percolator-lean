import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.AbstractShareLedgerOpsH
import LeanSVM.Verify.Hygiene

/-! Compiled `InsuranceModule.dispatch` per-step NAV / share / receipt preservation lemmas for withdraw-queue NI. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiSteps
open LeanSVM Verify SymExec Percolator InsuranceModule TypedChainComposition TypedInsuranceSpecs
open TypedBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveClaim
open TypedCorePoolNavComplete
open AbstractCoreLiveTradeCore
open TypedCorePoolHistoryProjection AbstractShareLedgerOps TypedQueueNiMath
private theorem bufState_ext {x y : BufferState} (hc : x.cash = y.cash) (hs : x.totalShares = y.totalShares)
    (hi : x.cumIn = y.cumIn) (ho : x.cumOut = y.cumOut) (hl : x.cumCharged = y.cumCharged) : x = y := by
  cases x
  cases y
  simp_all only
/-- Two `PoolBound`s whose pool account keeps its data across the two chains read the same share count. -/
private theorem poolBound_shares_eq {w : TypedWorld} {t : Tracking w} {c1 c2 : Chain} {pool : Pubkey} {kind : UInt8}
    {m1 m2 : ChainAcct} {s1 s2 : Nat} (p1 : PoolBound t c1 pool kind m1 s1) (p2 : PoolBound t c2 pool kind m2 s2)
    (h : ∀ p, c1.accts pool = some p → p.owner = t.moduleId → InsPoolOff.size.toNat ≤ p.data.size →
      ∃ q, c2.accts pool = some q ∧ q.data = p.data) : s2 = s1 := by
  obtain ⟨pa, hpa, hOwn, hsz, _, _, _, _, hs1⟩ := p1
  obtain ⟨pb, hpb, _, _, _, _, _, _, hs2⟩ := p2
  obtain ⟨q, hq, hd⟩ := h pa hpa hOwn hsz
  rw [← hs2, Option.some.inj (hpb.symm.trans hq), hd, hs1]
/-- Every compiled insurance liquidity step (deposit or withdraw, even when `F > 0`) preserves cash per share. -/
theorem poolInsuranceStep_cash_ratio {pid pool key : Pubkey} {cap : Nat} {a b : Nat × Nat × Nat × Bool} (step :
    PoolInsuranceStep pid pool key cap a b) (hS : 0 < a.2.2.1) : a.1 * b.2.2.1 ≤ b.1 * a.2.2.1 := by
  cases step with
  | @modDeposit input s post u room hi kind run parse _ core _ init layout link contract =>
    obtain ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := u) (b := ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, front, _, _, _, _, _, hM⟩ := ref layout link contract
    have st := (hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 cap
    exact insPoolStep_cash_ratio_of_no_fronting st hS (Nat.le_of_eq front)
  | @modWithdraw input s post u room hi kind run parse _ core _ own len magic mktId burn
      layout link contract =>
    obtain ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := u) (b := ⟨n, pl, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    have st := (facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 cap
    exact insPoolStep_cash_ratio_of_no_fronting st hS (Nat.le_of_eq facts.2.2.2.2.2.2.2.2.1)
/-- A frame whose sole dirty key is a 136-byte receipt leaves market and both pools, hence both NAV views, as is. -/
theorem ins_rec_frame_preserves_nav {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} {rec : Pubkey} {ra : ChainAcct}
    (hRec : a.chain.accts rec = some ra) (hRecSz : ra.data.size = InsRecOff.size.toNat) (frame : AgaveAuto.AccountFrame
    a.chain b.chain (fun k => k = rec)) (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧ b.nav.buffer.cumOut =
    a.nav.buffer.cumOut ∧ b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) : b.nav.insurance = a.nav.insurance ∧
    b.nav.buffer = a.nav.buffer ∧ (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
  have neRec {k : Pubkey} {acct : ChainAcct} (hk : a.chain.accts k = some acct)
      (hSz : acct.data.size ≠ InsRecOff.size.toNat) : k ≠ rec := fun eq => by
    subst k
    exact hSz (congrArg (fun x : ChainAcct => x.data.size)
      (Option.some.inj (hk.symm.trans hRec)) |>.trans hRecSz)
  have mData : b.nav.market.data = a.nav.market.data := by
    have hNe : t.key ≠ rec := neRec a.bound.market (by
      have hL := a.bound.live.2.1
      change a.nav.market.data.size = 464 at hL
      change a.nav.market.data.size ≠ 136
      omega)
    obtain ⟨m', hm', _, hmd, _⟩ := frame.present t.key a.nav.market hNe a.bound.market
    exact congrArg ChainAcct.data (Option.some.inj (b.bound.market.symm.trans hm')) |>.trans hmd
  have poolSh {pool : Pubkey} {kind : UInt8} {s1 s2 : Nat} (p1 : PoolBound t a.chain pool kind a.nav.market s1)
      (p2 : PoolBound t b.chain pool kind b.nav.market s2) : s2 = s1 :=
    poolBound_shares_eq p1 p2 fun pa hpa _ hsz =>
      let ⟨pc, hpc, _, hpd, _⟩ := frame.present pool pa (neRec hpa (by
        change 168 ≤ pa.data.size at hsz
        change pa.data.size ≠ 136
        omega)) hpa
      ⟨pc, hpc, hpd⟩
  have insSh := poolSh a.bound.insurancePool b.bound.insurancePool
  have bufSh := poolSh a.bound.bufferPool b.bound.bufferPool
  have hIns : b.nav.insurance = a.nav.insurance := by
    simp only [PoolNavState.insurance, acctMktInsurance, acctMktInsFronted, acctMktStatus,
      mData, insSh]
    rfl
  have hBufCash : b.nav.buffer.cash = a.nav.buffer.cash := by
    rw [b.bound.cash, a.bound.cash]
    simp only [acctMktBuffer, mData]
  have hBuf : b.nav.buffer = a.nav.buffer := bufState_ext hBufCash bufSh counters.1 counters.2.1 counters.2.2
  refine ⟨hIns, hBuf, fun hZero hRes => ?_⟩
  have hResA : acctMktStatus a.nav.market = STATUS_RESOLVED := by
    simpa only [acctMktStatus, mData] using hRes
  simpa only [acctMktInsFronted, mData] using hZero hResA
/-- Compiled `InsuranceModule.dispatch` Ops 3/4/5 (close, request, cancel) or an invalid ix keep both NAV views. -/
theorem ins_queue_dispatch_preserves_nav {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds a.chain metas sg ix) (opKind :
    ix.size = 0 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix
    0).toNat) (exec : b.chain = executeChainTxnWithCpi a.chain t.moduleId InsuranceModule.dispatch metas sg ix hCpi)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧ b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
    b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) : b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer
    ∧ (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
  have sameChain (hEq : b.chain = a.chain) :
      b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
        (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
    have hNav := bound_stutter (congrArg (fun c => c.accts t.key) hEq)
      (congrArg (fun c => c.accts t.insPool) hEq)
      (congrArg (fun c => c.accts t.bufPool) hEq) counters
    exact ⟨congrArg PoolNavState.insurance hNav, congrArg PoolNavState.buffer hNav,
      fun hz => (congrArg PoolNavState.market hNav).symm ▸ hz⟩
  have runOp {op : UInt8} (hOp : byteArrayRead ix 0 = op)
      (hStep : ∀ (n : UInt64) (first : AccountView) (sl : LeanSVM.ByteSlice) (pid : Ptr) post,
        Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) =
          .ok (n, first, sl, pid) (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) →
        (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi).readU8 sl.ptr = op →
        InsuranceModule.dispatch ACC_MEM_LO
          (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) = .ok () post →
        ∃ rec ra, a.chain.accts rec = some ra ∧ ra.data.size = InsRecOff.size.toNat ∧
          AgaveAuto.AccountFrame a.chain (commitTx a.chain metas sg post) (fun k => k = rec)) :
      b.nav.insurance = a.nav.insurance ∧ b.nav.buffer = a.nav.buffer ∧
        (ResolvedFrontedZero a.nav.market → ResolvedFrontedZero b.nav.market) := by
    by_cases hsz : ix.size = 0
    · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inl hsz)))
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        a.chain metas sg ix t.moduleId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 a.chain metas sg ix t.moduleId bounds 0
        (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at read
      unfold executeChainTxnWithCpi at exec
      dsimp only at exec
      cases run : InsuranceModule.dispatch ACC_MEM_LO
          (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) with
      | err _ _ => exact sameChain (by simpa only [run] using exec)
      | ok res post =>
        cases res
        have hCommit : b.chain = commitTx a.chain metas sg post := by
          simpa only [run] using exec
        obtain ⟨rec, ra, hRec, hSz, frame⟩ := hStep _ _ _ _ post parsed read run
        exact ins_rec_frame_preserves_nav hRec hSz (hCommit ▸ frame) counters
  rcases opKind with hZero | h3 | h4 | h5 | hHi
  · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inl hZero)))
  · exact runOp h3 fun _ _ _ _ _ p r d =>
      let ⟨rec, ra, _, hR, _, _, hS, _, _, _, fr⟩ :=
        ins_close_commit_effect bounds (ins_dispatch_close_run p r d)
      ⟨rec, ra, hR, hS, fr⟩
  · exact runOp h4 fun _ _ _ _ _ p r d => by
      have req := ins_dispatch_request_run p r d
      unfold InsuranceModule.handleRequestWithdraw at req
      obtain ⟨k, u, hPeek, hReq⟩ := (bind_ok_iff ..).mp req
      have hu : u = serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi := by
        unfold InsuranceModule.peekPoolKind at hPeek
        svm_symexec hPeek
        split at hPeek
        · svm_symexec hPeek
          exact hpost
        · cases hPeek
          rfl
      rw [hu] at hReq
      obtain ⟨rec, ra, _, hR, _, _, hS, _, _, _, _, _, _, _, _, fr, _, _⟩ :=
        ins_request_commit_effect bounds hReq
      exact ⟨rec, ra, hR, hS, fr⟩
  · exact runOp h5 fun _ _ _ _ _ p r d =>
      let ⟨rec, ra, _, hR, _, _, hS, _, _, _, _, _, _, _, fr, _⟩ :=
        ins_cancel_commit_effect bounds (ins_dispatch_cancel_run p r d)
      ⟨rec, ra, hR, hS, fr⟩
  · exact sameChain (exec.trans (ins_compiled_invalid_eq bounds (Or.inr hHi)))
/-- Owner separation (`ownerRule`) for a Core step with `t.moduleId ≠ w.progId` keeps both pools' share counts. -/
theorem core_ownerRule_preserves_pool_shares {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} (hDisj : t.moduleId ≠
    w.progId) (hExt : AgaveExternalIxStep w.progId w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners a.chain
    b.chain) : b.nav.insuranceShares = a.nav.insuranceShares ∧ b.nav.buffer.totalShares = a.nav.buffer.totalShares := by
  have sh {pool : Pubkey} {kind : UInt8} {s1 s2 : Nat} (p1 : PoolBound t a.chain pool kind a.nav.market s1)
      (p2 : PoolBound t b.chain pool kind b.nav.market s2) : s2 = s1 :=
    poolBound_shares_eq p1 p2 fun p hp hOwn _ =>
      let ⟨_, _, hEq⟩ := hExt.ownerRule pool p hp (hOwn ▸ hDisj)
      ⟨_, hEq, rfl⟩
  exact ⟨sh a.bound.insurancePool b.bound.insurancePool, sh a.bound.bufferPool b.bound.bufferPool⟩
/-- Owner separation preserves every `ProtectedInsReceipt` across Core execution (only lamports may grow). -/
theorem core_ownerRule_preserves_receipt {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} {pool rKey pOwner :
    Pubkey} {sh p unlock xCap lastDep : Nat} (hDisj : t.moduleId ≠ w.progId) (hExt : AgaveExternalIxStep w.progId
    w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners a.chain b.chain) (hRec : ProtectedInsReceipt a.chain
    t.moduleId pool rKey pOwner sh p unlock xCap lastDep) : ProtectedInsReceipt b.chain t.moduleId pool rKey pOwner sh p
    unlock xCap lastDep := by
  obtain ⟨acct, hGet, hOwn, hRest⟩ := hRec
  obtain ⟨lam', _, hPost⟩ := hExt.ownerRule rKey acct hGet (hOwn ▸ hDisj)
  exact ⟨{ acct with lamports := lam' }, hPost, hOwn, hRest⟩
/-- A read-only buffer pool across a committed insurance tx gives `b.nav.buffer = a.nav.buffer`. -/
theorem ins_commit_derives_buf_eq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} {metas : List TxAccMeta} {sg :
    List Pubkey} {post : SvmState} (commit : b.chain = commitTx a.chain metas sg post) (bufRO : ∀ m ∈ metas,
    m.isWritable = true → m.key ≠ t.bufPool) (mktBufEq : acctMktBuffer b.nav.market = acctMktBuffer a.nav.market)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧ b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
    b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) : b.nav.buffer = a.nav.buffer := by
  have hBufAcct : b.chain.accts t.bufPool = a.chain.accts t.bufPool :=
    commit ▸ TypedWithdrawQueueNiAgave.receipt_readOnly_frame a.chain metas sg post bufRO
  exact bufState_ext (by rw [b.bound.cash, a.bound.cash, mktBufEq])
    (poolBound_shares_eq a.bound.bufferPool b.bound.bufferPool fun p hp _ _ => ⟨p, hBufAcct.trans hp, rfl⟩)
    counters.1 counters.2.1 counters.2.2
/-- A read-only insurance pool across a committed buffer tx gives `b.nav.insurance = a.nav.insurance`. -/
theorem buf_commit_derives_ins_eq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t} {metas : List TxAccMeta} {sg :
    List Pubkey} {post : SvmState} (commit : b.chain = commitTx a.chain metas sg post) (insRO : ∀ m ∈ metas,
    m.isWritable = true → m.key ≠ t.insPool) (mktInsEq : acctMktInsurance b.nav.market = acctMktInsurance a.nav.market ∧
    acctMktInsFronted b.nav.market = acctMktInsFronted a.nav.market ∧ acctMktStatus b.nav.market = acctMktStatus
    a.nav.market) : b.nav.insurance = a.nav.insurance := by
  have hInsAcct : b.chain.accts t.insPool = a.chain.accts t.insPool :=
    commit ▸ TypedWithdrawQueueNiAgave.receipt_readOnly_frame a.chain metas sg post insRO
  have hShares : b.nav.insuranceShares = a.nav.insuranceShares :=
    poolBound_shares_eq a.bound.insurancePool b.bound.insurancePool fun p hp _ _ => ⟨p, hInsAcct.trans hp, rfl⟩
  unfold PoolNavState.insurance
  rw [hShares, mktInsEq.1, mktInsEq.2.1, mktInsEq.2.2]

end Percolator.Verify.AbstractInsQueueNiSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiSteps."
