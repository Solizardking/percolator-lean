import Percolator.Verify.AbstractCoreLiveRefresh
import Percolator.Verify.AbstractExactCoreSpecLiqSweep

namespace Percolator.Verify.AbstractCoreLiveSweep

open AbstractCoreLiveInsBuf AbstractCoreLiveRefresh LeanSVM LeanSVM.Verify TypedChainComposition AbstractInsuranceSpecs
open TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreInsBufLink AbstractTradeWire1
open Percolator.Core.Kernels.Specs
attribute [local instance] refresh_require_market

/-- Compiled frame operations provide combined insurance and buffer steps with exact endpoint cash. -/
theorem compiled_frame_liveOps_combined_ins_buf_steps
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid poolKey : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) (exec : CoreBufExecution op m1 m2)
    (authority : acctMktInsuranceAuth m1 = poolKey) (nonzero : poolKey ≠ Pubkey.zero)
    (unsigned : poolKey ∉ sg) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 ∧
      CombinedInsStep pid poolKey (acctMktMaxFrontBps m1).toNat
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
          decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
      ∃ a b, CombinedBufStep pid poolKey a b ∧ BufferTrace a b ∧
        a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat := by
  have fields := compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2
  obtain ⟨insRecord, bufRecord⟩ := frame_records (sg := sg) op scope fields
  obtain ⟨ins, buf, combined, trace⟩ := compiled_core_dispatch_ins_buf_laws op exec
    insRecord bufRecord live1 live2 authority nonzero unsigned
  exact ⟨ins, buf, (ins_buf_laws_of_fields_eq (perc := pid) (sg := sg) fields zero).2.2, combined, trace⟩

private theorem settle_effect_transport {M N P : Market}
    (effect : SettleEffect M N) (fields : MarketInsBufEq N P) :
    SettleEffect M P := by
  obtain ⟨cash, front, buffer, status, bps⟩ := fields
  constructor
  · simpa only [cash, front, status, bps] using effect.1
  · simpa only [buffer] using effect.2

open AbstractExactCoreSpecLiqModel (closeM clearM mode0M adlM debitM setSide) in
private theorem closeM_fields (long wd : Bool) (M : Market) (raw : UInt64) :
    MarketInsBufEq M (closeM long wd M raw) ∧ MarketInsBufEq M (clearM long wd M raw) := by
  unfold clearM closeM setSide
  split
  all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

open AbstractExactCoreSpecLiqModel (closeM mode0M adlM debitM) in
/-- The exact `mode = 0` market model moves no cash and at most flips an active market to wind-down. -/
theorem mode0_settle (side : UInt8) (M : Market) (L : Leg) (raw : UInt64)
    (live : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN) :
    SettleEffect M (debitM (mode0M side M raw) L raw) := by
  have debit (N : Market) : MarketInsBufEq N (debitM N L raw) := by
    unfold debitM
    split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine settle_effect_transport ?_ (debit _)
  unfold mode0M adlM
  split
  · exact settle_effect_transport (effect_keep rfl rfl rfl rfl rfl) (closeM_fields ..).1
  · split
    · exact settle_effect_transport (effect_flip M (live.resolve_right ‹_›)) (closeM_fields ..).1
    · exact effect_keep rfl rfl rfl rfl rfl

theorem clearDeadLeg_effect
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ u : DMPCtx c metas sg ix pid, c.accts (u.b.key 1) = some u.oM ∧
      SettleEffect (Market.read u.b.sPre (u.b.dataPtr 1))
        (Market.read post (u.b.dataPtr 1)) := by
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  have pf := u.pf
  refine ⟨u, u.hM, ?_⟩
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sc, clock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨clockM, clockS⟩ := o13_clock (room.mono (by omega)) clock
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec _ _ _ _ _ _ find
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  obtain ⟨rr, settled, settle, h⟩ := (bind_ok_iff ..).mp h
  have shape := settle_effect (s := sc) (t := settled) (ret := rr) pf hi slot true rfl rfl rfl rfl
    (o13_room room clockS (by omega)) settle
  have cert := o13_settle_cert pf hi (o13_room room clockS (by omega)) (o10_first first hi) settle
  obtain ⟨fresh, mem, stack, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (o13_room room (clockS.trans cert.2.1) (by omega)) h
  obtain ⟨q, -, -⟩ := AbstractExactCoreSpecLiqClear.clearTail_exact pf hi _ _ _ slot Ctx.init
    (o13_room room ((clockS.trans cert.2.1).trans stack) (by omega)) rest
  have freshM := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h)
  have preM : Market.read sc (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockM (fun _ _ h => h)
  refine preM ▸ settle_effect_transport shape ?_
  rw [q.rm, ← freshM]
  exact (closeM_fields ..).2

/-- Dead-leg clearing derives its financial shapes from settlement and the compiled clearing tail. -/
theorem compiled_clearDeadLeg_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .clearDeadLeg sg m1 m2 ∧ CoreBufLiveOpRecord .clearDeadLeg sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨u, -, effect⟩ := clearDeadLeg_effect bounds run
  obtain ⟨v, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  obtain ⟨ins, buf⟩ := effect_shapes effect u.rdM read
  exact ⟨u.b.key 1, u.oM, m2, u.hM, hm2, settle_laws_of_shapes ins buf⟩

variable {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} {m1 m2 : ChainAcct}
include pf

/-- Exact market routing, including the branch with outstanding resolved claims. -/
theorem sweepResolvedDust_market_eq (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    Market.read t m = if (Market.read s m).totalPosPnl = 0 then
      (TypedDustRouting.dustSweepSpec
        (decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
        (Dex.readBytes ByteArray.empty) (Market.read s m)).2 else Market.read s m := by
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · rw [ite_eq_left pos]
    have eqM := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2
    exact eqM.trans ((AbstractCoreInsBufLink.dustSweepSpec_snd_indep) _ _ _ _ _ _)
  · have q := AbstractExactCoreSpecLiqSweep.sweepResolvedDust_exact (pf.leg (i := 0) (by decide)) Ctx.init run
    simpa only [AbstractExactCoreSpecLiqModel.sweepQ, pos, ↓reduceIte] using q.rm

theorem resolved_sweep_common (res : (Market.read s m).status = STATUS_RESOLVED)
    (front0 : (Market.read s m).insFronted = 0)
    (hAuth : (Market.read s m).insuranceAuth = (mktOf m1).insuranceAuth)
    (hIns : (Market.read s m).insurance = (mktOf m1).insurance)
    (hBuf : (Market.read s m).buffer = (mktOf m1).buffer)
    (after : mktOf m2 = Market.read t m)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    acctMktStatus m2 = STATUS_RESOLVED ∧
    (acctMktInsFronted m2).toNat = 0 ∧
    (acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) ∧
    (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧
    (mktOf m2).totalPosPnl = (Market.read s m).totalPosPnl := by
  have route := after.trans (sweepResolvedDust_market_eq pf res run)
  have mono (auth : acctMktInsuranceAuth m1 ≠ Pubkey.zero) :
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat := by
    change (mktOf m1).insurance.toNat ≤ (mktOf m2).insurance.toNat
    rw [← hIns, after]
    have f := pf.leg (i := 0) (by decide)
    have c := (Ctx.init : Ctx s s d m p (Core.Kernels.legPtrAt p 0) _ _ _ _)
    have authRead : readPubkey s (Market.ptr_insuranceAuth m) ≠ Pubkey.zero := fun z => auth (hAuth.symm.trans z)
    have h := run
    unfold Core.Kernels.sweepResolvedDust at h
    ctx_peel h
    split at h
    · ctx_peel h
      simp only [decide_eq_false authRead, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
        rw [c.rm]
        u64_arith
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact Nat.le_refl _
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · obtain ⟨-, front, -, -, buf⟩ :=
      (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos res run).2.2.1
    rw [ite_eq_left pos] at route
    refine ⟨?_, congrArg UInt64.toNat ((congrArg Market.insFronted after).trans front), mono, ?_, ?_⟩
    · exact (congrArg Market.status route).trans ((AbstractCoreInsBufLink.dustSweepSpec_status ..).trans res)
    · change (mktOf m2).buffer.toNat ≤ (mktOf m1).buffer.toNat
      rw [after, buf, hBuf]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    · exact (congrArg Market.totalPosPnl route).trans (AbstractCoreInsBufLink.dustSweepSpec_totalPosPnl ..)
  · rw [ite_eq_right pos] at route
    exact ⟨(congrArg Market.status route).trans res,
      congrArg UInt64.toNat ((congrArg Market.insFronted route).trans front0), mono,
      Nat.le_of_eq (congrArg UInt64.toNat ((congrArg Market.buffer route).trans hBuf)),
      congrArg Market.totalPosPnl route⟩

theorem resolution_sweep_records (status : (mktOf m1).status = STATUS_WINDDOWN)
    (read : Market.read s m = {mktOf m1 with
      status := STATUS_RESOLVED, insFronted := 0
      resolvedNum := min (mktOf m1).realizedPool (mktOf m1).totalPosPnl,
      resolvedDen := (mktOf m1).totalPosPnl})
    (after : mktOf m2 = Market.read t m)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    CoreLiveOpRecord .resolveMarket [] m1 m2 ∧ BufResolvedSweep m1 m2 := by
  have res : (Market.read s m).status = STATUS_RESOLVED := by rw [read]
  have route := sweepResolvedDust_market_eq pf res run
  obtain ⟨status2, zero, cash, buffer, tot⟩ := resolved_sweep_common pf res
    (by rw [read]) (by rw [read]) (by rw [read]) (by rw [read]) after run
  exact ⟨⟨status2, zero, cash⟩, Or.inl status, status2, zero, buffer,
    Nat.le_of_eq (congrArg UInt64.toNat (tot.trans (by rw [read]))),
    by simp only [bufPreSweep, status, ↓reduceIte, ← read, after, route]⟩

end Percolator.Verify.AbstractCoreLiveSweep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveSweep."
