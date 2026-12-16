import Percolator.Verify.AbstractCoreLiveSweep

namespace Percolator.Verify.AbstractCoreLiveClaim

open AbstractCoreLiveInsBuf AbstractCoreLiveRefresh AbstractCoreLiveSweep LeanSVM LeanSVM.Verify TypedChainComposition
open AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty LeanSVM.Verify.PeelFrameAuto
open AbstractCoreInsBufLink AbstractTradeWire1 Percolator.Core.Kernels.Specs Percolator.Core.Kernels
attribute [local instance] refresh_require_market

/-- Resolution derives both financial laws and establishes zero fronting from compiled execution. -/
theorem compiled_resolveMarket_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .resolveMarket sg m1 m2 ∧ CoreBufLiveOpRecord .resolveMarket sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  obtain ⟨⟨v, d0, m0, -, hm0, -, status, -⟩, b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ :=
    AbstractSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain rfl : m = m0 := Option.some.inj (hm.symm.trans hm0)
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) :=
    (writes.weaken fun _ => TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1).trans_same
      ((sweepResolvedDust_frame pf sweep).weaken fun _ h => h.elim
        (TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 ∘ inFieldSpans_inSpan pf.vd (by decide))
        (TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 ∘ inFieldSpans_inSpan pf.vm (by decide)))
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨ins, buf⟩ := resolution_sweep_records pf status read postRead sweep
  exact ⟨b.mktKey, m, m2, hm, hm2, ins, ⟨status, buf⟩,
    mktInsStepLaw_of_any_core_liveOp .resolveMarket ins,
    mktBufStepLaw_of_any_core_buf_liveOp .resolveMarket ⟨status, buf⟩, fun _ => UInt64.toNat_inj.mp ins.2.1⟩

/-- Resolution's explicit zero-fronting write survives the compiled dust sweep. -/
theorem compiled_resolveMarket_resolvedFrontedZero
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      ResolvedFrontedZero m2 :=
  let ⟨key, m1, m2, h1, h2, _, _, _, _, zero⟩ := compiled_resolveMarket_ins_buf_laws bounds run
  ⟨key, m1, m2, h1, h2, zero⟩

private theorem claim_tail_records {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {m1 m2 : ChainAcct} {pay pp : UInt64}
    (before : mktOf m1 = Market.read s m) (after : mktOf m2 = Market.read t m)
    (status : (mktOf m1).status = STATUS_RESOLVED) (zero1 : ResolvedFrontedZero m1)
    (payout : pay = if (mktOf m1).resolvedDen = 0 then 0 else
      UInt64.ofNat (pp.toNat * (mktOf m1).resolvedNum.toNat / (mktOf m1).resolvedDen.toNat))
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) :
    CoreLiveOpRecord .claimResolved [] m1 m2 ∧ CoreBufLiveOpRecord .claimResolved [] m1 m2 := by
  obtain ⟨mid, run, read, bound⟩ : ∃ mid, sweepResolvedDust d m mid = .ok () t ∧
      Market.read mid m = {mktOf m1 with
        realizedPool := (mktOf m1).realizedPool - pay
        totalPosPnl := (mktOf m1).totalPosPnl - pp} ∧
      pp.toNat ≤ (mktOf m1).totalPosPnl.toNat := by
    rw [before]
    clear before after status zero1 payout
    have f := pf.leg hi
    have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
    repeat' (first | ctx_peel_step h | unlet_run h | split at h)
    all_goals
      obtain ⟨_, mid, free, sweep⟩ := (bind_ok_iff ..).mp h
      have same := (AbstractTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
      refine ⟨mid, sweep, ?_, ?_⟩
      · rw [same, c.rm]
        all_goals
          try have zpay : pay = 0 := u64_eq_zero_of_not_pos (by assumption)
          try have zpp : pp = 0 := u64_eq_zero_of_not_pos (by assumption)
          simp_all only [UInt64.sub_zero]
      · try dsimp only at *
        try have zpp : pp = 0 := u64_eq_zero_of_not_pos (by assumption)
        u64_arith
  have res : (Market.read mid m).status = STATUS_RESOLVED := read ▸ status
  obtain ⟨status2, zero, cash, buffer, tot0⟩ := resolved_sweep_common pf
    res (read ▸ zero1 status) (by rw [read]) (by rw [read]) (by rw [read]) after run
  have le := UInt64.le_iff_toNat_le.mpr bound
  have totNat : (mktOf m2).totalPosPnl.toNat = (mktOf m1).totalPosPnl.toNat - pp.toNat := by
    rw [tot0, read, UInt64.toNat_sub_of_le _ _ le]
  have pre : bufPreSweep m1 m2 = Market.read mid m := by
    rw [bufPreSweep, ite_eq_right (status ▸ by decide)]
    dsimp only
    rw [show (mktOf m1).totalPosPnl.toNat - (mktOf m2).totalPosPnl.toNat = pp.toNat by omega, ← payout, read,
      ← UInt64.toNat_sub_of_le _ _ le, UInt64.ofNat_toNat]
  exact ⟨⟨status, status2, zero, cash⟩, status, .inr status, status2, zero, buffer,
    (⟨by omega, by rw [pre, after, sweepResolvedDust_market_eq pf res run]⟩ : _ ∧ _)⟩

private def claimResolvedBody (d m p idx : Ptr) : SolanaM Unit := do
  let pp ← Leg.get_posPnl (legPtrAt p idx)
  let num ← Market.get_resolvedNum m
  let den ← Market.get_resolvedDen m
  let pay ← if den == 0 || pp == 0 then pure 0 else LeanSVM.Math.mulDiv64 pp num den
  if pay > 0 then
    let _ ← Market.sub_realizedPool m pay
    let _ ← Dex.sub_totalResidual d pay
    let _ ← PortfolioHeader.add_capital p pay
    let _ ← Dex.add_totalCapital d pay
  if pp > 0 then
    let _ ← Market.sub_totalPosPnl m pp
  Leg.set_posPnl (legPtrAt p idx) 0
  freeLegIfEmpty p idx
  sweepResolvedDust d m

theorem claimResolved_body_records {d m p idx : Ptr} (pf : PFrame d m p)
    (hi : idx.toNat < 8) {s post : SvmState} {m1 m2 : ChainAcct} (room : StackRoom s 8)
    (before : mktOf m1 = Market.read s m) (after : mktOf m2 = Market.read post m)
    (status : (mktOf m1).status = STATUS_RESOLVED) (zero : ResolvedFrontedZero m1)
    (h : claimResolvedBody d m p idx s = .ok () post) :
    CoreLiveOpRecord .claimResolved [] m1 m2 ∧ CoreBufLiveOpRecord .claimResolved [] m1 m2 := by
  unfold claimResolvedBody at h
  svm_peel_all h
  rcases dmp_ifRun h with ⟨cond, h⟩ | ⟨cond, h⟩
  · rw [pure_bind] at h
    refine claim_tail_records pf hi before after status zero ?_ h
    change (_ == 0 || _ == 0) = true at cond
    rcases (Bool.or_eq_true ..).mp cond with den | hpp
    · rw [before, show (Market.read s m).resolvedDen = 0 from eq_of_beq den, ite_eq_left rfl]
    · simp only [eq_of_beq hpp, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_div]
      split
      all_goals rfl
  · obtain ⟨pay, paid, divideRun, h⟩ := (bind_ok_iff ..).mp h
    have step := mulDiv64_step room divideRun
    have nonzero : (Market.read s m).resolvedDen ≠ 0 := fun z =>
      cond (by simp only [show s.readU64 (m + Market.resolvedDenOff) = 0 from z, beq_self_eq_true, Bool.true_or])
    refine claim_tail_records pf hi (before.trans (Market.read_eq_of_memStackOr pf.vm step.2.2.2.1
      fun _ _ h => h).symm) after status zero ?_ h
    rw [before, ite_eq_right nonzero]
    exact AbstractExactCoreSpecLiqModel.u64_eq_ofNat step.2.1

theorem claimResolved_prefix
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (u : DMPCtx c metas sg ix pid) (idx : UInt64),
      c.accts (u.b.key 1) = some u.oM ∧ idx.toNat < 8 ∧
      (Market.read u.b.sPre (u.b.dataPtr 1)).status = STATUS_RESOLVED ∧
      claimResolvedBody (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx
        (u.b.sPreCpi hCpi) = .ok () post := by
  unfold Core.TradeAndLiqOps.handleClaimResolved at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, -⟩ := findLegLoop_spec _ _ _ _ _ _ find
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  exact ⟨u, idx, u.hM, hi, by assumption, h⟩

/-- Resolved claims derive their records from the compiled payout and exact dust routing. -/
theorem compiled_claimResolved_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      (ResolvedFrontedZero m1 →
        CoreLiveOpRecord .claimResolved sg m1 m2 ∧ CoreBufLiveOpRecord .claimResolved sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2) := by
  obtain ⟨u, idx, -, hi, res, bodyRun⟩ := claimResolved_prefix bounds run
  obtain ⟨v, cert⟩ := handleClaimResolved_cert w bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  refine ⟨u.b.key 1, u.oM, m2, u.hM, hm2, fun zero => ?_⟩
  have room : StackRoom (u.b.sPreCpi hCpi) 8 :=
    TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 8) (by omega)
  obtain ⟨ins, buf⟩ := claimResolved_body_records u.pf hi room
    (u.rdM.trans (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)).symm) read
    ((congrArg Market.status u.rdM).trans res) zero bodyRun
  exact ⟨ins, buf, mktInsStepLaw_of_any_core_liveOp .claimResolved ins,
    mktBufStepLaw_of_any_core_buf_liveOp .claimResolved buf, fun _ => UInt64.toNat_inj.mp ins.2.2.1⟩

def FinancialEffect (s t : SvmState) (_d m : Ptr) : Prop :=
  SettleEffect (Market.read s m) (Market.read t m)

theorem FinancialEffect.of_fields {s t : SvmState} {d m : Ptr}
    (fields : MarketInsBufEq (Market.read s m) (Market.read t m)) : FinancialEffect s t d m :=
  effect_keep fields.1 fields.2.1 fields.2.2.2.1 fields.2.2.1 fields.2.2.2.2

theorem FinancialEffect.of_mkt_eq {s t : SvmState} {d m : Ptr}
    (market : Market.read t m = Market.read s m) : FinancialEffect s t d m :=
  .of_fields (market ▸ .refl _)

theorem FinancialEffect.of_reads {s t : SvmState} {d m : Ptr}
    (_dex : Dex.read t d = Dex.read s d) (market : Market.read t m = Market.read s m) :
    FinancialEffect s t d m :=
  FinancialEffect.of_mkt_eq market

theorem FinancialEffect.trans {s t u : SvmState} {d m : Ptr}
    (a : FinancialEffect s t d m) (b : FinancialEffect t u d m) : FinancialEffect s u d m :=
  (AbstractCoreInsBufLink.effect_trans) a b

theorem financial_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : FinancialEffect s t d m :=
  .of_mkt_eq (Market.read_eq_of_memStackOr pf.vm mem fun _ _ h => h.elim)

end Percolator.Verify.AbstractCoreLiveClaim
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveClaim."
