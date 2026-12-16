import Percolator.Verify.AbstractCorePoolNavVault
namespace Percolator.Verify.AbstractCorePoolNav
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveFields
open AbstractCoreLiveRefresh AbstractCoreLiveSweep AbstractCoreLiveClaim AbstractCoreLiveTradeCore
open AbstractCoreLiveTradeSettle AbstractCoreLiveMatcherPrefix AbstractCoreLiveLiqEffects
open TypedModuleMathAndIns AbstractCoreInsBufLink
open LeanSVM.Verify.AgaveAuto Percolator.TypedAccounts AbstractVaultSpecs
open AbstractTradeWire1 AbstractTradeWire3
open Percolator.Core.Kernels.Specs
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases TypedLiqId TypedLiqEnv4 AbstractKernelInvPfl
section
variable (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}
/-- The compiled refreshLeg handler covers any tracked live market. -/
theorem compiled_refreshLeg_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 :=
  let ⟨u, _, shapes⟩ := refreshLeg_shapes bounds run
  let ⟨_, cert⟩ := refreshLeg_cert bounds run
  dmp_laws_of_writes u cert.1 old new live1 live2 zero fun read _ =>
    let ⟨ins, buf⟩ := shapes u.rdM read
    ⟨mktInsStepLaw_of_insSettleShape ins, mktBufStepLaw_of_settleChargeRecord ins buf⟩
/-- The compiled clearDeadLeg handler covers any tracked live market. -/
theorem compiled_clearDeadLeg_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, -, effect⟩ := clearDeadLeg_effect bounds run
  obtain ⟨_, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  refine dmp_laws_of_writes u cert.1 old new live1 live2 zero fun read _ => ?_
  obtain ⟨ins, buf⟩ := effect_shapes effect u.rdM read
  exact ⟨mktInsStepLaw_of_insSettleShape ins, mktBufStepLaw_of_settleChargeRecord ins buf⟩
/-- The compiled claimResolved handler covers any tracked live market. -/
theorem compiled_claimResolved_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, idx, -, hi, res, bodyRun⟩ := claimResolved_prefix bounds run
  obtain ⟨_, cert⟩ := handleClaimResolved_cert w bounds run
  refine dmp_laws_of_writes u cert.1 old new live1 live2 zero fun read zeroM => ?_
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 8) (by omega)
  obtain ⟨ins, buf⟩ := claimResolved_body_records (m1 := u.oM) (m2 := _) (s := u.b.sPreCpi hCpi)
    u.pf hi room (u.rdM.trans (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)).symm)
    read ((congrArg Market.status u.rdM).trans res) zeroM bodyRun
  exact ⟨mktInsStepLaw_of_any_core_liveOp .claimResolved ins,
    mktBufStepLaw_of_any_core_buf_liveOp .claimResolved buf⟩
/-- Wind-down preserves every other tracked market. -/
theorem compiled_startWindDown_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ := TypedSimpleWire.simple_default_run (o := .startWindDown) (by simp) run
  obtain ⟨b, active, -, ⟨m2, hm2, -, -, read⟩, others⟩ :=
    AbstractSimpleSpecs.handleStartWindDown_spec bounds defaultRun
  have status : acctMktStatus m2 = STATUS_WINDDOWN := congrArg Market.status read
  have insRecord : InsSettleShape b.mktAcct m2 := insSettleShape_flip active status
    (congrArg UInt64.toNat (congrArg Market.insurance read))
    (congrArg UInt64.toNat (congrArg Market.insFronted read)) (congrArg Market.maxFrontBps read)
  have bufRecord : CoreBufLiveOpRecord .startWindDown sg b.mktAcct m2 :=
    ⟨insRecord, 0, congrArg UInt64.toNat (congrArg Market.buffer read),
      Or.inr ⟨active, status⟩, congrArg Market.maxFrontBps read⟩
  refine tracked_laws_of_selected old new b.mkt_some (committed ▸ hm2)
    (mktInsStepLaw_of_any_core_liveOp .startWindDown insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .startWindDown bufRecord) (fun other => ?_) live1 live2 zero
  have unchanged := others key other (by simp [old])
  rw [committed, new] at unchanged
  exact insBufFieldsEq_of_market_eq
    (congrArg (fun a : ChainAcct => Market.readBytes a.data) (Option.some.inj (unchanged.trans old)))
/-- The compiled trade handler covers arbitrary tracked live markets. -/
theorem compiled_trade_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := AbstractTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (AbstractTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  change SettleEffect _ _ at effect
  rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at effect
  refine tracked_laws_of_settleEffect old new market.old hm2 before.symm read effect
    (fun other => other_market_fields_of_dirtyData_nonMkt memory old new live1 fun i mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h
      · exact Or.inl (nonMkt_slot h (by omega) dex.is.2.1 (by decide))
      · exact Or.inr fun eq => other (eq.trans (congrArg b.key (Fin.ext h)))
      · exact Or.inl (nonMkt_slot h (by omega) left.is.2.1 (by decide))
      · exact Or.inl (nonMkt_slot h (by omega) right.is.2.1 (by decide)))
    live1 live2 zero
/-- The compiled resolveMarket handler covers arbitrary tracked live markets. -/
theorem compiled_resolveMarket_tracked_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ := TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  obtain ⟨⟨v, d0, m0, -, hm0, -, status, -⟩, b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ :=
    AbstractSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain rfl : m0 = m := Option.some.inj (hm0.symm.trans hm)
  have touched : MemStackOr b.tx.sPre t fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x :=
    (writes.weaken fun _ => Or.inr).trans_same ((sweepResolvedDust_frame pf sweep).weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty := simple_dexMkt_dirty rfl rfl (b.allNonDup 0) (b.allNonDup 1) hd hm dex.2.1 market.2.1 touched
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  obtain ⟨ins, buf⟩ := resolution_sweep_records pf status read postRead sweep
  refine tracked_laws_of_selected old new hm (committed ▸ hm2)
    (mktInsStepLaw_of_any_core_liveOp (sg := sg) .resolveMarket ins)
    (mktBufStepLaw_of_any_core_buf_liveOp (sg := sg) .resolveMarket ⟨status, buf⟩)
    (fun other => other_market_fields_of_dirtyData_nonMkt dirty old (committed ▸ new) live1 fun i mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h
      · exact Or.inl (nonMkt_slot h (by decide) (acctOrEmpty_eq_of_lookup hd ▸ dex.2.1) (by decide))
      · exact Or.inr fun eq => other (eq.trans (congrArg b.tx.key (Fin.ext h))))
    live1 live2 zero
end
/-- Every matcher market and every other tracked live market obey both laws. -/
theorem compiled_tradeWithMatcher_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas signers sPost).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (_live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId signers tracked1 tracked2 ∧ MktBufStepLaw w.progId signers tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨k8, mcAcct, mktArr, reqBuf, ctxBuf, argsBuf, sPrepCpi, afterCpi, settlePre, ctx⟩ :=
    matcher_prefix hB hPol run
  let b := fullBundle hB w.progId
  have hMLen := ctx.hMLen
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) ctx.hk8Nat hMLen ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo ctx.hSpHi
      ctx.hSettleC1 ctx.hSettleC3 ctx.hSettleC4 ctx.dex ctx.taker ctx.lp ctx.mkts
      (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans ctx.hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans ctx.hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) ctx.hMktHi)))) hLoopMem
  have memory := ctx.hSettleMemPre.trans_union hLoopStack
  obtain ⟨k, _, kEq, -, -, markets⟩ := matcher_effect w hB hPol run
  obtain rfl : k = k8.toUInt64.toNat :=
    kEq.trans ((UInt8.toNat_toUInt64 k8).trans (congrArg UInt8.toNat ctx.hkByte)).symm
  by_cases hit : ∃ (j : Nat) (hj : j < k8.toUInt64.toNat), key = b.key ⟨6 + j, by omega⟩
  · obtain ⟨j, hj, same⟩ := hit
    obtain ⟨_, _, before, after, ins, buf⟩ := markets j hj
    exact tracked_laws_of_selected old new before after
      (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
      (fun other => absurd same other) live1 _live2 zero
  · have dirtyMem : MemStackOr b.sPre sPost
        (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·))) :=
      memory.weaken fun _ hx => hx.elim
        (fun ⟨j, hj, h⟩ => ⟨j, by simp [List.mem_singleton.mp hj], h⟩)
        (fun hx => let ⟨j, hj, h⟩ := b.inDirtyDataSlots_sub_inDirtySlots hx
          ⟨j, List.mem_cons_of_mem 5 hj, h⟩)
    have untouched := b.commitTx_untouched_of_memStackOr rfl dirtyMem (key := key) (fun i _ hEq mem => by
      have eqSlot {k} (hk : k < metas.length) (h : i.val = k) : b.key ⟨k, hk⟩ = key :=
        (congrArg b.key (Fin.ext h).symm).trans hEq
      simp only [List.mem_cons] at mem
      rcases mem with h | h | h | h | h
      · exact ctx.hProg4Ne (ctx.hMcOwnEq.symm.trans
          ((Option.some.inj (ctx.hMcSome.symm.trans (eqSlot (by omega) h ▸ old))) ▸ live1.1))
      · exact tracked_key_ne_of_size b old ctx.dex.is.2.1 live1 (by decide) (eqSlot (by omega) h).symm
      · exact tracked_key_ne_of_size b old ctx.taker.is.2.1 live1 (by decide) (eqSlot (by omega) h).symm
      · exact tracked_key_ne_of_size b old ctx.lp.is.2.1 live1 (by decide) (eqSlot (by omega) h).symm
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        exact hit ⟨j, List.mem_range.mp hj, hEq.symm.trans (congrArg b.key (Fin.ext eq.symm))⟩)
      (by simp [old])
    rw [new] at untouched
    exact ins_buf_laws_of_fields_eq (insBufFieldsEq_of_market_eq
      (congrArg (fun a : ChainAcct => Market.readBytes a.data) (Option.some.inj (untouched.trans old)))) zero
theorem slotsAvoid_nat_data
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {ds : List Nat} {dirty : Pubkey → Prop}
    (keys : ∀ j (hj : j < metas.length), j ∈ ds → dirty (metas[j]'hj).key) :
    SlotsAvoid c metas sg dirty (DirtyData b ds) := fun _ hj nd clean _ hx hw =>
  slot_avoid b (ds0 := ds) (ds1 := []) hj nd nofun
    (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas sg ix pid b.hB hj nd).2.1 hx)
    (.inl (fun mem => clean (keys _ hj mem))) (.inl (.inl hw))
theorem slotsAvoid_below_accounts
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (dirty : Pubkey → Prop) :
    SlotsAvoid c metas sg dirty (fun x => x.toNat < ACC_MEM_LO.toNat) := fun _ hj nd _ _ hx =>
  Nat.not_lt_of_ge (Nat.le_trans (serializeTx_slot_info c metas sg ix pid bounds hj nd).1
    (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas sg ix pid bounds hj nd).2.1 hx).1)
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
