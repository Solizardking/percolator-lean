import Percolator.Verify.AbstractCoreLiveLiqEffects

namespace Percolator.Verify.AbstractCoreLiveOps

open AbstractCoreLiveInsBuf AbstractCoreLiveFields AbstractCoreLiveRefresh AbstractCoreLiveSweep AbstractCoreLiveClaim
open AbstractCoreLiveTradeSettle AbstractCoreLiveMatcherPrefix AbstractCoreLiveLiqEffects LeanSVM LeanSVM.Verify
open TypedChainComposition AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw
  AbstractBufferNavAndBounty TypedBufferExitLiveness
open LeanSVM.Verify.AgaveAuto AbstractTradeWire3 AbstractCoreInsBufLink AbstractTradeWire1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases TypedLiqId TypedLiqEnv4

variable (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}

/-- A compiled bilateral trade composes settlement and the field-preserving matching stages. -/
theorem compiled_trade_ins_buf_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .trade sg m1 m2 ∧ CoreBufLiveOpRecord .trade sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := AbstractTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (AbstractTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have eff : SettleEffect (Market.read b.sPre (b.dataPtr 1)) (Market.read post (b.dataPtr 1)) :=
    dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1) ▸ effect
  obtain ⟨ins, buf⟩ := effect_shapes eff
    (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm read
  exact ⟨b.key ⟨1, by omega⟩, b.acct ⟨1, by omega⟩, m2, market.old, hm2, settle_laws_of_shapes ins buf⟩

/-- Every compiled matcher market derives its financial records from its settlement execution. -/
theorem compiled_tradeWithMatcher_ins_buf_laws
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
    (run : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas sg ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (AbstractTradeWire3.fullBundle bounds w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle bounds w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas sg post).accts
          ((fullBundle bounds w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        CoreLiveOpRecord .tradeWithMatcher sg m1 m2 ∧ CoreBufLiveOpRecord .tradeWithMatcher sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
        (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨k, len, byteCount, positive, bound, markets⟩ := matcher_effect w bounds policy run
  exact ⟨k, len, byteCount, positive, bound, fun j hj => (markets j hj).imp fun _ => .imp
    fun _ ⟨old, new, ins, buf⟩ => ⟨old, new, settle_laws_of_shapes ins buf⟩⟩

/-- Compiled liquidation derives both financial records, including takeover settlement and ADL wind-down. -/
theorem compiled_liquidate_ins_buf_laws
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .liquidate sg m1 m2 ∧ CoreBufLiveOpRecord .liquidate sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 :=
    (congrArg Leg.active (legs i hi)).trans act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have settlement : FinancialEffect sIn sSettle (b.dataPtr 0) (b.dataPtr 1) :=
    settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have balance := ((financial_stack pf input.1).trans settlement).trans
    ((financial_stack pf mem).trans (FinancialEffect.of_mkt_eq feeEq))
  have fsClean (j : Fin 7) (hj : j = 0 ∨ j = 1) {x : Ptr} (hx : inSpanNat (b.slotPtr j.val) 88 x) :
      feeOut.mem x = b.sPre.mem x :=
    mem_clean FS.foot (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))
      (fun hit => by
        rcases FS.hdsS j.val hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx
  obtain ⟨ex, tailMem, effect⟩ : ∃ ex, MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)) ∧
      FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1) := by
    by_cases mode1 : mode = 1
    · subst mode
      obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
      obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
        (b.slot_hdr_info_of_unchanged (hnd 0) (fun _ hx => (fsClean 0 (Or.inl rfl) hx).symm)).1 num nine pf
        (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
      obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
      have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
      obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
      have victim {x : Ptr} (hit : AbstractKernelInvPfl.PflFoot
          (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
        obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
        exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
      exact ⟨[7], out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ)), mode1_effect pf hi ts.frame FS.room rest⟩
    · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
      obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
        (FS.room.mono (by omega)) tail
      have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
          (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
        obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
        exact status.elim (fun same => Or.inl (same.trans active0)) (fun flip => Or.inr flip.2)
      exact ⟨[], frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit),
        mode0_effect pf hi side _ cur (FS.room.mono (by omega)) live tail⟩
  have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := fun x hx =>
    ((mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen) (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl)
      (Nat.le_add_right _ _) hx).trans (fsClean 1 (Or.inr rfl) hx)).symm
  have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
  have total : SettleEffect (Market.read b.sPre (b.dataPtr 1)) (Market.read post (b.dataPtr 1)) :=
    dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1) ▸ balance.trans effect
  obtain ⟨ins, buf⟩ := effect_shapes total P.rdM (rb.readStruct (svm_codec Market) (size_le P.hM P.szM))
  exact ⟨b.key 1, P.oM, _, P.hM, rb.lookup, settle_laws_of_shapes ins buf⟩

/-- Financial discharge and exact combined steps, with the Core records derived internally. -/
theorem compiled_core_liveOps_discharge_ins_buf_laws
    {trackedKey : Pubkey} {tracked1 tracked2 : ChainAcct}
    (op : LiveOp) (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope op metas)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (oldTracked : c.accts trackedKey = some tracked1)
    (newTracked : (commitTx c metas sg post).accts trackedKey = some tracked2)
    (liveTracked1 : isLiveMktAcct w.progId tracked1) (liveTracked2 : isLiveMktAcct w.progId tracked2)
    (zero : ∀ key m, c.accts key = some m → ResolvedFrontedZero m) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2 ∧
      (op ≠ .withdrawInsurance → ∀ poolKey : Pubkey,
        CoreBufExecution op m1 m2 → isLiveMktAcct w.progId m1 → isLiveMktAcct w.progId m2 →
        acctMktInsuranceAuth m1 = poolKey → poolKey ≠ Pubkey.zero → poolKey ∉ sg →
        CombinedInsStep w.progId poolKey (acctMktMaxFrontBps m1).toNat
          ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
            decide (acctMktStatus m1 = STATUS_RESOLVED))
          ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
            decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
        ∃ a b, CombinedBufStep w.progId poolKey a b ∧ BufferTrace a b ∧
          a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat) := by
  let G (o : LiveOp) : Prop :=
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      (o ≠ .withdrawInsurance → CoreLiveOpRecord o sg m1 m2 ∧ CoreBufLiveOpRecord o sg m1 m2) ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2
  suffices h : G op by
    obtain ⟨key, m1, m2, old, new, recs, ins, buf, rz⟩ := h
    exact ⟨key, m1, m2, old, new, ins, buf, rz, fun hne poolKey exec l1 l2 au nz us =>
      (compiled_core_dispatch_ins_buf_laws op exec (recs hne).1 (recs hne).2 l1 l2 au nz us).2.2⟩
  have finishFrame {o : LiveOp}
      (hScope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
        .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) : G o := by
    have fields := compiled_frame_liveOps_ins_buf_fields o hScope bounds policy h22 w.hProgNe2022 hRun
      oldTracked newTracked liveTracked1 liveTracked2
    exact ⟨_, _, _, oldTracked, newTracked, fun _ => frame_records o hScope fields,
      ins_buf_laws_of_fields_eq fields (zero trackedKey tracked1 oldTracked)⟩
  have finishEx {o : LiveOp}
      (h : ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
        CoreLiveOpRecord o sg m1 m2 ∧ CoreBufLiveOpRecord o sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
        (ResolvedFrontedZero m1 → ResolvedFrontedZero m2)) : G o := by
    obtain ⟨key, m1, m2, old, new, insRecord, bufRecord, ins, buf, preserve⟩ := h
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, preserve (zero key m1 old)⟩
  cases op with
  | initDex | createMarket | updateOracle | initPortfolio | depositCollateral | withdrawCollateral
  | claimReward | closeAccount | setPortfolioMatcher => exact finishFrame (by simp) run
  | depositInsurance => exact finishEx (compiled_depositInsurance_ins_buf_laws bounds policy w.hProgNe2022 run)
  | withdrawBuffer => exact finishEx (compiled_withdrawBuffer_ins_buf_laws bounds policy w.hProgNe2022 run)
  | depositBuffer => exact finishEx (compiled_depositBuffer_ins_buf_laws bounds policy w.hProgNe2022 run)
  | startWindDown => exact finishEx (compiled_startWindDown_ins_buf_laws bounds run)
  | refreshLeg => exact finishEx (compiled_refreshLeg_ins_buf_laws bounds run)
  | clearDeadLeg => exact finishEx (compiled_clearDeadLeg_ins_buf_laws w bounds run)
  | trade => exact finishEx (compiled_trade_ins_buf_laws w bounds run)
  | liquidate => exact finishEx (compiled_liquidate_ins_buf_laws w bounds inv policy h22 signer scope run)
  | withdrawInsurance =>
    obtain ⟨key, m1, m2, old, new, -, -, -, -, -, ins, buf, preserve⟩ :=
      AbstractCoreLiveInsBuf.compiled_withdrawInsurance_ins_buf_laws bounds policy w.hProgNe2022 run
    exact ⟨key, m1, m2, old, new, fun h => (h rfl).elim, ins, buf, preserve (zero key m1 old)⟩
  | resolveMarket =>
    obtain ⟨key, m1, m2, old, new, insRecord, bufRecord, ins, buf, resolved⟩ :=
      compiled_resolveMarket_ins_buf_laws bounds run
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, resolved⟩
  | claimResolved =>
    obtain ⟨key, m1, m2, old, new, discharge⟩ := compiled_claimResolved_ins_buf_laws w bounds run
    obtain ⟨insRecord, bufRecord, ins, buf, resolved⟩ := discharge (zero key m1 old)
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, resolved⟩
  | tradeWithMatcher =>
    obtain ⟨k, len, -, positive, -, markets⟩ := compiled_tradeWithMatcher_ins_buf_laws w bounds policy run
    exact finishEx ⟨_, markets 0 positive⟩

end Percolator.Verify.AbstractCoreLiveOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveOps."
