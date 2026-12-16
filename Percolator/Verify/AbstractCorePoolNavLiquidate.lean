import Percolator.Verify.AbstractCorePoolNavCoreOps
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
open Percolator.Core.Kernels
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases TypedLiqId TypedLiqEnv4 AbstractKernelInvPfl
open InsuranceModule LeanSVM.Verify.MathSpecs
/-- Compiled liquidation also frames every other live market. -/
theorem compiled_liquidate_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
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
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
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
  have balance := ((financial_stack pf input.1).trans
    (settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle)).trans
    ((financial_stack pf mem).trans (.of_mkt_eq feeEq))
  have feePreHdr (j : Fin 7) (hne : j.val ≠ 3 ∧ j.val ≠ 5) :
      AccMemUnchanged feeOut b.sPre (b.slotPtr j.val) 88 := fun _ hx =>
    mem_clean FS.foot (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))
      (fun hit => (FS.hdsS j.val hit).elim hne.1 hne.2) (Or.inr rfl) (Nat.le_add_right _ _) hx
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1))
      (extra : ∀ j (hj : j < metas.length), j ∈ ex →
        (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat) :
      MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
        ResolvedFrontedZero tracked2 := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := fun x hx =>
      ((mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen) (b.hNonDup 1 (hnd 1))
        nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).trans (feePreHdr 1 (by decide) x hx)).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have total := FinancialEffect.trans balance effect
    change SettleEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (Market.read post (b.dataPtr 1)) at total
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at total
    refine tracked_laws_of_settleEffect old new P.hM rb.lookup P.rdM
      (rb.readStruct (svm_codec Market) (size_le P.hM P.szM)) total (fun other => ?_) live1 live2 zero
    by_cases tokenSlot : key = b.key 3 ∨ key = b.key 5
    · have kept (j : Fin 7) (hj : j = 3 ∨ j = 5) (same : key = b.key j) : InsBufFieldsEq tracked1 tracked2 := by
        obtain ⟨a, lookup, data⟩ := fee_token_slot_keep P pf hnd policy hi roomFee cert
          (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
          j hj tracked1 (same ▸ old) live1 fun x hx => mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl fun hit => by
              have := (List.mem_append.mp hit).imp ((by decide : ∀ j ∈ [0, 1, 2], j < 3) _) (exSlots _)
              rcases hj with rfl | rfl
              all_goals omega) (Nat.le_refl _) hx
        exact insBufFieldsEq_of_market_eq
          (congrArg Market.readBytes ((Option.some.inj (lookup.symm.trans (same ▸ new))) ▸ data))
      exact tokenSlot.elim (kept 3 (Or.inl rfl)) (kept 5 (Or.inr rfl))
    have nonKey {j : Nat} (hj : j < metas.length) {sz : Nat}
        (size : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz)
        (different : sz ≠ MktOff.size.toNat) : (metas[j]'hj).key ≠ key := fun eq =>
      different (size.symm.trans ((congrArg (fun k => (c.acctOrEmpty k).data.size) eq).trans
        ((acctOrEmpty_eq_of_lookup old).symm ▸ live1.2.1)))
    have dataKeys (j : Nat) (hj : j < metas.length) (member : j ∈ [0, 1, 2] ++ ex) :
        (metas[j]'hj).key ≠ key := by
      rcases List.mem_append.mp member with member | member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact nonKey hj (acctOrEmpty_eq_of_lookup P.hD ▸ P.szD) (by decide)
        · exact other.symm
        · exact nonKey hj (acctOrEmpty_eq_of_lookup P.hP ▸ P.szP) (by decide)
      · exact nonKey hj (extra j hj member) (by decide)
    have frame := accountFrame_of_avoid bounds (b.sPreCpi_mem hCpi) (FS.foot.trans_union tailMem)
      ((((slotsAvoid_nat_data (b := b) fun j hj m => dataKeys j hj (List.mem_append_left ex m)).union
        (SlotsAvoid.of_dirtySlots fun j m => (FS.hdsS j.val m).elim
          (fun e eq => tokenSlot (Or.inl (eq.symm.trans (congrArg b.key (Fin.ext e)))))
          (fun e eq => tokenSlot (Or.inr (eq.symm.trans (congrArg b.key (Fin.ext e))))))).union
        (slotsAvoid_below_accounts (pid := w.progId) bounds (· ≠ key))).union (slotsAvoid_nat_data (b := b) dataKeys))
    obtain ⟨a, lookup, -, data, -⟩ := frame.present key tracked1 (fun h => h rfl) old
    exact insBufFieldsEq_of_market_eq (congrArg Market.readBytes ((Option.some.inj (lookup.symm.trans new)) ▸ data))
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) fun x hx => (feePreHdr 0 (by decide) x hx).symm).1 num nine pf
      (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : AbstractKernelInvPfl.PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    exact finish [7] (fun _ => List.mem_singleton.mp)
      (out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ)))
      (mode1_effect pf hi ts.frame FS.room rest)
      fun _ _ member => (List.mem_singleton.mp member) ▸ (acctOrEmpty_eq_of_lookup oldQ ▸ zQ)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨_, _, -, -, status, -⟩, -⟩ := balance
      exact status.elim (fun same => Or.inl (same.trans active0)) (fun flip => Or.inr flip.2)
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (mode0_effect pf hi side _ cur (FS.room.mono (by omega)) live tail)
      fun _ _ member => nomatch member
/-- All 21 compiled handlers satisfy both laws for every tracked live market.
No Core financial record or buffer execution certificate is a premise. -/
theorem compiled_core_liveOp_tracked_market_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (trackedKey : Pubkey) {m1 m2 : ChainAcct}
    (op : LiveOp) (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope op metas)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (old : c.accts trackedKey = some m1)
    (new : (commitTx c metas sg post).accts trackedKey = some m2)
    (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2 :=
  match op with
  | .depositInsurance =>
    compiled_depositInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | .withdrawInsurance =>
    compiled_withdrawInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | .refreshLeg => compiled_refreshLeg_tracked_laws bounds run old new live1 live2 zero
  | .trade => compiled_trade_tracked_laws w bounds run old new live1 live2 zero
  | .liquidate =>
    compiled_liquidate_tracked_laws w bounds inv policy h22 signer scope run old new live1 live2 zero
  | .clearDeadLeg => compiled_clearDeadLeg_tracked_laws w bounds run old new live1 live2 zero
  | .startWindDown => compiled_startWindDown_tracked_laws bounds run old new live1 live2 zero
  | .resolveMarket => compiled_resolveMarket_tracked_laws bounds run old new live1 live2 zero
  | .claimResolved => compiled_claimResolved_tracked_laws w bounds run old new live1 live2 zero
  | .tradeWithMatcher => compiled_tradeWithMatcher_tracked_laws w bounds policy run old new live1 live2 zero
  | .depositBuffer => compiled_depositBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | .withdrawBuffer => compiled_withdrawBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | .initDex | .createMarket | .updateOracle | .initPortfolio | .depositCollateral
  | .withdrawCollateral | .claimReward | .closeAccount | .setPortfolioMatcher =>
    compiled_frame_tracked_market_ins_buf_laws trackedKey _ (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero
/-- Existing kind-one shares receive the compiled floor-priced mint without dilution. -/
theorem compiled_bufferDeposit_fair {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ∧
        (0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat →
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat *
              (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
            ((s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat +
              (s.readU64 (a.ix.ptr + 1)).toNat) *
                (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)) := by
  obtain ⟨a, parsed, minted, newTotal, facts, post⟩ :=
    TypedBufferMintExact.compiled_bufferDeposit_pricing_and_cpi room hi kind run
  refine ⟨a, parsed, fun hL hLink hCore => ?_⟩
  obtain ⟨hBuf, hTot, -, -⟩ := post hL hLink hCore
  refine ⟨hBuf, ?_, fun hPos => ?_⟩
  · rw [hTot]
    by_cases h0 : s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = 0
    · simp [h0]
    · exact (facts.totalPos h0).2.2 ▸ Nat.le_add_right _ _
  · obtain ⟨_, hMint, hNew⟩ := facts.totalPos fun h0 => by simp [h0] at hPos
    rw [hTot, hNew]
    exact (LeanSVM.Verify.SharePoolAuto.deposit_floor_nonDilutive (Nat.le_refl _)
      (hMint.trans (by rw [Nat.mul_comm]))).2
/-- The InsuranceModule projection reads cash, fronting, exact shares and resolution status. -/
def moduleInsState (s : SvmState) (market pool : AccountView) : Nat × Nat × Nat × Bool :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat,
    (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))
/-- Compiled kind-zero module operations, including delayed withdrawal claims. -/
inductive PoolInsuranceStep (percProgId poolKey trackedKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
/-- Module execution refines to the exact insurance trace and never changes fronting. -/
theorem poolInsuranceStep_refines {pid pool key : Pubkey} {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : PoolInsuranceStep pid pool key cap a b) : InsPoolTrace cap a b ∧ b.2.1 = a.2.1 := by
  cases step with
  | @modDeposit input s post a room hi kind run parse _ core _ init layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, front, _, _, _, _, _, hM⟩ := ref layout link contract
    exact ⟨.single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 cap), front⟩
  | @modWithdraw input s post a room hi kind run parse _ core _ own len magic mktId burn layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    exact ⟨.single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 cap), facts.2.2.2.2.2.2.2.2.1⟩
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
