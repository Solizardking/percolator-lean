import Percolator.Verify.AbstractLiqMode1AgaveHyps
import Percolator.Verify.AbstractLiqMultiMode1F
import Percolator.Verify.TypedOp23OracleAmmDispatch
import LeanSVM.Verify.Hygiene

/-! Compiled dispatch exactness & non-vacuity for mode-1 liquidation (`Core.dispatch`, `IxOp.liquidate`)
and Op 23 `OracleAmmMatcher` close-long corollaries (`mode = 4` netted, `mode = 1` active ADL). -/

set_option autoImplicit false
namespace Percolator.Verify.AbstractTradeLiqDispatch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.AccountView (dataPtr keyPtr nextCursor)
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps

section LiqMode1Dispatch
open LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqMeta Percolator.Verify.AbstractLiqMode1Exact
open Percolator.Verify.AbstractLiqMode1HeadlineA Percolator.Verify.AbstractLiqMode1HeadlineC
  Percolator.Verify.AbstractLiqMode1AgaveHyps
open Percolator.Verify.AbstractOpenStepLiqTx AbstractLiqMultiMode1A AbstractLiqMultiMode1C AbstractLiqMultiMode1F

abbrev LiqUnpackOk (s : SvmState) (d m v lt mn vl tp : AccountView) (sl : LeanSVM.ByteSlice) (p : Ptr) : Prop :=
  LiquidateBaseAccs.unpack ACC_MEM_LO s = .ok (d, m, v, lt, mn, vl, tp, sl, p) s
abbrev LiqDmpPre (s : SvmState) (d m v : AccountView) (p : Ptr) (Q : Prop) : Prop :=
  checkDMP d m v p s = .ok () s →
  Market.require_dex (dataPtr m) (keyPtr d) PErr.dexMismatch s = .ok () s →
  PortfolioHeader.require_dex (dataPtr v) (keyPtr d) PErr.dexMismatch s = .ok () s → Q

/-- Compiled `Core.dispatch` mode-1 liquidation exactness (zero frame assumptions beyond
`AgaveTxBounds` and `CpiPolicyAgave`), tying `reqQty = ixOptU64 ix 2` to the execution bytes. -/
theorem core_dispatch_liquidate_mode1_exact {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {sPost : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId cpi)
    (hNe2022 : progId ≠ splToken2022ProgId) (hLen : 2 ≤ ix.size)
    (hOpByte : byteArrayRead ix 0 = IxOp.liquidate) (hModeByte : byteArrayRead ix 1 = 1)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId cpi
    ∃ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (side : UInt8)
      (n rawB slotIdx curSlot mid freshCtx liqFee rawClose keeperSlot : UInt64)
      (sIn sSettle sFresh sFeeIn sFee sKAlloc sKSet : SvmState),
      LiqUnpackOk s dex mkt victim liqTok mint vault tokProg slice pid ∧ Input.numAccounts ACC_MEM_LO s = .ok n s ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok 1 s ∧ loadOptU64 slice.ptr slice.len 2 s = .ok (ixOptU64 ix 2) s ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧ Market.get_marketId (dataPtr mkt) sIn = .ok mid sIn ∧
      findLegLoop (dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read s (legPtrAt (dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read s (legPtrAt (dataPtr victim) slotIdx)).rawBasis ∧
      settleAndRefreshLeg (dataPtr dex) (dataPtr mkt) (dataPtr victim) slotIdx curSlot false sIn = .ok 0 sSettle ∧
      liqFreshCheck mkt victim tokProg pid n curSlot 1 sSettle = .ok freshCtx sFresh ∧
      liqFeePrep mkt (Leg.read sSettle (legPtrAt (dataPtr victim) slotIdx)).posPnl rawClose (rawB - rawClose)
        (PortfolioHeader.read sSettle (dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (dataPtr victim) slotIdx)).lockedMm
        (Leg.read sSettle (legPtrAt (dataPtr victim) slotIdx)).cachedMm 0 1 side sFresh = .ok liqFee sFeeIn ∧
      MemStackOr sSettle sFeeIn (fun _ => False) ∧ TypedLiqMeta.MPq s sFeeIn ∧
      TypedLiqPhases.liqFeeBlock (dataPtr dex) (dataPtr victim) (legPtrAt (dataPtr victim) slotIdx)
        (PortfolioHeader.read sSettle (dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (dataPtr victim) slotIdx)).lockedMm liqFee
        tokProg vault mint liqTok (keyPtr dex) sFeeIn = .ok () sFee ∧
      TypedLiqPhases.liqTail dex mkt victim tokProg pid n 0 1 side rawClose curSlot mid freshCtx slotIdx sFee =
        .ok () sPost ∧
      nextCursor tokProg s = .ok keeper s ∧ nextCursor keeper sFee = .ok owner sFee ∧
      findOrAllocLegSlot (dataPtr keeper) (keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg (dataPtr dex) (dataPtr mkt) (dataPtr keeper) keeperSlot curSlot false sKAlloc =
        .ok 0 sKSet ∧
      Mode1LiqSummary (dataPtr mkt) (dataPtr victim) (dataPtr keeper) side (ixOptU64 ix 2) rawB slotIdx liqFee
        rawClose s sSettle sPost keeperSlot sKSet := by
  obtain ⟨op, _, _, ixSl, _, _, hP, _, hCode, hOpRun⟩ := dispatch_ok_exists_op hDisp
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  cases hv.parseIxOnly_valid.symm.trans hP
  rw [serializeTxWithCpi_readU8] at hCode
  have hRead := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hRead
  have hOpEq : op = .liquidate := by
    have hC : op.code = IxOp.liquidate := hCode.symm.trans (hRead.trans hOpByte)
    cases op
    all_goals first | rfl | exact absurd hC (by decide)
  subst hOpEq
  obtain ⟨hSp, hPF, hMode1, hKeepFrame, hCpiFrame⟩ :=
    handleLiquidate_mode1_agave_hyps bounds policy hNe2022 hLen hModeByte
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side, n,
    reqQty, rawB, slotIdx, curSlot, mid, freshCtx, liqFee, rawClose, keeperSlot, sIn, sSettle, sFresh,
    sFeeIn, sFee, sKAlloc, sKSet, hUnp, hNum, hM1, hReq, hClk, hMid, hLoc, hSide, hRaw, hSet, hFresh, hPrep,
    hSetFeeIn, hMpqFeeIn, hFeeRun, hTailRun, hCT, hCK, hKA, hKS, hSum⟩ :=
    handleLiquidate_mode1_exact hSp hPF hMode1 hKeepFrame hCpiFrame hOpRun
  obtain ⟨hSlPtr, hSlLen⟩ := liqUnpack_ixSlice bounds hUnp
  have hReqEq : reqQty = ixOptU64 ix 2 := loadOptU64_ix_eq bounds (by decide) (hSlPtr ▸ hSlLen ▸ hReq)
  subst hReqEq
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side, n, rawB, slotIdx,
    curSlot, mid, freshCtx, liqFee, rawClose, keeperSlot, sIn, sSettle, sFresh, sFeeIn, sFee, sKAlloc, sKSet,
    hUnp, hNum, hM1, hReq, hClk, hMid, hLoc, hSide, hRaw, hSet, hFresh, hPrep, hSetFeeIn, hMpqFeeIn,
    hFeeRun, hTailRun, hCT, hCK, hKA, hKS, hSum⟩
/-- Non-vacuity witness for `handleLiquidate_mode1_exact` on the live multi-leg state `mwSetup.slots.sPre`. -/
theorem handleLiquidate_mode1_exact_nonvacuous :
    let s := mwSetup.slots.sPre
    ∃ sPost : SvmState,
      StackRoom s 2048 ∧
      (∀ dex mkt victim liqTok mint vault tokProg slice pid,
        LiqUnpackOk s dex mkt victim liqTok mint vault tokProg slice pid → LiqDmpPre s dex mkt victim pid
          (PFrame (dataPtr dex) (dataPtr mkt) (dataPtr victim) ∧ SpanValid tokProg 88 ∧
          (∀ x, inSpanNat tokProg 88 x → ¬ inSpan (dataPtr dex) Dex.size x ∧
            ¬ inSpan (dataPtr mkt) Market.size x ∧ ¬ inSpan (dataPtr victim) PflOff.size x) ∧
          (∀ n keeper, Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n → nextCursor tokProg s = .ok keeper s →
            STACK_MEM_HI.toNat ≤ keeper.toNat ∧ ∀ x, inSpanNat keeper 88 x →
              ¬ inSpan (dataPtr dex) Dex.size x ∧ ¬ inSpan (dataPtr mkt) Market.size x ∧
              ¬ inSpan (dataPtr victim) PflOff.size x))) ∧
      (∀ dex mkt victim liqTok mint vault tokProg slice pid (mode : UInt8),
        LiqUnpackOk s dex mkt victim liqTok mint vault tokProg slice pid →
        loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1) ∧
      (∀ dex mkt victim liqTok mint vault tokProg keeper owner slice pid (n : UInt64) sFee,
        LiqUnpackOk s dex mkt victim liqTok mint vault tokProg slice pid →
        Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n → LiqDmpPre s dex mkt victim pid
          (nextCursor tokProg s = .ok keeper s → nextCursor tokProg sFee = .ok keeper sFee →
          nextCursor keeper sFee = .ok owner sFee → dataPtr mkt ≠ dataPtr keeper →
          AccMemUnchanged s sFee keeper 88 → PFrame (dataPtr dex) (dataPtr mkt) (dataPtr victim) →
          AbstractLiqMode1Base.TakerGuards dex victim keeper owner pid sFee →
          Mode1Frame (dataPtr dex) (dataPtr mkt) (dataPtr victim) (dataPtr keeper))) ∧
      (∀ dex mkt victim liqTok mint vault tokProg slice pid (n fee : UInt64) (dec bump : UInt8) u sFee,
        LiqUnpackOk s dex mkt victim liqTok mint vault tokProg slice pid →
        Input.numAccounts ACC_MEM_LO s = .ok n s → 9 ≤ n → LiqDmpPre s dex mkt victim pid
          (checkDexVaultAndMint (dataPtr dex) mint vault tokProg s = .ok () s →
          MemStackOr s u (PflFoot (dataPtr dex) (dataPtr mkt) (dataPtr victim)) → MPq s u → StackRoom u 1600 →
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
            TAG_DEX_VAULT (keyPtr dex) bump u = .ok () sFee →
          AccMemUnchanged u sFee tokProg 88 ∧ ∀ keeper, nextCursor tokProg s = .ok keeper s →
            AccMemUnchanged u sFee keeper 88 ∧ (s.mem keeper = ABI.nonDupMarker →
              FeeCpiFrame (dataPtr dex) (dataPtr mkt) (dataPtr victim) (dataPtr keeper) u sFee))) ∧
      handleLiquidate ACC_MEM_LO s = .ok () sPost ∧ Core.dispatch ACC_MEM_LO s = .ok () sPost := by
  obtain ⟨_, _, sPost, _, _, _, _, _, hLiq, hDisp, _⟩ := multiLeg_two_leg_mode1_witness
  obtain ⟨hSp, hPF, hM1, hKF, hCF⟩ := handleLiquidate_mode1_agave_hyps mwSetup.bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave ⟨10, 0, 0, 0⟩) (by decide) (by decide) (by decide)
  have hPreEq : mwSetup.slots.sPre = serializeTxWithCpi mwChain mwMetas [⟨12, 0, 0, 0⟩]
      AbstractLiqMode1ChainA.liqMode1Ix ⟨10, 0, 0, 0⟩ defaultCpiHandler :=
    (serializeTxWithCpi_default _ _ _ _ _).symm
  exact ⟨sPost, hPreEq ▸ hSp, hPreEq ▸ hPF, hPreEq ▸ hM1, hPreEq ▸ hKF, hPreEq ▸ hCF, hLiq, hDisp⟩
end LiqMode1Dispatch
section Op23CloseLongCorollaries
open LeanSVM.Input LeanSVM.Verify.WireAuto LeanSVM.CPI Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmHyps
open Percolator.Verify.TypedOp23OracleAmmDispatch
abbrev CloseLongPost {sQuote : SvmState} (input : Ptr) (s sM : SvmState) (f : MatcherFront)
    (q : AdlReducingMatcher sQuote) (mCore pL pS : Ptr) (slotL : UInt64)
    (M : Market) (LL LS : Leg) (mode dir : UInt8) : Prop :=
  ∃ tM sC t, q.quote sQuote = .ok () tM ∧ sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
    MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
    handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧ Core.entrypoint input s = (0, t) ∧
    let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
    let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq
    ∃ tail : AdlMatcherTailReady f sC px fq,
      dispatchOfferCore f.dData mCore pL pS tail.offer.argsBuf mode dir tail.sCore = .ok () t ∧
      Market.read t mCore = reducedMktAdl M LL LS fq redL redS ∧
      (redL = LL.rawBasis → Leg.read t (legPtrAt f.takerData slotL) = zeroLeg) ∧
      (redL < LL.rawBasis → (Leg.read t (legPtrAt f.takerData slotL)).rawBasis = LL.rawBasis - redL)
structure CloseLongCtx {sQuote : SvmState} (input : Ptr) (s sM : SvmState) (f : MatcherFront)
    (q : AdlReducingMatcher sQuote) (mCore : Ptr) (market : AccountView) (freshCtx : Ptr)
    (mode dir : UInt8) (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) where
  front : matcherFront input s = .ok f sM
  hMode : q.mode = mode
  hDir : q.takerIsLong = dir
  entryMem : sQuote.mem = sM.mem
  context : f.mcData = q.ctx
  sequence : f.reqSeq = q.reqSeq
  ctxSpan : SpanValid q.ctx AmmOff.size
  handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote
  ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem
  outside : ∀ x, (inSpan q.pfl PflOff.size x ∨ inSpan mCore MktOff.size x ∨
      inSpan (keyPtr (q.pfl - ABI.accDataOffset)) 32 x) →
    STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q.ctx AmmOff.size x
  window : ∀ tM, q.quote sQuote = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
    cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) (q.ctx + off)
      (cpiModeOf sM (matcherInvocation sM f.wire)) = true
  arrayWindow : ∀ tM, q.quote sQuote = .ok () tM → ∀ x : Ptr, f.mktArr.toNat ≤ x.toNat →
    x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
    cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
      (cpiModeOf sM (matcherInvocation sM f.wire)) = false
  pre : AdlMatcherPreCoreHyps f.dData mCore f.takerData f.lpData
    (keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice mode dir f sM
  link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧ q.ramping = marketRampingFlags pre.M sM.slot
  mark : pre.M.markPrice = q.mark
  im : pre.M.imBps = q.imBps
  mm : pre.M.mmBps = q.mmBps
  stackRoom : StackRoom sM 80
  freshPtr : freshCtx = sM.stackSp - 40
  prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
    ∃ tail : AdlMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
        (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
      tail.offer.mode = mode ∧ tail.offer.takerIsLong = dir ∧ tail.offer.maxQty = q.maxQty ∧
      tail.offer.limitPrice = q.limitPrice ∧ tail.offer.mkt = market ∧ dataPtr tail.offer.mkt = mCore
  parse : parseIxOnly input s = .ok (n, acc, ix, pid) s
  len : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 23
private theorem close_long_adl_core {sQuote : SvmState} {input : Ptr} {s sM : SvmState} {f : MatcherFront}
    {q : AdlReducingMatcher sQuote} {mCore : Ptr} {market : AccountView} {freshCtx : Ptr}
    {mode dir : UInt8} {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hLong : offerLongPfl f.takerData f.lpData mode dir = f.takerData)
    (hShort : offerShortPfl f.takerData f.lpData mode dir = f.lpData)
    (c : CloseLongCtx input s sM f q mCore market freshCtx mode dir n acc ix pid) :
    CloseLongPost input s sM f q mCore f.takerData f.lpData c.pre.slotL c.pre.M c.pre.LL c.pre.LS mode dir := by
  have hLq : offerLongPfl f.takerData f.lpData q.mode q.takerIsLong = f.takerData := by rw [c.hMode, c.hDir, hLong]
  have hSq : offerShortPfl f.takerData f.lpData q.mode q.takerIsLong = f.lpData := by rw [c.hMode, c.hDir, hShort]
  obtain ⟨hPre, hMk, hLL, hLS, hSl, _⟩ := adlPre_cast hLq hSq c.hMode c.hDir c.pre
  obtain ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1, _, _⟩ :=
    dispatch_oracleAmm_reducing_adl_exists c.front q c.entryMem c.context c.sequence c.ctxSpan c.handler
      c.ready mCore c.outside c.window c.arrayWindow market freshCtx hPre
      ⟨c.link.1, hMk ▸ c.link.2.1, hMk ▸ c.link.2.2⟩ (hMk ▸ c.mark) (hMk ▸ c.im) (hMk ▸ c.mm)
      c.stackRoom c.freshPtr (fun tM sC h1 h2 => by
        obtain ⟨tl, hm, hs, hmx, hlm, hmk, hdm⟩ := c.prepare tM sC h1 h2
        exact ⟨tl, hm.trans c.hMode.symm, hs.trans c.hDir.symm, hmx, hlm, hmk, hdm⟩)
      c.parse c.len c.opcode
  rw [hMk, hLL, hLS] at hM
  rw [hMk, hLL, hSl, hLq] at hL0 hL1
  rw [c.hMode, c.hDir] at hCore
  exact ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1⟩
/-- Close Long, Mode 4 (`tradeNettedCore`), Post-ADL, Any Satisfied `limitPrice`. -/
theorem dispatch_oracleAmm_close_long_mode4_exists {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    {q : AdlReducingMatcher sQuote} {mCore : Ptr} {market : AccountView} {freshCtx : Ptr}
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (c : CloseLongCtx input s sM f q mCore market freshCtx 4 0 n acc ix pid) :
    CloseLongPost input s sM f q mCore f.takerData f.lpData c.pre.slotL c.pre.M c.pre.LL c.pre.LS 4 0 :=
  close_long_adl_core rfl rfl c
/-- Close Long, Mode 1 (`tradeCore`), Active-ADL Allowed, Any Satisfied `limitPrice`. -/
theorem dispatch_oracleAmm_close_long_mode1_adl_exists {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    {q : AdlReducingMatcher sQuote} {mCore : Ptr} {market : AccountView} {freshCtx : Ptr}
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (c : CloseLongCtx input s sM f q mCore market freshCtx 1 1 n acc ix pid) :
    CloseLongPost input s sM f q mCore f.takerData f.lpData c.pre.slotL c.pre.M c.pre.LL c.pre.LS 1 1 :=
  close_long_adl_core rfl rfl c
end Op23CloseLongCorollaries

end Percolator.Verify.AbstractTradeLiqDispatch
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeLiqDispatch."
