/-
  Percolator.Verify.AbstractOpenOwnerMatcherStep — End-to-end matcher settlement loop
  owner preservation (`openMatcherStoredOwner`, `open_tradeWithMatcher_delta`, `open_trade_liq_matcher_delta`).
-/
import Percolator.Verify.AbstractOpenOwnerMatcherBand
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix
import Percolator.Verify.AbstractOpenOwnerSettle
import Percolator.Verify.AbstractOpenOwnerTrade
import Percolator.Verify.AbstractOpenOwnerLiq
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerMatcherStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire3 AbstractKernelInvPfl AgaveAuto TxCommitFrame
open AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore AbstractCoreLiveTradeSettle
open AbstractOpenOwnerBase AbstractOpenOwnerMatcherDefs AbstractOpenOwnerDelta
open AbstractOpenOwnerSettle AbstractOpenOwnerTrade AbstractOpenOwnerLiq AbstractOpenOwnerMatcherPrefix
open AbstractOpenOwnerQuadFrame AbstractOpenOwnerMatcherBand

private abbrev openOwnedValid := @AbstractCoreLiveTradeSettle.owned_valid

private theorem settleMatcherOffersLoop_ownersKept
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    OwnersKept (b.dataPtr 1) (b.dataPtr 3) s sEnd ∧
      MatcherBandTrace (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s := by
  refine settleMatcherLoop_induct b
    (fun idx st st' => OwnersKept (b.dataPtr 1) (b.dataPtr 3) st st' ∧
      MatcherBandTrace (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf idx st)
    hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi hCtx1 hCtx3 hCtx4 dex left right hMkt hRd
    (fun _ _ hStop => ⟨OwnersKept.refl _ _ _, .done hStop⟩) ?_ hOk
  intro idx _ hikNat st s5 corePost mode price qty qfBase hC1 hC4 hRdI hMode hPriceRead hQtyRead hP1
    hArgsEq hWide5 hPx5 hLo5 hHi5 hQuad run _ recResult
  have ownCore := tradeDispatch_ownersKept _ qfBase ⟨hLo5, hHi5⟩ run
  have hRdMul : st.readU64 (mktArr + idx * 8) = b.slotPtr (6 + idx.toNat) := by
    simpa only [show idx * 8 = UInt64.ofNat (idx.toNat * 8) by simp] using hRdI
  have core := matcherCoreExec_from_dispatch hC1 hC4 hRdMul hMode hPriceRead hQtyRead hArgsEq run
  have bandThis (zero : matcherLimit st ctxBuf idx = 0) : AuthorizedMatcherBand st ctxBuf idx
      (Market.read st (AccountView.dataPtr (st.readU64 (st.readU64 (ctxBuf + 8) + idx * 8)))) := by
    change st.readU64 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 10)) = 0 at zero
    have wide : s5.readU8 (argsBuf + TradeArgs.allowWideCloseOff) = 0 := by
      simpa only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using hWide5
    have positive : s5.readU64 (argsBuf + TradeArgs.execPriceOff) ≠ 0 := by
      rw [hPx5]
      exact fun z => UInt64.lt_irrefl 0 (z ▸ hP1)
    have band := tradeDispatch_band _ qfBase ⟨hLo5, hHi5⟩ wide positive run
    rw [hPx5, hQuad.2.1] at band
    unfold AuthorizedMatcherBand matcherPrice
    rw [hC1, hRdMul, ← hPriceRead]
    exact band
  exact ⟨⟨recResult.1.1.trans (ownCore.1.trans (congrArg PortfolioHeader.owner hQuad.2.2.1)),
    recResult.1.2.trans (ownCore.2.trans (congrArg PortfolioHeader.owner hQuad.2.2.2))⟩,
    .step bandThis core recResult.2⟩

theorem openMatcherStoredOwner
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ _length : 7 ≤ metas.length,
      (PortfolioHeader.read sPost ((fullBundle hB progId).dataPtr 3)).owner =
        (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)).owner ∧
      ConcreteMatcherFillRules (mkCanonBundle (progId := progId) hB (by omega)) sPost := by
  obtain ⟨m⟩ := openMatcherPrefix hB hPol hRun
  let b := fullBundle hB progId
  have hMLen := m.hMLen
  have hk1Nat := m.hk1Nat
  have ownLoop := settleMatcherOffersLoop_ownersKept b (i := 0) (k := m.k8.toUInt64)
    (Nat.zero_le _) m.hk8Nat hMLen m.hArgsFit m.hCtxMkt m.hMktHi m.hSpLo m.hSpHi
    m.hSettleC1 m.hSettleC3 m.hSettleC4 m.dex m.taker m.lp m.hMkts
    (fun j _ => m.hSettleMktArr j) m.hTail
  have initial : AccMemUnchanged b.sPre m.settlePre (b.dataPtr 3) PflOff.size :=
    fun x hx => (cleanSlotData b m.hSettleMemPre m.lp.nd (by simp) m.lp.fits hx).symm
  refine ⟨by omega,
    ownLoop.1.2.trans (congrArg PortfolioHeader.owner (portfolioReads (openOwnedValid m.lp) initial).1),
    m.settlePre, m.ctxBuf, m.k8.toUInt64, congrArg UInt8.toUInt64 m.hkByte, ⟨m.hk1Nat, m.hk8Nat⟩,
    ?_, m.hSettleC0, m.hSettleC2, m.hSettleC3, ?_, m.hTail, ?_⟩
  · apply m.hSettleMemPre.weaken
    rintro x ⟨j, member, nd, inside⟩
    have index : j.val = 5 := List.mem_singleton.mp member
    exact ⟨⟨j.val, by omega⟩, member, nd, inside⟩
  · intro j hj
    rw [m.hSettleC1]
    exact m.hSettleMktArr j hj
  · intro i state visit guard
    have actual := matcherLoopVisit_run m.hTail visit
    exact ⟨matcher_fill_actual_limit actual guard,
      matcherBandTrace_band (matcherBandTrace_visit ownLoop.2 visit) guard,
      settleMatcherOffersLoop_leg_step actual⟩

/-- Successful matcher fills preserve the stored authority and expose the compiled limit rule. -/
theorem open_tradeWithMatcher_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  obtain ⟨length, evidence⟩ := handleTradeWithMatcher_credit_spec bounds policy run
  obtain ⟨_, storedOwner, concrete⟩ := openMatcherStoredOwner bounds policy run
  let b : TxSlotBundle c metas signers ix w.progId 6 := mkCanonBundle bounds (by omega)
  by_cases target : pKey = b.key 3
  · have victim : pre = b.acct 3 := (acctOrEmpty_eq_of_lookup (target ▸ lookup)).symm
    have rb := (readback_of_header ⟨evidence.right.nd, evidence.right.wr⟩ evidence.rightHeader).1
    have fit : PortfolioHeader.size.toNat ≤
        ((fullBundle bounds w.progId).acct ⟨3, by omega⟩).data.size :=
      Nat.le_trans (by decide) evidence.right.fits
    have afterHeader := rb.readStruct (svm_codec PortfolioHeader) fit
    have beforeHeader : pflOf pre =
        PortfolioHeader.read (fullBundle bounds w.progId).sPre ((fullBundle bounds w.progId).dataPtr 3) := by
      rw [victim]
      exact @PortfolioHeader.readBytes_eq_read_pre c metas signers ix w.progId metas.length
        (fullBundle bounds w.progId) ⟨3, by omega⟩ evidence.right.nd fit
    refine ⟨_, target ▸ rb.lookup, .matcherFill b victim run rb.lookup
      ((openMatcherAuthorization hOpen lookup hNoSign bounds run b).2 target.symm) concrete
      (PflIdentity.ofReadback (rb.owner_eq.trans (congrArg ChainAcct.owner victim.symm))
        (rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victim.symm))
        afterHeader beforeHeader evidence.rightPres.1 evidence.rightPres.2.1 storedOwner)⟩
  · exact open_matcher_other_delta hOpen lookup hNoSign bounds policy (fun _ => target) run

/-- The three compiled trade and liquidation routes satisfy the open-portfolio rule relation. -/
theorem open_trade_liq_matcher_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hOp : op ∈ [.trade, .liquidate, .tradeWithMatcher])
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
  have run := openDispatchRun bounds opcode exec
  rcases (show op = .trade ∨ op = .liquidate ∨ op = .tradeWithMatcher from by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp) with rfl | rfl | rfl
  · exact open_trade_delta hOpen lookup hNoSign bounds run
  · exact open_liquidate_delta hOpen lookup hNoSign bounds policy h22 run
  · exact open_tradeWithMatcher_delta hOpen lookup hNoSign bounds policy run

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerMatcherStep."
end Percolator.Verify.AbstractOpenOwnerMatcherStep
