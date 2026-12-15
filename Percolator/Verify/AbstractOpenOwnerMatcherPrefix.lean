/-
  Percolator.Verify.AbstractOpenOwnerMatcherPrefix — Op 23 (`tradeWithMatcher`) prefix
  packaging (`OpenMatcherCtx`, `openMatcherPrefix`, `openMatcherSetup`, `matcherTailBindings`)
  and non-LP-slot open-portfolio stutter (`open_matcher_other_delta`).
-/
import Percolator.Verify.AbstractOpenOwnerDelta
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerMatcherPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Input LeanSVM.CPI FrameAuto HandlerAuto TxCommitAuto CpiInvokeAuto
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open TypedCoreExactRules TypedTradeWire3 TypedKernelInvPfl
open AbstractOpenOwnerBase AbstractOpenOwnerDelta

theorem openMatcherAuthorization
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∀ b : TxSlotBundle c metas signers ix w.progId 6,
      b.key 1 ≠ pKey ∧ (b.key 3 = pKey → (pflOf pre).matcherCtx ≠ Pubkey.zero) := by
  obtain ⟨old, oldLookup, _, _, owner⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  obtain ⟨b, _, _, _, signed, taker, lp, _⟩ :=
    TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec bounds cpi run
  intro other
  change b.key 1 ≠ pKey ∧ (b.key 3 = pKey → (pflOf pre).matcherCtx ≠ Pubkey.zero)
  constructor
  · intro eq
    obtain ⟨t, ht, _, own⟩ := taker
    rw [eq, lookup] at ht
    cases Option.some.inj ht
    exact hNoSign ((owner.symm.trans own) ▸ signed)
  · intro eq
    obtain ⟨l, hl, _, _, enabled⟩ := lp
    rw [eq, lookup] at hl
    cases Option.some.inj hl
    exact enabled

theorem openMatcherSetup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      TypedTradeWire3.MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  obtain ⟨mktArr, reqBuf, ctxBuf, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h10, h11, h12, h13⟩ :=
    TypedCoreLiveOpsDischarge.FinancialTrade.op23_setup' hSp h
  exact ⟨mktArr, reqBuf, ctxBuf, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem matcherTailBindings {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      TypedTradeWire3.MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 16) = mc ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf :=
  TypedCoreLiveOpsDischarge.FinancialTrade.op23_tail_ext hRoom hCtx hHi h

structure OpenMatcherCtx {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) (sPost : SvmState) where
  k8 : UInt8
  hkByte : k8 = TxBuilderAuto.byteArrayReadU8 ix 1
  hk1Nat : 1 ≤ k8.toUInt64.toNat
  hk8Nat : k8.toUInt64.toNat ≤ 8
  hIxFit : 2 + k8.toUInt64.toNat * 18 ≤ ix.size
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  dex : Owned (fullBundle hB progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned (fullBundle hB progId) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullBundle hB progId) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB progId).acct ⟨5, by omega⟩).data.size
  hProg4Ne : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ progId
  mcAcct : ChainAcct
  hMcSome : c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct
  hMcOwnEq : mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩
  mktArr : Ptr
  ctxBuf : Ptr
  argsBuf : Ptr
  settlePre : SvmState
  hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSpLo : (8 - 0) * 3368 ≤ settlePre.stackSp.toNat
  hSpLo5600 : 5600 + (8 - 0) * 3368 ≤ settlePre.stackSp.toNat
  hSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5])
  hSettleC0 : settlePre.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC2 : settlePre.readU64 (ctxBuf + 16) = (fullBundle hB progId).dataPtr 5
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  hMkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) →
    Owned (fullBundle hB progId) ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)
  hTail : settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
    ((fullBundle hB progId).dataPtr 3) ctxBuf 0 settlePre = .ok () sPost

theorem openMatcherPrefix
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Nonempty (OpenMatcherCtx (progId := progId) hB sPost) := by
  obtain ⟨k8, mcAcct, mktArr, _, ctxBuf, argsBuf, _, _, settlePre, ctx, hIxFit, hSp5600, hC0, hC2⟩ :=
    TypedCoreLiveOpsDischarge.FinancialTrade.matcher_prefix_ext hB hPol hRun
  have hkByte : k8 = TxBuilderAuto.byteArrayReadU8 ix 1 := by
    have h1 : 1 < ix.size := by omega
    exact ctx.hkByte.trans (ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId hB 1 h1)
  exact ⟨⟨k8, hkByte, ctx.hk1Nat, ctx.hk8Nat, hIxFit, ctx.hMLen, ctx.dex, ctx.taker, ctx.lp, ctx.hNd5,
    ctx.hMcSz, ctx.hProg4Ne, mcAcct, ctx.hMcSome, ctx.hMcOwnEq, mktArr, ctxBuf, argsBuf, settlePre,
    ctx.hArgsFit, ctx.hCtxMkt, ctx.hMktHi, ctx.hSpLo, hSp5600, ctx.hSpHi, ctx.hSettleMemPre,
    hC0, ctx.hSettleC1, hC2, ctx.hSettleC3, ctx.hSettleC4, ctx.mkts, ctx.hSettleMktArr, ctx.hTail⟩⟩

theorem open_matcher_other_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (other : ∀ b : TxSlotBundle c metas signers ix w.progId 6, pKey ≠ b.key 3)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after := by
  obtain ⟨m⟩ := openMatcherPrefix bounds policy run
  let b := fullBundle bounds w.progId
  have hMLen := m.hMLen
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := m.k8.toUInt64) (s := m.settlePre)
      (Nat.zero_le _) m.hk8Nat hMLen m.hArgsFit m.hCtxMkt m.hMktHi m.hSpLo m.hSpHi
      m.hSettleC1 m.hSettleC3 m.hSettleC4 m.dex m.taker m.lp m.hMkts (fun j _ => m.hSettleMktArr j) m.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (by have := m.hArgsFit
        have := m.hCtxMkt
        have := m.hMktHi
        omega) hLoopMem
  have auth : b.key ⟨1, by omega⟩ ≠ pKey :=
    (openMatcherAuthorization hOpen lookup hNoSign bounds run (mkCanonBundle bounds (by omega))).1
  have noLp : pKey ≠ b.key ⟨3, by omega⟩ := other (mkCanonBundle bounds (by omega))
  obtain ⟨old, oldLookup, live, _⟩ := id hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have full : MemStackOr b.sPre post
      (b.inDirtySlots ([5] ++ (0 :: 1 :: 3 :: (List.range m.k8.toUInt64.toNat).map (6 + ·)))) :=
    (m.hSettleMemPre.trans_union hLoopStack).weaken fun _ hit => hit.elim
      (fun ⟨j, hj, rest⟩ => ⟨j, List.mem_append_left _ hj, rest⟩)
      (fun hit => (b.inDirtyDataSlots_sub_inDirtySlots hit).elim fun j rest =>
        ⟨j, List.mem_append_right _ rest.1, rest.2⟩)
  refine ⟨pre, (b.commitTx_untouched_of_memStackOr rfl full ?_ (fun h => by simp [lookup] at h)).trans lookup,
    .stutter rfl⟩
  intro j _ eq hit
  rcases List.mem_append.mp hit with ctx | data
  · have same : j = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp ctx)
    subst j
    exact m.hProg4Ne (m.hMcOwnEq.symm.trans (Option.some.inj (lookup.symm.trans (eq ▸ m.hMcSome)) ▸ live.1))
  · simp only [List.mem_cons] at data
    rcases data with hd | hl | hr | hm
    · exact (openPfl_ne_of_size hOpen m.dex.old (m.dex.is.2.1 ▸ by decide)).symm
        ((congrArg b.key (Fin.ext hd)).symm.trans eq)
    · exact auth ((congrArg b.key (Fin.ext hl)).symm.trans eq)
    · exact noLp (eq.symm.trans (congrArg b.key (Fin.ext hr)))
    · obtain ⟨i, hi, same⟩ := List.mem_map.mp hm
      exact (openPfl_ne_of_size hOpen (m.hMkts i (List.mem_range.mp hi)).old
        ((m.hMkts i (List.mem_range.mp hi)).is.2.1 ▸ by decide)).symm
        ((congrArg b.key (Fin.ext same)).trans eq)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerMatcherPrefix."
end Percolator.Verify.AbstractOpenOwnerMatcherPrefix
