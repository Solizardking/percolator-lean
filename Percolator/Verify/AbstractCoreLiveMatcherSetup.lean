import Percolator.Verify.AbstractCoreLiveTradeSettle

namespace Percolator.Verify.AbstractCoreLiveMatcherSetup

open AbstractCoreLiveTradeCore LeanSVM LeanSVM.Verify AbstractTradeWire3 Core.TradeAndLiqOps
open AbstractCoreSpecDefs (step_clock)
attribute [local svm_symexec_rule] step_clock

theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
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
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧
      u.readU64 (ctxBuf + 32) = reqBuf ∧ u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : MathSpecs.StackRoom s 576 := ⟨hSp ▸ by decide, hSp ▸ Nat.le_refl _⟩
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hsp.1 ▸ hSp ▸ hstack.1
    omega

structure MatcherPrefixCtx {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas sg ix) (post : SvmState)
    (k8 : UInt8) (mcAcct : ChainAcct) (mktArr reqBuf ctxBuf argsBuf : Ptr)
    (sPrepCpi afterCpi settlePre : SvmState) : Prop where
  hkByte : k8 = (serializeTxWithCpi c metas sg ix pid hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 + 1)
  hk1Nat : 1 ≤ k8.toUInt64.toNat
  hk8Nat : k8.toUInt64.toNat ≤ 8
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  dex : Owned (fullBundle hB pid) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned (fullBundle hB pid) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullBundle hB pid) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  hNd4 : (fullBundle hB pid).nonDup ⟨4, by omega⟩ = true
  hNd5 : (fullBundle hB pid).nonDup ⟨5, by omega⟩ = true
  hWr5 : metaIsWritable metas ((fullBundle hB pid).key ⟨5, by omega⟩) = true
  hProg4Ne : (fullBundle hB pid).key ⟨4, by omega⟩ ≠ pid
  h5Ge : ACC_MEM_LO.toNat ≤ ((fullBundle hB pid).slotPtr 5).toNat
  h5NW : ((fullBundle hB pid).slotPtr 5).toNat + 88 +
    ((fullBundle hB pid).acct ⟨5, by omega⟩).data.size < 2 ^ 64
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB pid).acct ⟨5, by omega⟩).data.size
  hMcSome : c.accts ((fullBundle hB pid).key ⟨5, by omega⟩) = some mcAcct
  hMcOwnEq : mcAcct.owner = (fullBundle hB pid).key ⟨4, by omega⟩
  hPrepHdl : sPrepCpi.cpiHandler = hCpi
  hPrepMem : MemStackOr (fullBundle hB pid).sPre sPrepCpi ((fullBundle hB pid).inDirtySlots [])
  hPrepReq : sPrepCpi.mem reqBuf = 2
  hReqFit : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat
  hPrepSpLo : 257 ≤ sPrepCpi.stackSp.toNat
  hPrepSpHi : sPrepCpi.stackSp.toNat ≤ reqBuf.toNat
  hCpiBranch :
    (∃ (h6k : 6 + k8.toUInt64.toNat < metas.length),
      (fullBundle hB pid).nonDup ⟨6 + k8.toUInt64.toNat, h6k⟩ = true ∧
      cpiCallMatcher ((fullBundle hB pid).slotPtr 4) ((fullBundle hB pid).slotPtr 5)
        ((fullBundle hB pid).slotPtr (6 + k8.toUInt64.toNat)) ((fullBundle hB pid).slotPtr 3)
        reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
    cpiCallMatcher ((fullBundle hB pid).slotPtr 4) ((fullBundle hB pid).slotPtr 5) 0 0
      reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi
  hMag : (MatcherRetHeader.read afterCpi ((fullBundle hB pid).dataPtr 5)).magic = MAGIC_MRET
  hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSpLo : (8 - 0) * 3368 ≤ settlePre.stackSp.toNat
  hSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False)
  hSettleMemPre : MemStackOr (fullBundle hB pid).sPre settlePre ((fullBundle hB pid).inDirtySlots [5])
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) →
    Owned (fullBundle hB pid) ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB pid).slotPtr (6 + j)
  hTail : settleMatcherOffersLoop ((fullBundle hB pid).dataPtr 0) ((fullBundle hB pid).dataPtr 1)
    ((fullBundle hB pid).dataPtr 3) ctxBuf 0 settlePre = .ok () post

theorem op23_tail_ext {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : MathSpecs.StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      Core.TradeAndLiqOps.validateMatcherHeader mc seq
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
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 16) = mc ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [Core.TradeAndLiqOps.validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close

end Percolator.Verify.AbstractCoreLiveMatcherSetup
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveMatcherSetup."
