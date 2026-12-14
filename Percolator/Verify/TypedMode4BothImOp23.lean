import Percolator.Verify.TypedMode4BothImOp11
import Percolator.Verify.TypedMarketSumsT4

/-! Op 23 (`settleMatcherOffersLoop`) strengthened per-leg IM trace (Issue #159). -/
set_option autoImplicit false
namespace Percolator.Verify.TypedMode4BothImOp23
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMarketSumsT3 Percolator.Verify.TypedMarketSumsT4
open Percolator.Verify.TypedMode4BothImCore Percolator.Verify.TypedMode4BothIm
open Percolator.Verify.TypedMode4BothImOp11

/-- Exact 5-store offer-argument write between `validateMatcherLeg` and `tradeCore`/`tradeNettedCore`. -/
def writeOfferArgs (args mkt : Ptr) (mode : UInt8) (limitPrice qty price : UInt64) : SolanaM Unit := do
  storeU64 args 0 (AccountView.keyPtr mkt)
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 (if limitPrice != 0 then 1 else 0)
  storeU64 args 16 qty
  storeU64 args 24 price

/-- Strengthened per-leg IM enforcement trace across `settleMatcherOffersLoop` (Issue #159):
    binds `k`, serialized instruction/quote fields, exact `writeOfferArgs` execution from `quotePost`
    to `corePre`, trade-arg equalities (`mktKey`, `mode`, `qty`, `execPrice`), and exact IM/non-increase
    outcomes on every leg. -/
inductive MatcherSettlementBothIm (dex taker lp ctx : Ptr) (k : UInt64) :
    UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      s.readU64 (ctx + 24) = k → (i.toNat ≥ 8 ∨ k ≤ i) → MatcherSettlementBothIm dex taker lp ctx k i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {mkt market args quotePtr maxQty limitPrice price qty : UInt64}
      {mode takerIsLong buy : UInt8} {long short : Ptr} :
      s.readU64 (ctx + 24) = k → i.toNat < 8 → i < k →
      args = s.readU64 (ctx + 32) →
      mkt = s.readU64 (s.readU64 (ctx + 8) + i * 8) →
      market = AccountView.dataPtr mkt →
      quotePtr = s.readU64 (ctx + 16) + 16 + i * 16 →
      mode = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) →
      takerIsLong = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) →
      maxQty = s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 2)) →
      limitPrice = s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) →
      buy = (if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      writeOfferArgs args mkt mode limitPrice qty price quotePost = .ok () corePre →
      corePre.readU64 (args + TradeArgs.mktKeyOff) = AccountView.keyPtr mkt →
      corePre.readU8 (args + TradeArgs.modeOff) = mode →
      corePre.readU64 (args + TradeArgs.qtyOff) = qty →
      corePre.readU64 (args + TradeArgs.execPriceOff) = price →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedBothImEnforced dex market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot) ∧
          (mode = 1 → LegNonIncreasing corePre corePost long ∧ LegNonIncreasing corePre corePost short) ∧
          ((mode = 2 ∨ mode = 3) →
            PortImOk corePost short corePre.slot ∧ LegNonIncreasing corePre corePost long))) →
      long = cond (if mode == 1 then buy == 0 else buy != 0) taker lp →
      short = cond (if mode == 1 then buy == 0 else buy != 0) lp taker →
      MatcherSettlementBothIm dex taker lp ctx k (i + 1) corePost post →
      MatcherSettlementBothIm dex taker lp ctx k i s post

theorem MatcherSettlementBothIm.toMatcherSettlementIm {dex taker lp ctx : Ptr} {k i : UInt64}
    {s post : SvmState} (h : MatcherSettlementBothIm dex taker lp ctx k i s post) :
    MatcherSettlementIm dex taker lp ctx i s post := by
  induction h with
  | done hCtx hDone => exact .done (hCtx.symm ▸ hDone)
  | leg hCtx hi hk _ _ _ _ _ _ _ _ _ hV hP1 hP2 hQ1 hQ2 hL1 hL2 _ _ _ _ _ hCore _ _ _ ih =>
    exact .leg hi (hCtx.symm ▸ hk) hV hP1 hP2 hQ1 hQ2 hL1 hL2
      (hCore.imp (fun h => ⟨h.1, h.2.1, h.2.2.toNettedOpenImEnforced⟩)
        fun h => ⟨h.1, h.2.1, h.2.2.1⟩) ih

private theorem dir_eq (m b : UInt8) :
    (b != 0) = (if m == 1 then
      (if (m != 1 && b != 0 || m == 1 && b == 0) = true then (1 : UInt8) else 0) == 0
    else (if (m != 1 && b != 0 || m == 1 && b == 0) = true then (1 : UInt8) else 0) != 0) := by
  cases hm : (m == 1)
  all_goals cases hb : (b == 0)
  all_goals simp [bne, hm, hb]

theorem settleMatcherOffersLoop_bothIm
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat) (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k) (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    MatcherSettlementBothIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf k i s sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      have hMktEq : s.readU64 (s.readU64 (ctxBuf + 8) + i * 8) = b.slotPtr (6 + i.toNat) := by
        rw [hCtx1, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp]
        exact hRd i.toNat (Nat.le_refl _) hikNat
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize hModeDef : s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hWrite : writeOfferArgs argsBuf (b.slotPtr (6 + i.toNat)) mode
          (s.readU64 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 10))) qty price s = .ok () s₅ := by
        simp only [writeOfferArgs, bind, SolanaM.bind, storeU64, storeU8, rawStoreU64, rawStoreU8,
          hs₁, hs₂, hs₃, hs₄, hs₅]
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have hMktKey16 : s₅.readU64 (argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr (b.slotPtr (6 + i.toNat)) := by
        rw [show TradeArgs.mktKeyOff = 0 from rfl]
        svm_frame_close
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        have low : s₂.readU8 (argsBuf + 8) = mode := by
          simp [hs₂, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU8,
            UInt64.add_assoc]
        rw [show TradeArgs.modeOff = 8 from rfl, ← low]
        svm_frame_close
      have hQty16 : s₅.readU64 (argsBuf + TradeArgs.qtyOff) = qty := by
        rw [show TradeArgs.qtyOff = 16 from rfl]
        svm_frame_close
      have hPrice16 : s₅.readU64 (argsBuf + TradeArgs.execPriceOff) = price := by
        rw [show TradeArgs.execPriceOff = 24 from rfl]
        svm_frame_close
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, coreCase⟩ := tradeDispatch_bothIm _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have hImRec := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega))
        ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      have hDirEq := dir_eq mode (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)))
      exact .leg hCtx3 hiNat (hCtx3 ▸ hik) hCtx4.symm hMktEq.symm rfl rfl hModeDef.symm rfl rfl rfl rfl
        hVal hP1 hP2 hQ1 hQ2 hL1 hL2 hWrite hMktKey16 hMode16 hQty16 hPrice16
        (coreCase.imp id fun ⟨hm, hr, h0, h1, h23⟩ =>
          ⟨hm, hr, fun e => h0 (hMode16.trans e), fun e => h1 (hMode16.trans e),
            fun e => h23 (e.imp hMode16.trans hMode16.trans)⟩)
        (congrArg (fun c => cond c (b.dataPtr 1) (b.dataPtr 3)) hDirEq)
        (congrArg (fun c => cond c (b.dataPtr 3) (b.dataPtr 1)) hDirEq) hImRec
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
      exact .done hCtx3 (Or.inr (UInt64.not_lt.mp (hCtx3 ▸ hik)))
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
    exact .done hCtx3 (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)))

end Percolator.Verify.TypedMode4BothImOp23

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImOp23."
