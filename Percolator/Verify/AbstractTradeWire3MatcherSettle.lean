import Percolator.Verify.AbstractTradeWire3Matcher
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
section Op23Matcher
open CpiInvokeAuto
section MatcherSettlement
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
theorem settleMatcherOffersLoop_spec_full {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState} (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8)
    (hMLen : 6 + k.toNat ≤ metas.length) (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat) (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr) (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf) (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) : DexPres
    (Dex.read s (b.dataPtr 0)) (Dex.read sEnd (b.dataPtr 0)) ∧ PflPres s sEnd (b.dataPtr 1) ∧ PflPres s sEnd
    (b.dataPtr 3) ∧
    (∀ j : Nat, j < k.toNat → MktPres (Market.read s (b.dataPtr (6 + j))) (Market.read sEnd (b.dataPtr (6 + j)))) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
    TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s sEnd 0 ∧ MatcherSettlementIm (b.dataPtr 0) (b.dataPtr 1)
    (b.dataPtr 3) ctxBuf i s sEnd ∧ (∀ j : Nat, j < k.toNat → (Market.read sEnd (b.dataPtr (6 + j))).buffer =
    (Market.read s (b.dataPtr (6 + j))).buffer ∧ (Market.read sEnd (b.dataPtr (6 + j))).cumBadDebtPaid = (Market.read s
    (b.dataPtr (6 + j))).cumBadDebtPaid) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have mkDone {i : UInt64} {s : SvmState} (hDone : i.toNat ≥ 8 ∨ s.readU64 (ctxBuf + 24) ≤ i) :
      DexPres (Dex.read s (b.dataPtr 0)) (Dex.read s (b.dataPtr 0)) ∧
      PflPres s s (b.dataPtr 1) ∧ PflPres s s (b.dataPtr 3) ∧
      (∀ j : Nat, j < k.toNat → MktPres (Market.read s (b.dataPtr (6 + j))) (Market.read s (b.dataPtr (6 + j)))) ∧
      MemBelowBoundOr (argsBuf.toNat + 32) s s (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
      TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s s 0 ∧
      MatcherSettlementIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s s ∧
      (∀ j : Nat, j < k.toNat →
        (Market.read s (b.dataPtr (6 + j))).buffer = (Market.read s (b.dataPtr (6 + j))).buffer ∧
        (Market.read s (b.dataPtr (6 + j))).cumBadDebtPaid =
          (Market.read s (b.dataPtr (6 + j))).cumBadDebtPaid) :=
    ⟨.refl _, .refl _ _, .refl _ _, fun _ _ => .refl _, .refl _ _ _, (Int.add_zero _).symm, .done hDone,
      fun _ _ => ⟨rfl, rfl⟩⟩
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases AbstractTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := AbstractTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        have low : s₂.readU8 (argsBuf + 8) = mode := by
          simp [hs₂, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU8,
            UInt64.add_assoc]
        rw [show TradeArgs.modeOff = 8 from rfl, ← low]
        svm_frame_close
      have qfBase := dataSlots_frame dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, coreCase⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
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
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hCreditRec, hImRec, hBdRec⟩ :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1) (Nat.le_trans q.frame.stack.2 (by omega))
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
          hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
          hOk
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·) := by
        simp [hikNat]
      have beforeCredit : TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s s₅ 0 := by
        unfold TradeCreditFlow
        rw [hQuad16.1, hQuad16.2.2.1, hQuad16.2.2.2.1]
        simp only [Int.add_zero]
      have credit := beforeCredit.trans (q.credit.trans hCreditRec)
      refine ⟨(hQuad16.1 ▸ q.effect.dex).trans hDRec, (hQuad16.2.2.2.2.2.2.1.trans q.effect.pl).trans hP1Rec,
        (hQuad16.2.2.2.2.2.2.2.trans q.effect.ps).trans hP3Rec, fun j hj1 => ?_,
        (hTotMem.weaken (Nat.le_refl _) fun _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hStepSub hm, hn, hin⟩).trans_same hMemRec,
        by simpa only [Int.add_zero] using credit,
        .leg hiNat hik hVal hP1 hP2 hQ1 hQ2 hL1 hL2
          (coreCase.imp id fun ⟨hm, hr, hi⟩ => ⟨hm, hr, fun e => hi (hMode16.trans e)⟩) hImRec, fun j hj1 => ?_⟩
      · by_cases hji : j = i.toNat
        · subst hji
          exact (hQuad16.2.1 ▸ q.effect.mkt).trans (hMRec _ hj1)
        · have other := hMkt j hj1
          exact (Market.read_eq_of_mem_agree other.valid fun x hx =>
            cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              other.nd (by simp +arith [hji]) other.fits hx) ▸ hMRec j hj1
      · by_cases hji : j = i.toNat
        · subst hji
          have h1 := hQuad16.2.1 ▸ q.effect.badDebt
          have h2 := hBdRec _ hj1
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        · have other := hMkt j hj1
          exact (Market.read_eq_of_mem_agree other.valid fun x hx =>
            cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              other.nd (by simp +arith [hji]) other.fits hx) ▸ hBdRec j hj1
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact mkDone (Or.inr (UInt64.not_lt.mp hik))
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact mkDone (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)))
end MatcherSettlement
/-- Op 23 request/context buffer setup: geometry, stack-only frame and readbacks before the prep loop. -/
theorem op23_setup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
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
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega
/-- Op 23 post-CPI header check and fresh context/args setup before `settleMatcherOffersLoop`. -/
theorem op23_tail {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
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
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close
/-- Pre-loop state of an Op 23 (`handleTradeWithMatcher`) run: validated prefix, CPI, and header. -/
structure Op23Cpi {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) (sPost : SvmState) where
  k8 : UInt8
  reqSeq : UInt64
  reqBuf : Ptr
  ctxBuf : Ptr
  sPrepCpi : SvmState
  afterCpi : SvmState
  settlePre : SvmState
  hk1 : 1 ≤ k8.toUInt64
  hk8 : k8.toUInt64 ≤ MAX_LEGS
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  dex : Owned (fullBundle hB progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned (fullBundle hB progId) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullBundle hB progId) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) →
    Owned (fullBundle hB progId) ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  linkL : (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 1)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩
  linkR : (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩
  hProg4Ne : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ progId
  hNotSpl : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId
  mcAcct : ChainAcct
  hMcSome : c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct
  hMcOwnEq : mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩
  hCpiWit : ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4)
      ((fullBundle hB progId).slotPtr 5) extra ((fullBundle hB progId).slotPtr 3) reqBuf
      (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
    cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
      0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi)
  hMag : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET
  hStat : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0
  hSeq : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq
  hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5])
structure Op23LoopPre {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hB : AgaveTxBounds c metas signers ix} {progId : Pubkey} {sPost : SvmState}
    (r : Op23Cpi hB progId sPost) : Prop where
  hNd5 : (fullBundle hB progId).nonDup ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ = true
  hWr5 : metaIsWritable metas
    ((fullBundle hB progId).key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩) = true
  h5Ge : ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr 5).toNat
  h5NW : ((fullBundle hB progId).slotPtr 5).toNat + 88 +
    ((fullBundle hB progId).acct ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  hMcSz : 16 + r.k8.toUInt64.toNat * 16 ≤
    ((fullBundle hB progId).acct ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩).data.size
  hLoopPre : ∃ mktArr argsBuf : Ptr,
    argsBuf.toNat + 32 ≤ r.ctxBuf.toNat ∧ r.ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧ r.ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat ∧
    (8 - 0) * 3368 ≤ r.settlePre.stackSp.toNat ∧ r.settlePre.stackSp.toNat ≤ argsBuf.toNat ∧
    r.settlePre.readU64 (r.ctxBuf + 8) = mktArr ∧
    r.settlePre.readU64 (r.ctxBuf + 24) = r.k8.toUInt64 ∧
    r.settlePre.readU64 (r.ctxBuf + 32) = argsBuf ∧
    (∀ j : Nat, j < r.k8.toUInt64.toNat →
      r.settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)) ∧
    MemBelowBoundOr (r.ctxBuf.toNat + 40) r.afterCpi r.settlePre (fun _ => False) ∧
    settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) r.ctxBuf 0 r.settlePre = .ok () sPost
end Op23Matcher
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
