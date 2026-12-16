import Percolator.Verify.AbstractCoreLiveTradeCore

namespace Percolator.Verify.AbstractCoreLiveTradeSettle

open AbstractCoreLiveClaim AbstractCoreLiveTradeCore LeanSVM LeanSVM.Verify TypedChainComposition AbstractCoreInsBufLink
open Percolator.Core.Kernels AbstractTradeWire3 Core.TradeAndLiqOps
variable {s s' : SvmState} {Q : Quad} {b : Bool}

private theorem netted_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' Q.d Q.m := by
  have ⟨r1, hHi⟩ := room
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  simp only [show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 by decide, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  obtain ⟨s3, q3, h⟩ : ∃ s3, (MathSpecs.StackStep s s3 1112 ∧ Md s s3 Q.d Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have ⟨a2l, a2r⟩ := hstack
      exact ⟨s3, MS.mono (MS.trans q2f (core_rule (b := false) qf (by omega) (by omega) hPos)) (by omega), h⟩
    · exact ⟨s₆, MS.mono (ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack) (by omega), h⟩
  have ⟨a3l, a3r⟩ := q3.1
  exact MS.mono (MS.trans q3 (tail_md (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h)) (by omega)
theorem owned_valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd
theorem owned_quad {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨owned_valid dex, owned_valid mkt, owned_valid left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨owned_valid dex, owned_valid mkt, owned_valid right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  have c := core_md qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  netted_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h
theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    FinancialEffect ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_top, netted_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 := financial_stack qf'.pfL (mem0.to_memStackOr hHi)
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1

theorem qf_cond {d m pL pS : Ptr} (tl : Bool) (qf : QuadFrame d m pL pS) :
    QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : Md s s' d m := by
  rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2
theorem settleMatcherLoop_induct {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (P : UInt64 → SvmState → SvmState → Prop)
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
    (hBase : ∀ (idx : UInt64) (st : SvmState), ¬ (idx < MAX_LEGS ∧ idx < st.readU64 (ctxBuf + 24)) → P idx st st)
    (hStep : ∀ (idx : UInt64) (hi8 : idx < MAX_LEGS) (hikNat : idx.toNat < k.toNat)
      (st s5 corePost : SvmState) (mode : UInt8) (price qty : UInt64)
      (qfBase : QuadFrame (b.dataPtr 0) (b.dataPtr (6 + idx.toNat)) (b.dataPtr 1) (b.dataPtr 3)),
      st.readU64 (ctxBuf + 8) = mktArr → st.readU64 (ctxBuf + 32) = argsBuf →
      st.readU64 (mktArr + UInt64.ofNat (idx.toNat * 8)) = b.slotPtr (6 + idx.toNat) →
      st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18)) = mode →
      price = st.readU64 (st.readU64 (ctxBuf + 16) + 16 + idx * 16 + 0) →
      qty = st.readU64 (st.readU64 (ctxBuf + 16) + 16 + idx * 16 + 8) →
      0 < price →
      s5 = ((((st.writeU64 (argsBuf + 0) (AccountView.keyPtr (b.slotPtr (6 + idx.toNat)))).writeU64
        (argsBuf + 8) mode.toUInt64).writeU8 (argsBuf + 9)
        (if st.readU64 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 10)) != 0 then 1 else 0)).writeU64
        (argsBuf + 16) qty).writeU64 (argsBuf + 24) price →
      s5.readU8 (argsBuf + TradeArgs.allowWideCloseOff) =
        (if st.readU64 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 10)) != 0 then 1 else 0) →
      s5.readU64 (argsBuf + TradeArgs.execPriceOff) = price →
      3368 ≤ s5.stackSp.toNat → s5.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Dex.read s5 (b.dataPtr 0) = Dex.read st (b.dataPtr 0) ∧
        Market.read s5 (b.dataPtr (6 + idx.toNat)) = Market.read st (b.dataPtr (6 + idx.toNat)) ∧
        PortfolioHeader.read s5 (b.dataPtr 1) = PortfolioHeader.read st (b.dataPtr 1) ∧
        PortfolioHeader.read s5 (b.dataPtr 3) = PortfolioHeader.read st (b.dataPtr 3) →
      (if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + idx.toNat))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf
        else tradeCore (b.dataPtr 0) (b.dataPtr (6 + idx.toNat))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf)
        s5 = .ok () corePost →
      MemBelowBoundOr (argsBuf.toNat + 32) st corePost (b.inDirtyDataSlots [0, 6 + idx.toNat, 1, 3]) →
      P (idx + 1) corePost sEnd → P idx st sEnd)
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    P i s sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases AbstractTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize hMode : s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨hPriceRead, hQtyRead, hP1, -, -, -, -, -, hs11⟩ := AbstractTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) :=
        show SymExec.MemBelowBoundOr _ _ _ _ by svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase (by omega) hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem := (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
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
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      exact hStep i hi8 hikNat s s₅ corePost mode price qty qfBase hCtx1 hCtx4
        (hRd i.toNat (Nat.le_refl _) hikNat) hMode hPriceRead hQtyRead hP1
        (by rw [hs₅, hs₄, hs₃, hs₂, hs₁]) (by svm_frame_close) (by svm_frame_close)
        (by omega) (by omega) ⟨hQuad16.1, hQuad16.2.1, hQuad16.2.2.1, hQuad16.2.2.2.1⟩ run hTotMem recH
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact hBase i _ (fun g => hik g.2)
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact hBase i _ (fun g => hi8 g.1)

theorem settleDelta {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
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
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → FinancialEffect s sEnd (b.dataPtr 0) (b.dataPtr (6 + j)) := by
  refine settleMatcherLoop_induct b
    (fun _ st st' => ∀ j : Nat, j < k.toNat → FinancialEffect st st' (b.dataPtr 0) (b.dataPtr (6 + j)))
    hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi hCtx1 hCtx3 hCtx4 dex left right hMkt hRd
    (fun _ _ _ _ _ => FinancialEffect.of_reads rfl rfl) ?_ hOk
  intro idx _ hikNat st s5 corePost _ _ _ qfBase _ _ _ _ _ _ _ _ _ _ hLo5 hHi5 hQuad run hTotMem recH j hj
  refine FinancialEffect.trans ?_ (recH j hj)
  by_cases eq : j = idx.toNat
  · subst j
    have f : SettleEffect _ _ := (md_dispatch _ qfBase hLo5 hHi5 run).1
    rw [hQuad.2.1] at f
    exact f
  · have o := hMkt j hj
    have clean (x : Ptr) (hx : inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x) : corePost.mem x = st.mem x :=
      cleanSlotData b ((hTotMem.to_memStackOr (by omega)).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
        o.nd (by simp +arith [eq]) o.fits hx
    have oth := Market.read_eq_of_mem_agree (s1 := st) (s2 := corePost) (owned_valid o) fun x hx => (clean x hx).symm
    exact .of_mkt_eq oth

end Percolator.Verify.AbstractCoreLiveTradeSettle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveTradeSettle."
