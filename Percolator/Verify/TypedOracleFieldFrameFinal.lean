import Percolator.Verify.TypedOracleFieldFrameTrade

/-!
Op 23 (`tradeWithMatcher`) and complete dispatcher-level oracle-field frame for Issue #139:
across all 21 live operations of `Core.dispatch`, only op 2 (`createMarket`) and op 4
(`updateOracle`, op 3 retired) can modify a surviving market's `markPrice`, `kLong`, `kShort`,
or `lastOracleSlot`, and op 4 requires the `oracleAuth` signer and strict slot progression
(`lastOracleSlot < c.slot`).
-/

namespace Percolator.Verify.TypedOracleFieldFrameFinal

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedOracleIdK
open Percolator.Verify.TypedOracleTradeIdK Percolator.Verify.TypedOracleFieldFrame
open Percolator.Verify.TypedOracleFieldFrameTrade Percolator.Verify.TypedTradeWire3
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.CpiInvokeAuto

private theorem rOracle_inSpan' {m : Ptr} (vm : SpanValid m Market.size) {x : Ptr} (hx : ROracle m x) :
    inSpan m Market.size x := by
  have h80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
  have h256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
  have hSz : 272 ≤ Market.size.toNat := by decide
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    simp only [h80, h256, UInt64.reduceToNat] at h1 h2
    exact ⟨by omega, by omega⟩

private theorem tradeDispatch_qoracle {d m pL pS args : Ptr} {mode : UInt8} (takerLong : Bool)
    (qf : QuadFrame d m pL pS) {s s' : SvmState} (room : StackRoom s 3368)
    (h : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
          else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () s') :
    QOracle m s s' := by
  cases takerLong
  all_goals by_cases hm : (mode == 4) = true
  all_goals simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true] at h
  · exact (tradeNettedCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
  · exact (tradeCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
  · exact (tradeNettedCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1
  · exact (tradeCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1

private theorem settleMatcherOffersLoop_qoracle
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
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
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → QOracle (b.dataPtr (6 + j)) s sEnd := by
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
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := dataSlots_frame dex market left right (by simp +arith) (by simp) (by simp)
        (by simp +arith) (by simp +arith) (by simp)
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, -⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hQi := tradeDispatch_qoracle _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s corePost
          (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (TypedTradeWire3.MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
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
      have hRec := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega))
        ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
        hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
        hOk
      intro j hj1
      have hStepJ : QOracle (b.dataPtr (6 + j)) s corePost := by
        by_cases hji : j = i.toNat
        · subst hji
          have hPreQ : QOracle (b.dataPtr (6 + i.toNat)) s s₅ :=
            QOracle.of_stackOnly market.valid (hPreMem16.to_memStackOr hArgs32Lt)
          exact fun x hx => (hQi x hx).trans (hPreQ x hx)
        · have other := hMkt j hj1
          intro x hx
          exact TypedTradeWire3.cleanSlotData b
            ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            other.nd (by simp +arith [hji]) other.fits (rOracle_inSpan' other.valid hx)
      exact fun x hx => (hRec j hj1 x hx).trans (hStepJ x hx)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      intro _ _ _ _
      rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    intro _ _ _ _
    rfl

private theorem mkt_hdr_unch {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {ds : List Nat} {j : Fin n}
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots ds x))
    (hnd : b.nonDup j = true) (hne5 : j.val ≠ 5) :
    AccMemUnchanged b.sPre sPost (b.slotPtr j.val) 88 := fun x hx =>
  (hMem x (by
    have hSlotJ := b.slot_info hnd
    have hGap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hx1 := hx.1
    have hx2 := h88 ▸ hx.2
    rintro (hStk | ⟨i5, hi5, nd5, hIn5⟩ | ⟨id, _, ndd, hInd⟩)
    · omega
    · have h5 : i5.val = 5 := List.mem_singleton.mp hi5
      have hne : j ≠ i5 := fun h => hne5 (h ▸ h5)
      have hDisj := TxCommitFrame.slotDisjoint hne hnd nd5
      unfold TxCommitFrame.SlotDisjoint at hDisj
      have h1 := hIn5.1
      have h2 := hIn5.2
      omega
    · by_cases heq : id = j
      · subst heq
        have hdp : (b.dataPtr id.val).toNat = (b.slotPtr id.val).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr id.val) (by omega)
        have h1 := hInd.1
        omega
      · have hDisj := TxCommitFrame.slotDisjoint heq ndd hnd
        unfold TxCommitFrame.SlotDisjoint at hDisj
        have hInfo := (b.slot_info ndd).2.1
        have hdp : (b.dataPtr id.val).toNat = (b.slotPtr id.val).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr id.val) (by omega)
        have h1 := hInd.1
        have h2 := hInd.2
        omega)).symm

/-- Op 23 (`tradeWithMatcher`) preserves all market oracle fields across every settled leg and CPI. -/
theorem keep_tradeWithMatcher (w : TypedWorld) : TypedOracleFieldFrame.Keeps w .tradeWithMatcher := by
  intro c c' hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB hPol _ _ hRun _ =>
    unfold LiveOp.handler at hRun
    obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
    obtain ⟨mktArr, argsBuf, hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi,
      hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hTail⟩ := p0.hLoopPre
    let b := fullBundle hB w.progId
    have hk8Nat : c0.k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp c0.hk8
    have hMLen := c0.hMLen
    let contextSlot : Fin metas.length := ⟨5, by omega⟩
    have hLoopQ := settleMatcherOffersLoop_qoracle b (i := 0) (k := c0.k8.toUInt64) (s := c0.settlePre)
      (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 c0.dex c0.taker c0.lp c0.mkts (fun j _ => hSettleMktArr j) hTail
    have allMemory := c0.hSettleMemPre.trans_union p0.hLoopStack
    have ac : AccountFrame c (commitTx c metas sg sPost)
        (fun key => key = b.key contextSlot ∨
          ∃ i : Fin metas.length, i.val ∈ (0 :: 1 :: 3 :: (List.range c0.k8.toUInt64.toNat).map (6 + ·)) ∧
            b.key i = key) := by
      apply accountFrame_of_avoid hB rfl allMemory
      apply SlotsAvoid.union
      · exact SlotsAvoid.of_dirtySlots fun i hi => Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))
      · exact SlotsAvoid.of_dirtyDataSlots fun i hi => Or.inr ⟨i, hi, rfl⟩
    intro k a b' ha hma _ hb _
    by_cases hInMkt : ∃ j : Nat, ∃ hj : j < c0.k8.toUInt64.toNat, b.key ⟨6 + j, by omega⟩ = k
    · obtain ⟨j, hj, rfl⟩ := hInMkt
      have market := c0.mkts j hj
      have hPreQ : QOracle (b.dataPtr (6 + j)) b.sPre c0.settlePre := fun x hx =>
        TypedTradeWire3.cleanSlotData b c0.hSettleMemPre market.nd (by simp +arith) market.fits
          (rOracle_inSpan' market.valid hx)
      have hEqJ := QOracle.toEq market.valid fun x hx => (hLoopQ j hj x hx).trans (hPreQ x hx)
      have hHdrUnch : AccMemUnchanged b.sPre sPost (b.slotPtr (6 + j)) 88 :=
        mkt_hdr_unch b (j := ⟨6 + j, by omega⟩) allMemory market.nd (show 6 + j ≠ 5 by omega)
      have rdJ := (TxCommitFrame.readback_of_header (b := b) (i := ⟨6 + j, by omega⟩)
        ⟨market.nd, market.wr⟩ hHdrUnch).1
      have hRdPost : mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩)) =
          Market.read sPost (b.dataPtr (6 + j)) :=
        rdJ.readStruct (svm_codec Market) market.fits
      have hRdPre : mktOf (b.acct ⟨6 + j, by omega⟩) = Market.read b.sPre (b.dataPtr (6 + j)) :=
        (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm
      have haEq : a = b.acct ⟨6 + j, by omega⟩ := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
      have hPostEq : (commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩) = b' := by
        simp [Chain.acctOrEmpty, hb]
      rw [haEq, hRdPre, ← hPostEq, hRdPost]
      exact hEqJ
    · have hClean : ¬ (k = b.key contextSlot ∨
          ∃ i : Fin metas.length, i.val ∈ (0 :: 1 :: 3 :: (List.range c0.k8.toUInt64.toNat).map (6 + ·)) ∧
            b.key i = k) := by
        rintro (rfl | ⟨i, hi, rfl⟩)
        · have := Option.some.inj (ha.symm.trans c0.hMcSome)
          exact c0.hProg4Ne (c0.hMcOwnEq.symm.trans (this ▸ hma.1))
        · simp only [List.mem_cons] at hi
          rcases hi with h0 | h1 | h3 | hM
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.dex.old) ▸ hma.2.1).symm.trans c0.dex.is.2.1)
              (by decide)
          · rw [show i = ⟨1, by omega⟩ from Fin.ext h1] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.taker.old) ▸ hma.2.1).symm.trans c0.taker.is.2.1)
              (by decide)
          · rw [show i = ⟨3, by omega⟩ from Fin.ext h3] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.lp.old) ▸ hma.2.1).symm.trans c0.lp.is.2.1)
              (by decide)
          · obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hM
            exact hInMkt ⟨j, List.mem_range.mp hjR, congrArg b.key (Fin.ext hjEq)⟩
      obtain ⟨b'', hb'', _, hdata, _⟩ := ac.present k a hClean ha
      have hbEq : b' = b'' := Option.some.inj (hb.symm.trans hb'')
      subst hbEq
      exact mktEq_of_data_eq hdata

/-- Complete dispatcher-level oracle-field frame (Issue #139):
    unconditionally over any `Chain` (classic SPL or Token-2022 DEXes alike, with no `w.Inv` premise),
    for any successful execution of `Core.dispatch`,
    - if the op is neither op 2 (`createMarket`) nor op 4 (`updateOracle`, op 3 retired), every
      surviving market belonging to `w.dexKey` has `markPrice`, `kLong`, `kShort`, and
      `lastOracleSlot` strictly preserved (`Frozen`).
    - if the op is op 4 (`updateOracle`), the target market's `oracleAuth` signed the tx and
      strict slot progression (`lastOracleSlot < c.slot`) holds (`UpdateOK`). -/
theorem dispatchFrame (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () sPost)
    (hScope : ∀ op : LiveOp, byteArrayRead ix 0 = op.code → w.VaultSeedScope op metas) :
    ∃ op : LiveOp, byteArrayRead ix 0 = op.code ∧
      ((op ≠ .createMarket ∧ op ≠ .updateOracle → TypedOracleFieldFrame.Frozen w c (commitTx c metas sg sPost)) ∧
       (op = .updateOracle →
         ∃ (u : Lifecycle.UpdateOracleAccs.Bundle c metas sg ix w.progId) (a : ChainAcct),
           UpdateOK c sg u.mktKey a)) := by
  obtain ⟨op, hCode, hOp⟩ := routeOK hB hRun
  have hStep : TypedChainStep w (.live op) c (commitTx c metas sg sPost) :=
    .live op c metas sg ix hCpi sPost hB hPol h22 hSig hOp (hScope op hCode)
  refine ⟨op, hCode, ?_, ?_⟩
  · intro hNe
    cases op with
    | initDex => exact keep_initDex w c _ hStep
    | createMarket => exact absurd rfl hNe.1
    | updateOracle => exact absurd rfl hNe.2
    | initPortfolio => exact keep_initPortfolio w c _ hStep
    | depositCollateral => exact keep_depositCollateral w c _ hStep
    | withdrawCollateral => exact keep_withdrawCollateral w c _ hStep
    | depositInsurance => exact keep_depositInsurance w c _ hStep
    | withdrawInsurance => exact keep_withdrawInsurance w c _ hStep
    | depositBuffer => exact keep_depositBuffer w c _ hStep
    | withdrawBuffer => exact keep_withdrawBuffer w c _ hStep
    | trade => exact keep_trade w c _ hStep
    | liquidate => exact keep_liquidate w c _ hStep
    | clearDeadLeg => exact keep_clearDeadLeg w c _ hStep
    | startWindDown => exact keep_startWindDown w c _ hStep
    | resolveMarket => exact keep_resolveMarket w c _ hStep
    | claimResolved => exact keep_claimResolved w c _ hStep
    | claimReward => exact keep_claimReward w c _ hStep
    | closeAccount => exact keep_closeAccount w c _ hStep
    | setPortfolioMatcher => exact keep_setPortfolioMatcher w c _ hStep
    | refreshLeg => exact keep_refreshLeg w c _ hStep
    | tradeWithMatcher => exact keep_tradeWithMatcher w c _ hStep
  · intro hUpd
    subst hUpd
    exact update hB hOp

end Percolator.Verify.TypedOracleFieldFrameFinal

#print axioms Percolator.Verify.TypedOracleFieldFrameFinal.keep_tradeWithMatcher
#print axioms Percolator.Verify.TypedOracleFieldFrameFinal.dispatchFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleFieldFrameFinal."
