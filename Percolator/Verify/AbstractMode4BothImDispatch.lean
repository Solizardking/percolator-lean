import Percolator.Verify.AbstractMode4BothImOps

/-! Top-level Issue #159 Op 23 / dispatch / entrypoint lifts. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractMode4BothImDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT3 AbstractMarketSumsT4
open AbstractMode4BothImCore AbstractMode4BothImNetted AbstractMode4BothImOps

theorem settleMatcherOffersLoop_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState} (hiLe : i.toNat ≤ k.toNat)
    (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length) (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat) (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr) (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf) (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    MatcherSettlementBothIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf k i s sEnd := by
  have ⟨hStackLt, hHi64⟩ : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases AbstractTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      have hMktEq : s.readU64 (s.readU64 (ctxBuf + 8) + i * 8) = b.slotPtr (6 + i.toNat) :=
        hCtx1 ▸ (show i * 8 = UInt64.ofNat (i.toNat * 8) by simp) ▸ hRd i.toNat (Nat.le_refl _) hikNat
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize hModeDef : s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := AbstractTradeAndLiqSpecs.matcherLeg_valid hVal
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
      have hMktKey16 : s₅.readU64 (argsBuf + 0) = AccountView.keyPtr (b.slotPtr (6 + i.toNat)) := by svm_frame_close
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := (by
        change s₅.readU8 (argsBuf + 8) = s₂.readU8 (argsBuf + 8)
        svm_frame_close : s₅.readU8 (argsBuf + TradeArgs.modeOff) = s₂.readU8 (argsBuf + 8)).trans
        (by simp [hs₂, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
          UInt64.add_assoc])
      have hQty16 : s₅.readU64 (argsBuf + 16) = qty := by svm_frame_close
      have hPrice16 : s₅.readU64 (argsBuf + 24) = price := by svm_frame_close
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp)
        (by simp +arith) (by simp +arith) (by simp)
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, coreCase⟩ := tradeDispatch_bothIm _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [LoopAuto.idx_succ_toNat hi8, Nat.sub_add_eq, Nat.sub_one_mul, Nat.le_antisymm hstack.2 hstack.1]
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
        simp only [inSpan, inSlotFull, inSpanNat, UInt64.reduceToNat] at hx hj
        omega
      have hImRec := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      have hDirEq := dir_eq_helper mode (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)))
      exact .leg hCtx3 (UInt64.lt_iff_toNat_lt.mp hi8) (hCtx3 ▸ hik) hCtx4.symm hMktEq.symm rfl rfl hModeDef.symm rfl
        rfl rfl rfl hVal hP1 hP2 hQ1 hQ2 hL1 hL2 hWrite hMktKey16 hMode16 hQty16 hPrice16
        (coreCase.imp id fun ⟨hm, hr, h0, h1, h23⟩ => ⟨hm, hr, fun e => h0 (hMode16.trans e),
          fun e => h1 (hMode16.trans e), fun e => h23 (e.imp hMode16.trans hMode16.trans)⟩)
        (congrArg (fun c => cond c (b.dataPtr 1) (b.dataPtr 3)) hDirEq)
        (congrArg (fun c => cond c (b.dataPtr 3) (b.dataPtr 1)) hDirEq) hImRec
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
      exact .done hCtx3 (Or.inr (UInt64.not_lt.mp (hCtx3 ▸ hik)))
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hOk
    exact .done hCtx3 (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)))

/-- Strengthened postcondition for Op 23 (`handleTradeWithMatcher` / `Core.dispatch` / `Core.entrypoint`). -/
def Op23BothImPost {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) (hCpi : VerifyCpiHandler) (sPost : SvmState) : Prop :=
  let b := fullBundle hB progId
  let ixPtr := afterAccsPtr ACC_MEM_LO b.specs + 8
  ∃ (k reqSeq : UInt64) (request ctx : Ptr) (beforeCpi afterCpi settlePre : SvmState),
    k = ((serializeTxWithCpi c metas signers ix progId hCpi).readU8 (ixPtr + 1)).toUInt64 ∧
    1 ≤ k ∧ k ≤ MAX_LEGS ∧ ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3)
        request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨ cpiCallMatcher (b.slotPtr 4)
        (b.slotPtr 5) 0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).seq = reqSeq ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x) ∧
    settlePre.slot = afterCpi.slot ∧ settlePre.readU64 (ctx + 0) = ixPtr ∧
    settlePre.readU64 (ctx + 16) = b.dataPtr 5 ∧ settlePre.readU64 (ctx + 24) = k ∧
    (∀ j : Nat, j < k.toNat →
      settlePre.readU64 (settlePre.readU64 (ctx + 8) + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)) ∧
    settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre = .ok () sPost ∧
    MatcherSettlementBothIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx k 0 settlePre sPost

/-- **Op 23 (`handleTradeWithMatcher`) strengthened per-leg IM theorem** (Issue #159). -/
theorem handleTradeWithMatcher_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op23BothImPost hB progId hCpi sPost := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hk8Def : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  rw [hSpLen] at hRun
  have ⟨hStackLt, hHiVal⟩ : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, _, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) := fun x hx =>
    (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', _, hAfterStack, _⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨ cpiCallMatcher (b.slotPtr 4)
          (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key ⟨4, by omega⟩ ≠ splTokenProgId := by
    rcases AbstractTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [AbstractTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) (canonical ⟨4, by omega⟩ h_nd_4) (canonical ⟨5, by omega⟩ h_nd_5)
        hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [AbstractTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨5, by omega⟩ ⟨5, by omega⟩ (Or.inl rfl)
        (canonical ⟨4, by omega⟩ h_nd_4) (canonical ⟨5, by omega⟩ h_nd_5) hPol (hPrepHdl.trans hBefHdl)
        (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleSlot, hSettleStack,
    hSettleC0, hSettleC1, hSettleC2, hSettleC3, hSettleC4⟩ :=
    op23_tail_linked ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  exact ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre, by rw [serializeTxWithCpi_readU8, hk8Def],
    hreq_1.1, hreq_1.2, hCpiWit, hMag, hStat, hSeq, fun x hx => hSettleStack x (not_or_intro (by omega) id),
    hSettleSlot, hSettleC0, hSettleC2, hSettleC3, fun j hj => hSettleC1.symm ▸ hSettleMktArr j hj, hTail,
    settleMatcherOffersLoop_bothIm b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega) hSettleC1 hSettleC3 hSettleC4 dex
      taker lp (fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2) (fun j _ => hSettleMktArr j) hTail⟩
private theorem dispatch_of_entrypoint {s sPost : SvmState}
    (hEntry : Core.entrypoint ACC_MEM_LO s = (0, sPost)) : Core.dispatch ACC_MEM_LO s = .ok () sPost := by
  unfold Core.entrypoint SolanaM.runEntry at hEntry
  cases hD : Core.dispatch ACC_MEM_LO s with
  | ok u s' => exact match u, hD ▸ hEntry with | (), rfl => rfl
  | err code s' =>
    by_cases h0 : code = 0
    · exact absurd (by simpa [hD, h0] using congrArg Prod.fst hEntry) (by decide)
    · exact absurd (by simpa [hD, h0] using congrArg Prod.fst hEntry) h0
theorem entrypoint_op11_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.trade)
    (hEntry : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    Op11BothImPost (fullBundle hB progId) sPost := dispatch_op11_bothIm hB hOp (dispatch_of_entrypoint hEntry)
theorem dispatch_op23_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op23BothImPost hB progId hCpi sPost := by
  refine handleTradeWithMatcher_bothIm (hCpi := hCpi) hB hPol ?_
  have valid := (fullBundle hB progId).validInputWithCpi hCpi
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using hRun
theorem entrypoint_op23_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hEntry : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    Op23BothImPost hB progId hCpi sPost := dispatch_op23_bothIm hB hPol hOp (dispatch_of_entrypoint hEntry)
end Percolator.Verify.AbstractMode4BothImDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMode4BothImDispatch."