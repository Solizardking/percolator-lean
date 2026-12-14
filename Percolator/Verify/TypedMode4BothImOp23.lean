import Percolator.Verify.TypedMode4BothImOp11
import Percolator.Verify.TypedMarketSumsT4

/-! Op 23 (`handleTradeWithMatcher` / `Core.dispatch` Op 23) lift of `NettedBothImEnforced` (Issue #159). -/
set_option autoImplicit false
namespace Percolator.Verify.TypedMode4BothImOp23
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMarketSumsT3 Percolator.Verify.TypedMarketSumsT4
open Percolator.Verify.TypedMode4BothImCore Percolator.Verify.TypedMode4BothIm
open Percolator.Verify.TypedMode4BothImOp11

/-- Strengthened per-leg IM enforcement trace across `settleMatcherOffersLoop` (Issue #159):
    binds `k = s.readU64 (ctx + 24)` and pins each leg's portfolio pointers explicitly to
    `cond (buy != 0) taker lp` and `cond (buy != 0) lp taker`, with `NettedBothImEnforced` on
    `mode = 4` and exact `PortImOk` + `LegNonIncreasing` facts on modes 0/1/2/3. -/
inductive MatcherSettlementBothIm (dex taker lp ctx : Ptr) (k : UInt64) :
    UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      s.readU64 (ctx + 24) = k → (i.toNat ≥ 8 ∨ k ≤ i) → MatcherSettlementBothIm dex taker lp ctx k i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8} {long short : Ptr} :
      s.readU64 (ctx + 24) = k → i.toNat < 8 → i < k →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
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
  | leg hCtx hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ _ _ ih =>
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
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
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
      exact .leg hCtx3 hiNat (hCtx3 ▸ hik) hVal hP1 hP2 hQ1 hQ2 hL1 hL2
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

/-- **Op 23 (`handleTradeWithMatcher`) strengthened per-leg IM theorem** (Issue #159):
    strengthens `TypedTradeWire3.handleTradeWithMatcher_h2b_im_enforced` with
    `MatcherSettlementBothIm` (`NettedBothImEnforced` on every mode-4 leg). -/
theorem handleTradeWithMatcher_bothIm
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementBothIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args k 0 settlePre sPost := by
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
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, _, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', _, hAfterStack, _⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have hImTrace := settleMatcherOffersLoop_bothIm b (i := 0) (k := k8.toUInt64) (s := settlePre)
    (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
    hSettleC1 hSettleC3 hSettleC4 dex taker lp
    (fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2) (fun j _ => hSettleMktArr j) hTail
  exact ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre,
    hreq_1.1, hreq_1.2, hCpiWit, hMag, hStat, hSeq, hImTrace⟩

/-- **Compiled `Core.dispatch` Op 23 (`IxOp.tradeWithMatcher`) lift** (Issue #159). -/
theorem dispatch_op23_bothIm
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementBothIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args k 0 settlePre sPost := by
  have hHandler : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok () sPost := by
    have valid := (fullBundle hB progId).validInputWithCpi hCpi
    unfold Core.dispatch at hRun
    svm_symexec hRun
    cases valid.parseIxOnly_valid.symm.trans hparse
    simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using hRun
  exact handleTradeWithMatcher_bothIm hB hPol hHandler

end Percolator.Verify.TypedMode4BothImOp23

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImOp23."
