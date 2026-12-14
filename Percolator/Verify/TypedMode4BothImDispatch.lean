import Percolator.Verify.TypedMode4BothImOp23
import Percolator.Verify.TypedMode4FlipWitness

/-!
Top-level Issue #159 verification leaf:
- `TypedMode4BothIm`: `tradeNettedCore_bothIm` and `tradeNettedCore_flip_or_grow_im`
- `TypedMode4BothImOp11`: `tradeDispatch_bothIm`, `handleTrade_bothIm`, `dispatch_op11_bothIm`
- `TypedMode4BothImOp23`: `writeOfferArgs`, `MatcherSettlementBothIm`, `settleMatcherOffersLoop_bothIm`
- `TypedMode4FlipWitness`: concrete kernel-verified mode-4 flip witness
- `handleTradeWithMatcher_bothIm` / `dispatch_op23_bothIm` / `entrypoint_op11_bothIm` / `entrypoint_op23_bothIm`
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMarketSumsT3 Percolator.Verify.TypedMarketSumsT4
open Percolator.Verify.TypedMode4BothImOp11 Percolator.Verify.TypedMode4BothImOp23

private theorem op23_tail_linked {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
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
      u.slot = s.slot ∧ MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 16) = mc ∧ u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega,
    hframe.slotEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close

/-- Strengthened postcondition for Op 23 (`handleTradeWithMatcher` / `Core.dispatch` / `Core.entrypoint`):
    ties `k` to the serialized instruction byte at `ixPtr + 1`, connects `afterCpi` to `settlePre`
    (account memory agreement, `slot`, `ctx` bindings, market array, and `settleMatcherOffersLoop`),
    and provides the full `MatcherSettlementBothIm` trace. -/
def Op23BothImPost {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (sPost : SvmState) : Prop :=
  let b := fullBundle hB progId
  let ixPtr := afterAccsPtr ACC_MEM_LO b.specs + 8
  ∃ (k reqSeq : UInt64) (request ctx : Ptr) (beforeCpi afterCpi settlePre : SvmState),
    k = ((serializeTxWithCpi c metas signers ix progId hCpi).readU8 (ixPtr + 1)).toUInt64 ∧
    1 ≤ k ∧ k ≤ MAX_LEGS ∧
    ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5)
        extra (b.slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
      cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5)
        0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (b.dataPtr 5)).seq = reqSeq ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x) ∧
    settlePre.slot = afterCpi.slot ∧
    settlePre.readU64 (ctx + 0) = ixPtr ∧
    settlePre.readU64 (ctx + 16) = b.dataPtr 5 ∧
    settlePre.readU64 (ctx + 24) = k ∧
    (∀ j : Nat, j < k.toNat →
      settlePre.readU64 (settlePre.readU64 (ctx + 8) + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)) ∧
    settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre = .ok () sPost ∧
    MatcherSettlementBothIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx k 0 settlePre sPost

/-- **Op 23 (`handleTradeWithMatcher`) strengthened per-leg IM theorem** (Issue #159). -/
theorem handleTradeWithMatcher_bothIm
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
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
  have hImTrace := settleMatcherOffersLoop_bothIm b (i := 0) (k := k8.toUInt64) (s := settlePre)
    (Nat.zero_le _) hk8Nat hMLen (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
    hSettleC1 hSettleC3 hSettleC4 dex taker lp
    (fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2) (fun j _ => hSettleMktArr j) hTail
  exact ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre,
    by rw [serializeTxWithCpi_readU8, hk8Def], hreq_1.1, hreq_1.2, hCpiWit, hMag, hStat, hSeq,
    fun x hx => hSettleStack x (not_or_intro (by omega) id), hSettleSlot,
    hSettleC0, hSettleC2, hSettleC3, fun j hj => hSettleC1.symm ▸ hSettleMktArr j hj, hTail, hImTrace⟩

private theorem dispatch_of_entrypoint {s sPost : SvmState}
    (hEntry : Core.entrypoint ACC_MEM_LO s = (0, sPost)) :
    Core.dispatch ACC_MEM_LO s = .ok () sPost := by
  unfold Core.entrypoint SolanaM.runEntry at hEntry
  cases hD : Core.dispatch ACC_MEM_LO s with
  | ok u s' =>
    rw [hD] at hEntry
    cases hEntry
    cases u
    rfl
  | err code s' =>
    rw [hD] at hEntry
    have hCode : (if code == 0 then Err.customBase else code) = 0 := congrArg Prod.fst hEntry
    by_cases h0 : code = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte] at hCode
      exact absurd hCode (by decide)
    · have hNe : (code == 0) = false := beq_false_of_ne h0
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hCode
      exact absurd hCode h0

/-- **Compiled `Core.entrypoint` Op 11 (`IxOp.trade`) lift** (Issue #159). -/
theorem entrypoint_op11_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.trade)
    (hEntry : Core.entrypoint ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    Op11BothImPost (fullBundle hB progId) sPost :=
  dispatch_op11_bothIm hB hOp (dispatch_of_entrypoint hEntry)

/-- **Compiled `Core.dispatch` Op 23 (`IxOp.tradeWithMatcher`) lift** (Issue #159). -/
theorem dispatch_op23_bothIm
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op23BothImPost hB progId hCpi sPost := by
  have hHandler : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok () sPost := by
    have valid := (fullBundle hB progId).validInputWithCpi hCpi
    unfold Core.dispatch at hRun
    svm_symexec hRun
    cases valid.parseIxOnly_valid.symm.trans hparse
    simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using hRun
  exact handleTradeWithMatcher_bothIm hB hPol hHandler

/-- **Compiled `Core.entrypoint` Op 23 (`IxOp.tradeWithMatcher`) lift** (Issue #159). -/
theorem entrypoint_op23_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hEntry : Core.entrypoint ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    Op23BothImPost hB progId hCpi sPost :=
  dispatch_op23_bothIm hB hPol hOp (dispatch_of_entrypoint hEntry)

end Percolator.Verify.TypedMode4BothImDispatch

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImDispatch."
