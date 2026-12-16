import Percolator.Verify.AbstractTradeWire3MatcherSettle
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
/-- Post-loop decomposition of an Op 23 (`handleTradeWithMatcher`) run. -/
structure Op23Post {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hB : AgaveTxBounds c metas signers ix} {progId : Pubkey} {sPost : SvmState}
    (cpi : Op23Cpi hB progId sPost) : Prop where
  hDOut : DexPres (Dex.read cpi.settlePre ((fullBundle hB progId).dataPtr 0))
    (Dex.read sPost ((fullBundle hB progId).dataPtr 0))
  hP1Out : PflPres cpi.settlePre sPost ((fullBundle hB progId).dataPtr 1)
  hP3Out : PflPres cpi.settlePre sPost ((fullBundle hB progId).dataPtr 3)
  hMktsOut : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    MktPres (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j)))
      (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j)))
  hLoopStack : MemStackOr cpi.settlePre sPost
    ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: (List.range cpi.k8.toUInt64.toNat).map (6 + ·)))
  hLoopCredit : TradeCreditFlow ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
    ((fullBundle hB progId).dataPtr 3) cpi.settlePre sPost 0
  hImTrace : MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
    ((fullBundle hB progId).dataPtr 3) cpi.ctxBuf 0 cpi.settlePre sPost
  hSlot5Magic : ∀ a',
    (commitTx c metas signers sPost).accts
      ((fullBundle hB progId).key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩) = some a' →
    a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET
  hDPreEq : Dex.read cpi.settlePre ((fullBundle hB progId).dataPtr 0) =
    Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0)
  hLPreEq : PortfolioHeader.read cpi.settlePre ((fullBundle hB progId).dataPtr 1) =
    PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 1)
  hRPreEq : PortfolioHeader.read cpi.settlePre ((fullBundle hB progId).dataPtr 3) =
    PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)
  hP1Pre : PflPres (fullBundle hB progId).sPre cpi.settlePre ((fullBundle hB progId).dataPtr 1)
  hP3Pre : PflPres (fullBundle hB progId).sPre cpi.settlePre ((fullBundle hB progId).dataPtr 3)
  hMktPreEq : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j)) =
      Market.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr (6 + j))
  frame : AccountFrame c (commitTx c metas signers sPost) (fun key =>
    key = (fullBundle hB progId).key ⟨1, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩ ∨
    key = (fullBundle hB progId).key ⟨3, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩ ∨
    ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a)
  hLoopPre : ∃ mktArr argsBuf : Ptr,
    argsBuf.toNat + 32 ≤ cpi.ctxBuf.toNat ∧ cpi.ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
    (8 - 0) * 3368 ≤ cpi.settlePre.stackSp.toNat ∧ cpi.settlePre.stackSp.toNat ≤ argsBuf.toNat ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 8) = mktArr ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 24) = cpi.k8.toUInt64 ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 32) = argsBuf ∧
    (∀ j : Nat, j < cpi.k8.toUInt64.toNat →
      cpi.settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)) ∧
    settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) cpi.ctxBuf 0 cpi.settlePre = .ok () sPost
  hMktsBadDebt : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j))).buffer =
      (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j))).buffer ∧
    (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j))).cumBadDebtPaid =
      (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j))).cumBadDebtPaid
private theorem op23_cpi_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃ r
    : Op23Cpi hB progId sPost, Op23LoopPre r := by
  let b := fullBundle hB progId
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      b.specs (UInt64.ofNat ix.size) := b.validInputWithCpi hCpi
  have hSpLen : b.specs.length = metas.length := txAccSpecs_length c metas signers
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
    (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup (h := hRun) rfl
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
  have callCpi {n tag : UInt64} {a1 a2 : AccountView} {i1 i2 : Fin metas.length} {sAfter : SvmState}
      (htag : tag.toNat < 2 ^ 8)
      (hn : n = 1 ∨ n = 3 ∧ (b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val) ∧ b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val)
      (hBr : callExternalSigned (b.slotPtr 4) ⟨reqBuf, (((32 + k8.toUInt64 * 48) <<< 8) ||| tag) >>> 8⟩ n
        (b.slotPtr 5) 1 a1 0 a2 0 sPrepCpi = .ok () sAfter) :=
    matcherCall_spec programSlot contextSlot i1 i2 hn hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl)
      (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat htag) hPrepMem hBr
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases AbstractTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.AbstractTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (fun h => h.elim (fun hStk => by omega) fun ⟨_, hjM, _⟩ => nomatch hjM))
        (by assumption)
      exact callCpi (i1 := ⟨6 + k8.toUInt64.toNat, by omega⟩) (i2 := ⟨3, by omega⟩) (by decide)
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.AbstractTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact callCpi (i1 := contextSlot) (i2 := contextSlot) (by decide) (Or.inl rfl) hBr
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
  have hBnd : argsBuf.toNat + 32 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
      ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat ∧ (8 - 0) * 3368 ≤ settlePre.stackSp.toNat ∧
      settlePre.stackSp.toNat ≤ argsBuf.toNat := by omega
  exact ⟨⟨k8, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre,
    hreq_1.1, hreq_1.2, hMLen, dex, taker, lp, fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2,
    checked_portfolio_dex b (i := ⟨1, by omega⟩) dex.nd hkey,
    checked_portfolio_dex b (i := ⟨3, by omega⟩) dex.nd hkey_1,
    hProg4Ne, hNotSpl, mcAcct, hMcSome, hMcOwnEq, hCpiWit, hMag, hStat, hSeq,
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))⟩,
    ⟨hNd5, hI5.2.2.2.2.2.2.1.mp hrequireWritable_3, h5Ge, h5NW, hMcSz,
      mktArr, argsBuf, hBnd.1, hBnd.2.1, hMktHi, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2,
      hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hSettleStack, hTail⟩⟩
private theorem op23_slot5_and_frame {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {hB : AgaveTxBounds c metas signers ix} (r : Op23Cpi hB progId sPost)
    (lp : Op23LoopPre r) (hCtxHi : r.ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hSettleStack : MemBelowBoundOr (r.ctxBuf.toNat + 40) r.afterCpi r.settlePre (fun _ => False)) (hLoopStack :
    MemStackOr r.settlePre sPost ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: (List.range
    r.k8.toUInt64.toNat).map (6 + ·)))) : (∀ a', (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5,
    Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩) = some a' → a'.data.size < 4 ∨ byteArrayReadU32
    a'.data 0 = MAGIC_MRET) ∧ AccountFrame c (commitTx c metas signers sPost) (fun key => key = (fullBundle hB
    progId).key ⟨1, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ ∨ key = (fullBundle hB progId).key ⟨3,
    Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a) :=
    by
  have hMLen := r.hMLen
  have h5Ge := lp.h5Ge
  have h5NW := lp.h5NW
  have hMcSz := lp.hMcSz
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : ((fullBundle hB progId).dataPtr 5).toNat = ((fullBundle hB progId).slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hMcEnd (x : Ptr) (hx : inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + r.k8.toUInt64.toNat * 16) x) :
      sPost.mem x = r.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => (fullBundle hB progId).inDirtyDataSlots_sub_inDirtySlots) lp.hNd5
      (by simp +arith) hMcSz hx).trans
        (hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  refine ⟨fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_, ?_⟩
  · have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      ((fullBundle hB progId).hNonDup ⟨5, by omega⟩ lp.hNd5) lp.hWr5 hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid ((fullBundle hB progId).dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := r.afterCpi) (off := 0) (sz := 4) (fun off lt => ?_) valid (by decide)).trans r.hMag
    have at_ := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  · apply accountFrame_of_avoid hB rfl (r.hSettleMemPre.trans_union hLoopStack)
    apply SlotsAvoid.union
    · apply SlotsAvoid.of_dirtySlots
      intro i hi
      obtain rfl : i = ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ :=
        Fin.ext (List.mem_singleton.mp hi)
      exact .inr (.inr ⟨r.mcAcct, r.hMcSome, fun live => r.hProg4Ne (r.hMcOwnEq.symm.trans live.1)⟩)
    · apply SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with h | h | h | h
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h]
        exact .inr (.inr (owned_nonPfl r.dex (by decide)))
      · exact .inl (congrArg (fullBundle hB progId).key (Fin.ext h))
      · exact .inr (.inl (congrArg (fullBundle hB progId).key (Fin.ext h)))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        rw [show i = ⟨6 + j, by omega⟩ from Fin.ext eq.symm]
        exact .inr (.inr (owned_nonPfl (r.mkts j (List.mem_range.mp hj)) (by decide)))
private theorem op23_pre_reads {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {settlePre : SvmState} {k8 : UInt8} (b : TxSlotBundle c metas signers ix progId metas.length)
    (hMLen : 6 + k8.toUInt64.toNat ≤ metas.length) (hMem : MemStackOr b.sPre settlePre (b.inDirtySlots [5]))
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET) : Dex.read
    settlePre (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧ PortfolioHeader.read settlePre (b.dataPtr 1) =
    PortfolioHeader.read b.sPre (b.dataPtr 1) ∧ PortfolioHeader.read settlePre (b.dataPtr 3) = PortfolioHeader.read
    b.sPre (b.dataPtr 3) ∧ PflPres b.sPre settlePre (b.dataPtr 1) ∧ PflPres b.sPre settlePre (b.dataPtr 3) ∧ ∀ j : Nat,
    j < k8.toUInt64.toNat → Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData b hMem o.nd (by simpa using hne) o.fits hx).symm
  have hD := Dex.read_eq_of_mem_agree dex.valid (same dex (show 0 ≠ 5 by decide))
  have hL := portfolioReads taker.valid (same taker (show 1 ≠ 5 by decide))
  have hR := portfolioReads lp.valid (same lp (show 3 ≠ 5 by decide))
  have hM (j : Nat) (hj : j < k8.toUInt64.toNat) :=
    Market.read_eq_of_mem_agree (mkts j hj).valid (same (mkts j hj) (show 6 + j ≠ 5 by omega))
  exact ⟨hD, hL.1, hR.1, PflPres.of_reads hL.1 hL.2, PflPres.of_reads hR.1 hR.2, hM⟩
theorem op23_run_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃ r
    : Op23Cpi hB progId sPost, Op23Post r := by
  obtain ⟨r, lp⟩ := op23_cpi_spec hB hPol hRun
  obtain ⟨mktArr, argsBuf, hArgsFit, hCtxMkt, hMktHi, hCtxHi, hSpLo, hSpHi,
    hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hSettleStack, hTail⟩ := lp.hLoopPre
  have hk8Nat : r.k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp r.hk8
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hLoopCredit, hImTrace, hBdOut⟩ :=
    settleMatcherOffersLoop_spec_full (fullBundle hB progId) (i := 0) (k := r.k8.toUInt64) (s := r.settlePre)
      (Nat.zero_le _) hk8Nat r.hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 r.dex r.taker r.lp r.mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  obtain ⟨hDPreEq, hLPreEq, hRPreEq, hP1Pre, hP3Pre, hMktPreEq⟩ :=
    op23_pre_reads (fullBundle hB progId) r.hMLen r.hSettleMemPre r.dex r.taker r.lp r.mkts
  obtain ⟨hSlot5Magic, frame⟩ := op23_slot5_and_frame r lp hCtxHi hSettleStack hLoopStack
  exact ⟨r, ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopStack, hLoopCredit, hImTrace, hSlot5Magic,
    hDPreEq, hLPreEq, hRPreEq, hP1Pre, hP3Pre, hMktPreEq, frame,
    ⟨mktArr, argsBuf, hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi,
      hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hTail⟩, hBdOut⟩⟩
end Op23Matcher
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
