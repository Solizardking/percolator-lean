import Percolator.Verify.AbstractCoreLiveMatcherSetup

namespace Percolator.Verify.AbstractCoreLiveMatcherPrefix

open AbstractCoreLiveRefresh AbstractCoreLiveTradeCore AbstractCoreLiveTradeSettle AbstractCoreLiveMatcherSetup LeanSVM
open LeanSVM.Verify TypedChainComposition TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty AbstractCoreInsBufLink
open AbstractTradeWire3 Core.TradeAndLiqOps CpiInvokeAuto

theorem matcher_prefix_ext {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre,
      MatcherPrefixCtx (pid := pid) (hCpi := hCpi) hB sPost
        k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre ∧
      2 + k8.toUInt64.toNat * 18 ≤ ix.size ∧
      5600 + (8 - 0) * 3368 ≤ settlePre.stackSp.toNat ∧
      settlePre.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 ∧
      settlePre.readU64 (ctxBuf + 16) = (fullBundle hB pid).dataPtr 5 := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (fullBundle hB pid).specs (UInt64.ofNat ix.size) := (fullBundle hB pid).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB pid).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  svm_symexec hRun 32 using [Core.Kernels.pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hkByte : (serializeTxWithCpi c metas signers ix pid hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_3 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hIxFit : 2 + k8.toUInt64.toNat * 18 ≤ ix.size := by u64_arith
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB pid
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB pid i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hWr5 : metaIsWritable metas (b.key contextSlot) = true :=
    (b.slot_info hNd5).2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3 h
  have hProg4Ne : b.key programSlot ≠ pid := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, _, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB pid (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiBranch, hCpiSp', hAfterMem, hAfterStack⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ (h6k : 6 + k8.toUInt64.toNat < metas.length),
          b.nonDup ⟨6 + k8.toUInt64.toNat, h6k⟩ = true ∧
          cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr (6 + k8.toUInt64.toNat)) (b.slotPtr 3) reqBuf
            (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) := by
    rcases AbstractTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      have hNdExtra := nonDup_of_marker_above hB pid (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      have hMC := matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem (AbstractTradeAndLiqSpecs.matcherCpi_three ▸ hBr)
      exact ⟨sAfter, hJp, Or.inl ⟨by omega, hNdExtra, hBr⟩, hMC.1, hMC.2.1, hMC.2.2.1⟩
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have hMC := matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem (AbstractTradeAndLiqSpecs.matcherCpi_single ▸ hBr)
      exact ⟨sAfter, hJp, Or.inr hBr, hMC.1, hMC.2.1, hMC.2.2.1⟩
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, _, _, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack,
    hSettleC0, hSettleC2, hSettleC1, hSettleC3, hSettleC4⟩ :=
    op23_tail_ext ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  exact ⟨k8, mcAcct, mktArr, reqBuf, ctxBuf, argsBuf, sPrepCpi, afterCpi, settlePre,
    ⟨hkByte.symm, hk1Nat, hk8Nat, hMLen, dex, taker, lp, hNd4, hNd5, hWr5, hProg4Ne,
      h5Ge, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h5NW, hMcSz, hMcSome, hMcOwnEq,
      hPrepHdl.trans hBefHdl, hPrepMem, hPrepReq, by omega, by omega, by omega,
      hCpiBranch, hMag, by omega, by omega, hMktHi, by omega, by omega, hSettleStack, hSettleMemPre,
      hSettleC1, hSettleC3, hSettleC4, fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2, hSettleMktArr, hTail⟩,
    hIxFit, by omega, hSettleC0, hSettleC2⟩

theorem matcher_prefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre,
      MatcherPrefixCtx (pid := pid) (hCpi := hCpi) hB sPost
        k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hCtx, _⟩ := matcher_prefix_ext hB hPol hRun
  exact ⟨_, _, _, _, _, _, _, _, _, hCtx⟩

theorem matcher_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas signers sPost).accts
          ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨k8, _, mktArr, _, ctxBuf, argsBuf, _, _, settlePre,
    hkByte, hk1Nat, hk8Nat, hMLen, dex, taker, lp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi, _, hSettleMemPre, hSettleC1, hSettleC3, hSettleC4,
    mkts, hSettleMktArr, hTail⟩ := matcher_prefix hB hPol run
  let b := fullBundle hB w.progId
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) hMktHi)))) hLoopMem
  have loop := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre)
    (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
    hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  refine ⟨k8.toUInt64.toNat, hMLen, (UInt8.toNat_toUInt64 k8).trans (congrArg UInt8.toNat hkByte), hk1Nat, hk8Nat,
    fun j hj => ?_⟩
  have market : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET := mkts j hj
  have hNe5 : (6 + j : Nat) ∉ [5] := fun h => absurd (List.mem_singleton.mp h) (by omega)
  have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b (hSettleMemPre.trans_union hLoopStack) market.nd hNe5
  have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
  have ov := owned_valid market
  have sameM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
    Market.read_eq_of_mem_agree ov fun _ hx => (cleanSlotData b hSettleMemPre market.nd hNe5 market.fits hx).symm
  have effect : SettleEffect _ _ := loop j hj
  rw [sameM] at effect
  obtain ⟨ins, buf⟩ := effect_shapes effect (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm
    (rb.readStruct (svm_codec Market) market.fits)
  exact ⟨_, _, market.old, rb.lookup, ins, buf⟩


end Percolator.Verify.AbstractCoreLiveMatcherPrefix
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveMatcherPrefix."
