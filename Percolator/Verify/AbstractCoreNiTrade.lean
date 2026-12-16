import Percolator.Verify.AbstractCoreNiTradeB

namespace Percolator.Verify.AbstractCoreNiTrade

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open Core.TradeAndLiqOps Core.Kernels Core.Kernels.Specs
open AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases TypedLiqId TypedLiqEnv4

private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem liquidate_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have victimNe := liquidate_victim_excludes_protected hFlat b accounts pf
    accounts.hP accounts.agP hU hRun
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, _⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, feeSlots, feePfl, feeFoot, feeRoom⟩ := fee_frame hFlat accounts pf hnd hPol hi room cert
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  have hL := b.hLen
  have nd (j : Nat) (hj : j < 7) : NdSlot c metas signers j (by omega) :=
    b.hNonDup ⟨j, hj⟩ (hnd ⟨j, hj⟩)
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj)
      (clean : j ∉ dsS) : AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean feeFoot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices tail : ∃ ex : List Nat, MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧
      (∀ j ∈ ex, j < 3 ∨ j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pflKey) by
    obtain ⟨ex, tail, ex7, cleanEx⟩ := tail
    rcases feePfl tail (fun j h => (List.mem_append.mp h).elim (fun h => .inl (lt3 h)) (ex7 j)) with
      cleanFee | hKeepPfl
    · have clean (j : Nat) (hj : j < metas.length) (mem : j ∈ [0, 1, 2] ++ ex) : (metas[j]'hj).key ≠ pflKey := by
        rcases List.mem_append.mp mem with small | extra
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact size_excludes_protected hFlat accounts.hD accounts.szD (by decide)
          · exact size_excludes_protected hFlat accounts.hM accounts.szM (by decide)
          · exact victimNe
        · exact cleanEx j hj extra
      exact flat_nondelegated_of_frame (dirty := (· ≠ pflKey)) hFlat
        (accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) hB rfl
          ((feeFoot.trans tail).weaken fun _ h => h.elim
            (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, nd, hit⟩ =>
              ⟨j, hj, List.mem_append_left _ mem, nd, hit⟩)) (Or.inl ∘ Or.inl))
          fun j hj ndj dirty x hx => slot_avoid b hj ndj (fun h => dirty (cleanFee j hj h))
            (inSlotHeaderOrData_sub_inSlotFull
              (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
            (Or.inl fun h => dirty (clean j hj h))) (fun h => h rfl)
    · exact flat_nondelegated_of_account_data hFlat hKeepPfl
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, hlo, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) :
        sFee.mem x = (b.sPreCpi hCpi).mem x := by
      have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
      have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
          x.toNat < (b.slotPtr 6).toNat := by
        obtain ⟨j, mem, ndj, _, stop⟩ := hit
        have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem))
          (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
        have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
        change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
        omega
      exact feeFoot x (not_or.mpr ⟨Nat.not_lt_of_ge
        (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) above),
        not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
          (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
            (b.inDirtyDataSlots_sub_inDirtySlots
              ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
          (below fun j hj => by
            have := feeSlots j hj
            omega)), Nat.not_lt_of_ge above⟩⟩)
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => absurd (feeSlots 0 h) (by decide))).1 hN hn9 pf
      (size_le accounts.hD accounts.szD) (size_le accounts.hM accounts.szM)
      (size_le accounts.hP accounts.szP) hlq hG
    obtain ⟨oQ, eQ, typed, hdrQ, _⟩ := ts.account
    have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
    have h9 : 9 ≤ metas.length := by
      have bound := UInt64.le_iff_toNat_le.mp hn9
      have count := ((rawLoadU64_ok_iff ..).mp hN).1.trans hv.numAccsEq
      rw [count, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at bound
      exact bound
    have mem : MemStackOr (b.sPreCpi hCpi) sFee (fun x => x.toNat < (b.slotPtr 6).toNat) :=
      fun x hx => agree6 x (Nat.le_of_not_lt (hx ∘ Or.inr))
    have cursor (i : Nat) (hi : i < metas.length) (after : 6 ≤ i) :=
      MemStackOr.validInput_cursor_readback hv mem (idx := i) (txAccSpecs_length .. ▸ hi)
        fun x hx hw => absurd hw
          (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b after (Nat.le_of_lt hi)) hx.1))
    cases hlo.symm.trans (cursor 7 (by omega) (by decide)).1
    obtain ⟨_, ndOwner, signed, _, _, _, _, own⟩ := hG
    have nd8 := (cursor 8 (by omega) (by decide)).2.2.2.1.mp
      ((requireNonDup_ok_iff ..).mp ndOwner).1
    let all := fullBundle hB w.progId
    have canonical : all.nonDup ⟨8, by omega⟩ = true := by
      change !((txAccSpecs c metas signers)[8]'_).isDup = true
      rw [nd8]
      rfl
    have header : AccMemUnchanged all.sPre sFee (all.slotPtr 8) 88 :=
      fun x hx => (agree6 x
        (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)).symm
    have info := all.slot_hdr_info_of_unchanged canonical header
    have valid8 : SpanValid (all.slotPtr 8) 88 := FrameAuto.slot_spanValid (b := all) (i := ⟨8, by omega⟩)
      ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _)) _⟩ canonical
    have signerEq := header.readU8 valid8 (off := ABI.accIsSignerOffset) (by decide)
    have signedKey : all.key ⟨8, by omega⟩ ∈ signers :=
      (all.slot_info canonical).2.2.2.2.2.2.2.1.mp
        (fun hz => ((requireSigner_ok_iff ..).mp signed).1 (signerEq.symm.trans hz))
    have ownKey := (PortfolioHeader.require_owner_ok_iff ..).mp own
    have excluded := signed_owner_excludes_protected hFlat hNoSign eQ
      ((congrArg PortfolioHeader.owner hdrQ).trans (ownKey.1.trans info.1)) signedKey
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame feeRoom rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, mem, nd, span⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hit)
      exact ⟨j, hj, List.mem_append_left [7] mem, nd, span⟩
    have sizeQ : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)
    refine ⟨[7], out.2.2.2.weaken (fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical sizeQ)), fun j hj => .inr (List.mem_singleton.mp hj),
      fun j hj mem => List.mem_singleton.mp mem ▸ excluded⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, mem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot
      (feeRoom.mono (by omega)) hTail
    exact ⟨[], mem.weaken (fun x h => dirty_lift (pflFoot_inDirty b hnd accounts h)), nofun, nofun⟩

theorem tradeWithMatcher_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨_, _, _, _, _, _, _, count, _, _, _, _, _, _, _, _, frame⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  obtain ⟨nl, nr⟩ := tradeWithMatcher_excludes_protected hFlat hNoSign hB hRun (mkCanonBundle hB (by omega))
  apply flat_nondelegated_of_frame hFlat frame
  rintro (h | h | ⟨a, ha, nonPfl⟩)
  · exact nl h.symm
  · exact nr h.symm
  · obtain ⟨old, hold, live, _⟩ := hFlat
    cases Option.some.inj (ha.symm.trans hold)
    exact nonPfl live

end Percolator.Verify.AbstractCoreNiTrade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreNiTrade."
