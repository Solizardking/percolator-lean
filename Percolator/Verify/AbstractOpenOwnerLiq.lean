/-
  Percolator.Verify.AbstractOpenOwnerLiq — Open-portfolio non-interference and victim
  liquidation rule classification (`open_liquidate_delta`).
-/
import Percolator.Verify.AbstractOpenOwnerLiqFee
import Percolator.Verify.AbstractOpenOwnerTxRulesA
import Percolator.Verify.AbstractOpenOwnerDelta
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerLiq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire2 AbstractTradeWire3 AbstractKernelInvPfl
open TypedLiqPhases TypedLiqId AbstractLiqMode1Base TypedLiqEnv4 AgaveAuto TxCommitFrame
open AbstractOpenOwnerBase AbstractOpenOwnerTxRulesA AbstractOpenOwnerDelta
open AbstractOpenOwnerBandFrame AbstractOpenOwnerLiqFee

private theorem openLiqLt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem openFeeAgree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState}
    (foot : MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (openLiqLt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (openLiqLt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (by simpa using hj : j = 5 ∨ j = 3).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

private theorem openTakeoverExcludes
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee : SvmState}
    {n : UInt64} {lo : AccountView} {b8 : TxSlotBundle c metas signers ix w.progId 8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (nine : 9 ≤ n) (ag : ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi cpi).mem x)
    (cursor7 : AccountView.nextCursor (b8.slotPtr 7) sFee = .ok lo sFee)
    (guards : TakerGuards (b.slotPtr 0) (b.slotPtr 2) (b8.slotPtr 7) lo b.progIdPtr sFee)
    (ts : TakerSlots b8 sFee) : b8.key 7 ≠ pKey := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi b.hB
  have h9 : 9 ≤ metas.length := by
    have bound := UInt64.le_iff_toNat_le.mp nine
    have count := ((rawLoadU64_ok_iff ..).mp num).1.trans hv.numAccsEq
    rwa [count, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at bound
  have mem : MemStackOr (b.sPreCpi cpi) sFee (fun x => x.toNat < (b.slotPtr 6).toNat) :=
    fun x hx => ag x (Nat.le_of_not_lt (hx ∘ Or.inr))
  have cursor := MemStackOr.validInput_cursor_readback hv mem (idx := 7)
    (txAccSpecs_length .. ▸ (by omega : 7 < metas.length))
    (fun _ hx hw => absurd hw (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 7) (by omega)) hx.1)))
  cases cursor7.symm.trans cursor.1
  obtain ⟨_, ndOwner, signed, _, _, _, _, own⟩ := guards
  have cursor8 := MemStackOr.validInput_cursor_readback hv mem (idx := 8)
    (txAccSpecs_length .. ▸ (by omega : 8 < metas.length))
    (fun _ hx hw => absurd hw (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)))
  have nd8 := cursor8.2.2.2.1.mp ((requireNonDup_ok_iff ..).mp ndOwner).1
  let all := fullBundle b.hB w.progId
  have canonical : all.nonDup ⟨8, by omega⟩ = true := by
    change !((txAccSpecs c metas signers)[8]'_).isDup = true
    rw [nd8]
    rfl
  have header : AccMemUnchanged all.sPre sFee (all.slotPtr 8) 88 :=
    fun x hx => (ag x (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)).symm
  have valid8 : SpanValid (all.slotPtr 8) 88 := by
    have low := (all.slot_info canonical).1
    have high := (all.slot_info canonical).2.1
    change (all.slotPtr 8).toNat + 88 + (all.acct ⟨8, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at high
    exact ⟨Nat.le_trans (by decide) low, by
      change (all.slotPtr 8).toNat + 88 < 2 ^ 64
      omega⟩
  have signedKey : all.key ⟨8, by omega⟩ ∈ signers :=
    (all.slot_info canonical).2.2.2.2.2.2.2.1.mp fun hz =>
      ((requireSigner_ok_iff ..).mp signed).1
        ((header.readU8 valid8 (off := ABI.accIsSignerOffset) (by decide)).symm.trans hz)
  obtain ⟨a, old, _, hdr, _⟩ := ts.account
  have authority := (congrArg PortfolioHeader.owner hdr).trans
    (((PortfolioHeader.require_owner_ok_iff ..).mp own).1.trans (all.slot_hdr_info_of_unchanged canonical header).1)
  intro same
  obtain ⟨pre, lookup, _, _, owner⟩ := hOpen
  exact hNoSign ((owner.symm.trans (Option.some.inj ((same ▸ old).symm.trans lookup) ▸ authority)) ▸ signedKey)

private theorem openLiquidationTail
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState}
    {n sf raw cur mid fresh idx : UInt64} {mode side : UInt8}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hNoSign : ownerKey ∉ signers)
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hi : idx.toNat < 8)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi cpi) = .ok n (b.sPreCpi cpi))
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (room : StackRoom sFee 456)
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n sf
      mode side raw cur mid fresh idx sFee = .ok () post) :
    ∃ ex : List Nat, MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)) ∧
      (∀ j ∈ ex, j = 7) ∧ (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) ∧
      DMId sFee post (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (PortfolioHeader.read post (b.dataPtr 2)).owner = (PortfolioHeader.read sFee (b.dataPtr 2)).owner := by
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, cursor7, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB cpi b hnd (openFeeAgree6 foot hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    have excluded := openTakeoverExcludes hOpen hNoSign num nine (openFeeAgree6 foot hnd) cursor7 guards ts
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, h, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] h, ndj, span⟩
    exact ⟨[7], out.2.2.2.weaken (fun _ hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ portfolioLayout_totalSize ▸ typedQ.2.1))),
      fun _ => List.mem_singleton.mp, fun _ _ mem => List.mem_singleton.mp mem ▸ excluded,
      out.1, (openMode1Owner pf hi ts.frame room rest).1⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ idx mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side raw cur (room.mono (by omega)) tail
    exact ⟨[], frame.weaken (fun _ h => dirty_lift (pflFoot_inDirty b hnd P h)), nofun, nofun,
      ident, (openMode0Owner pf hi (room.mono (by omega)) tail).1⟩

private theorem openLiquidationOther
    {w : TypedWorld} {c metas signers ix ownerKey pKey} {cpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {sFee post : SvmState} {pre : ChainAcct}
    {ex : List Nat} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (hnd : ∀ i, b.nonDup i = true) (ne0 : pKey ≠ b.key 0) (ne1 : pKey ≠ b.key 1) (ne2 : pKey ≠ b.key 2)
    (foot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (keep : ∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → sFee.mem x = b.sPre.mem x)
    (tail : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (ex7 : ∀ j ∈ ex, j = 7) (extra : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pKey) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after := by
  by_cases token : pKey = b.key 3 ∨ pKey = b.key 5
  · obtain ⟨j, choice, same⟩ : ∃ j : Fin 7, (j = 3 ∨ j = 5) ∧ pKey = b.key j :=
      token.elim (fun h => ⟨3, .inl rfl, h⟩) (fun h => ⟨5, .inr rfl, h⟩)
    obtain ⟨old, oldLookup, live, _⟩ := hOpen
    cases Option.some.inj (oldLookup.symm.trans lookup)
    have clean : j.val ∉ [0, 1, 2] ++ ex := fun hit => by
      rcases List.mem_append.mp hit with h | h
      · have := openLiqLt3 h
        rcases choice with rfl | rfl
        all_goals omega
      · have := ex7 _ h
        rcases choice with rfl | rfl
        all_goals omega
    have original : b.acct j = pre := acctOrEmpty_eq_of_lookup (same ▸ lookup)
    have committed : (commitTx c metas signers post).accts pKey = some pre := by
      rw [same]
      exact open_commit_preserved_slot b j (b.hNonDup j (hnd j)) (same ▸ lookup) fun x hx =>
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
          (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clean)
          (Nat.le_refl _) (open_full_span_sub_slot b (hnd j) hx)).trans
        (keep j choice (original ▸ live) x hx)
    exact ⟨pre, committed, .stutter rfl⟩
  · refine ⟨pre, ?_, .stutter rfl⟩
    apply commitTx_acct_unchanged_of_mem_agree c metas signers ix w.progId post pKey pre b.hB lookup
    intro j hj key nd _ x hx
    have info := serializeTx_slot_info c metas signers ix w.progId b.hB hj nd
    have original : c.acctOrEmpty (metas[j]'hj).key = pre := acctOrEmpty_eq_of_lookup (key ▸ lookup)
    have clean : j ∉ [0, 1, 2] ++ ex := fun hit => (List.mem_append.mp hit).elim
      (fun m => by
        rcases (by simpa using m : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact ne0 key.symm
        · exact ne1 key.symm
        · exact ne2 key.symm) (fun m => extra j hj m key)
    have feeClean : j ∉ [5, 3] := fun hit => by
      rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
      · exact token (.inr key.symm)
      · exact token (.inl key.symm)
    have bound := original ▸ info.2.1
    have offset : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 88 + pre.data.size + _ < 2 ^ 64 at bound
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      omega)
    have span : inSpanNat (b.slotPtr j) (88 + pre.data.size) x := by
      change inSpanNat (b.slotPtr j + 40) (48 + pre.data.size) x at hx
      unfold inSpanNat at hx ⊢
      rw [offset] at hx
      omega
    exact (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj nd nofun (Or.inl clean)
      (original ▸ Nat.le_refl _) span).trans
      (mem_clean foot hj nd feeClean (Or.inl fun h => clean (List.mem_append_left ex h))
        (original ▸ Nat.le_refl _) span)

/-- Compiled liquidation preserves other open portfolios and gives the victim its exact
liquidation rule, including the trigger, exact fee, and preserved portfolio identity. -/
theorem open_liquidate_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n, _, _, idx, _, _, _, _, sIn, sSettle, _, parsed⟩ :=
    liq_prefix_state room0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    _, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tailRun⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, _⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := refresh.1.trans_same feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  obtain ⟨foot, roomOut, identity, feeOwner, keep⟩ := openFeeStage P pf hnd policy h22 hi
    ((steps.trans feeStep.1).room_after (room0.mono (by omega))) cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs idx hi)) metadata bound vm feeRun
  obtain ⟨ex, tail, ex7, extra, tailId, tailOwner⟩ :=
    openLiquidationTail hOpen hNoSign P pf hnd hi num foot roomOut tailRun
  have ne0 : pKey ≠ b.key 0 := openPfl_ne_of_size hOpen P.hD (P.szD ▸ by decide)
  have ne1 : pKey ≠ b.key 1 := openPfl_ne_of_size hOpen P.hM (P.szM ▸ by decide)
  by_cases target : pKey = b.key 2
  · have victimEq : pre = b.acct 2 := (acctOrEmpty_eq_of_lookup (target ▸ lookup)).symm
    have hdrFee : AccMemUnchanged b.sPre feeOut (b.slotPtr 2) 88 := fun _ hx =>
      (mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2))
        (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    have hdrTail : AccMemUnchanged feeOut post (b.slotPtr 2) 88 := fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) nofun (Or.inr rfl)
        (Nat.le_add_right _ _) hx).symm
    have rb := (readback_of_header ⟨hnd 2, P.wP⟩ (fun x hx => (hdrFee x hx).trans (hdrTail x hx))).1
    obtain ⟨read, _⟩ := rb.readArray portfolioLayout
      (Nat.le_of_eq ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hP)).trans P.szP).symm)
    change pflOf _ = PortfolioHeader.read post (b.dataPtr 2) at read
    have before : pflOf pre = PortfolioHeader.read (b.sPreCpi cpi) (b.dataPtr 2) := by
      rw [victimEq, show b.acct 2 = P.oP from acctOrEmpty_eq_of_lookup P.hP]
      exact P.rdP.trans (dmp_hdr_mem (b.sPreCpi_mem cpi) _).symm
    have owner := tailOwner.trans (feeOwner.trans ((congrArg PortfolioHeader.owner header).trans
      ((openSettlementSettleOwner pf hi settle roomIn).1.trans
        (congrArg PortfolioHeader.owner (pfl_read_frame pf input.1 (fun _ _ bad => bad)).1))))
    have totalId := identity.trans tailId
    obtain ⟨d, m, v, l, mi, va, tp, sl, pr, mo, si, nn, rq, raw, i, cu, mm, short, fr,
      sin, ss, sd, sfresh, head, qtyBinding, rawBinding, extras, _⟩ :=
      liquidateTransactionRules room0 (fun _ _ _ _ _ _ _ _ _ parsed _ => by
        cases unpack.symm.trans parsed
        exact pf) run
    exact ⟨_, target ▸ rb.lookup, .liquidation b victimEq run rb.lookup
      ⟨d, m, v, l, mi, va, tp, sl, pr, mo, si, nn, rq, raw, i, cu, mm, short, fr,
        sin, ss, sd, sfresh, head, qtyBinding, rawBinding, extras⟩
      (PflIdentity.ofReadback (rb.owner_eq.trans (congrArg ChainAcct.owner victimEq.symm))
        (rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victimEq.symm))
        read before totalId.2.2.2.1 totalId.2.2.2.2 owner)⟩
  · exact openLiquidationOther hOpen lookup hnd ne0 ne1 target foot keep tail ex7 extra

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerLiq."
end Percolator.Verify.AbstractOpenOwnerLiq
