import Percolator.Verify.AbstractRewardDbOp4Close
/-! Prefix inversion (`op4_pre`) and non-zero payout CPI branch (`op4_xfer_branch`) for `op4` (`handleClaimQuote`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp4Pre
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open TypedRewardCompiledTrace AbstractRewardTraceInv AbstractRewardDbWorld AbstractRewardDbLocal
open AbstractRewardDbSlots AbstractRewardDbCpiInv AbstractRewardDbOp2Tail AbstractRewardDbOp4Close
structure Op4Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e r : Pubkey) (u z0 : SvmState) (pay : UInt64) : Prop where
  hl : 9 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k2 : (t.metas[2]'(by omega)).key = r
  k5 : (t.metas[5]'(by omega)).key = L.quoteVaultKey
  k8 : (t.metas[8]'(by omega)).key = splTokenProgId
  k5ne6 : L.quoteVaultKey ≠ (t.metas[6]'(by omega)).key
  nd : ∀ j : Nat, (hj : j < 9) → Nd c t j (by omega)
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  w2 : metaIsWritable t.metas r = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  sz2 : (dbData c r).size = 120
  payEq : pay.toNat = (E c e).payout (amt c r)
  z0Room : StackRoom z0 449
  z0Hand : z0.cpiHandler = defaultCpiHandler
  z0Priv : z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  z0Mem : SerOk L c t z0
  tail : closeThen (V t c 0) (V t c 1) (V t c 2) (V t c 3) (dbWord c e EpochOff.totalBids)
    (dbWord c r BidOff.amount) pay (payEnd (V t c 0) (V t c 1) (V t c 4) (V t c 5) (V t c 6) (V t c 7) (V t c 8)
      (dbWord c e EpochOff.epochId) (dbWord c r BidOff.amount) pay) z0 = .ok () u
theorem w4_cfg (L : RewardDbLayout) (c : AccountDb) (e r : Pubkey) :
    ∀ i, 368 ≤ i → i < 384 → edits L c 4 e r L.cfgKey i :=
  fun _ h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩)))
theorem w4_ep (L : RewardDbLayout) (c : AccountDb) (e r : Pubkey) : ∀ i, 96 ≤ i → i < 112 → edits L c 4 e r e i :=
  fun _ h1 _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))⟩))))
theorem w4_rc (L : RewardDbLayout) (c : AccountDb) (e r : Pubkey) :
    ∀ i, i < 120 → edits L c 4 e r r i := fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))
theorem op4_pre {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) : ∃ z0 pay, Op4Pre L c t e r u z0 pay := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_claim_iff j).mp ok
  unfold handleClaimQuote checkRewardCfg checkEpochAcc requireKeyEq at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hl : 9 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq
  have hlt (k : Nat) (hk : k < 9) : k < t.metas.length := Nat.lt_of_lt_of_le hk hl
  cases (slot_nextCursor hb (hlt 0 (by decide))).symm.trans hcursor
  cases (slot_nextCursor hb (hlt 1 (by decide))).symm.trans hcursor_1
  cases (slot_nextCursor hb (hlt 2 (by decide))).symm.trans hcursor_2
  cases (slot_nextCursor hb (hlt 3 (by decide))).symm.trans hcursor_3
  cases (slot_nextCursor hb (hlt 4 (by decide))).symm.trans hcursor_4
  cases (slot_nextCursor hb (hlt 5 (by decide))).symm.trans hcursor_5
  cases (slot_nextCursor hb (hlt 6 (by decide))).symm.trans hcursor_6
  cases (slot_nextCursor hb (hlt 7 (by decide))).symm.trans hcursor_7
  have hnd : ∀ idx : Nat, (hi : idx < 9) → Nd c t idx (hlt idx hi) := fun idx hi => match idx with
    | 0 => slot_nonDup hb _ hrequireNonDup | 1 => slot_nonDup hb _ hrequireNonDup_1
    | 2 => slot_nonDup hb _ hrequireNonDup_2 | 3 => slot_nonDup hb _ hrequireNonDup_3
    | 4 => slot_nonDup hb _ hrequireNonDup_4 | 5 => slot_nonDup hb _ hrequireNonDup_5
    | 6 => slot_nonDup hb _ hrequireNonDup_6 | 7 => slot_nonDup hb _ hrequireNonDup_7
    | 8 => slot_nonDup hb _ hrequireNonDup_8
  have nd0 := hnd 0 (by decide)
  have nd1 := hnd 1 (by decide)
  have nd2 := hnd 2 (by decide)
  have nd5 := hnd 5 (by decide)
  have k0 := slot_AtKey (hlt 0 (by decide)) hb.cfg
  have k1 := slot_AtKey (hlt 1 (by decide)) ep
  have k2 := slot_AtKey (hlt 2 (by decide)) rc
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb _ nd0 hreq_8
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb _ nd1 hreq_11
  have sz2 : (dbData c r).size = 120 := k2 ▸ slot_size_eq hb _ nd2 hreq_16
  have k5 : (t.metas[5]'(hlt 5 (by decide))).key = L.quoteVaultKey := (slot_key hb _ nd5).symm.trans (hreq_22.trans
    ((k0 ▸ slot_readPubkey (off := RewOff.quoteVault) hb _ nd0
      (fitSz (k0 ▸ sz0) (by decide)) (by decide)).trans inv.accounting.binding.quoteKey))
  have k5ne6 : L.quoteVaultKey ≠ (t.metas[6]'(hlt 6 (by decide))).key := fun heq =>
    hreq_24 (((slot_key hb _ nd5).trans k5).trans (heq.trans (slot_key hb _ (hnd 6 (by decide))).symm))
  have k8 : (t.metas[8]'(hlt 8 (by decide))).key = splTokenProgId := (slot_key hb _ (hnd 8 (by decide))).symm.trans
    (hreq_26.symm.trans ((k5 ▸ slot_owner hb _ nd5).trans inv.accounting.binding.quoteOwner))
  have hEpW (off : UInt64) (hf : off.toNat + 8 ≤ 112) := k1 ▸ slot_readU64 (off := off) hb _ nd1 (k1 ▸ sz1 ▸ hf)
  have hEpId := hEpW EpochOff.epochId (by decide)
  have hTot := hEpW EpochOff.totalBids (by decide)
  have hBid := k2 ▸ slot_readU64 (off := BidOff.amount) hb _ nd2 (fitSz (k2 ▸ sz2) (by decide))
  rcases (do_ite_ok_iff ..).mp hg with ⟨_, hg⟩ | ⟨hNotPos, hg⟩
  · svm_symexec hg 1
    obtain ⟨pay, z0, hMd, hg⟩ := SymExec.step_bind hg
    have hDenNat : ((t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
        (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat =
        (E c e).totalBids + (E c e).virtBids := by
      rw [u64_add_toNat_noWrap hadd, hTot, hEpW EpochOff.virtBids (by decide)]
      rfl
    obtain ⟨hDenPos, hPayNat, hZRoom, hZHand, hZPriv, hZMem⟩ :=
      mulDiv64_acc_ok (need := 449) (stackRoom_ser (by decide)) rfl rfl (fun _ _ => rfl) hMd
    have hPayEq : pay.toNat = (E c e).payout (amt c r) := by
      unfold AbstractRewardTraceInv.Epoch.payout batchPayoutNat
      rw [hDenNat] at hPayNat hDenPos
      rw [hEpW EpochOff.quotePot (by decide), hBid] at hPayNat
      rw [ite_eq_right (by omega)]
      exact hPayNat
    exact ⟨z0, pay, hl, k0, k1, k2, k5, k8, k5ne6, hnd, k0 ▸ slot_writable hb _ nd0 hreq_2,
      k1 ▸ slot_writable hb _ nd1 hreq_3, k2 ▸ slot_writable hb _ nd2 hreq_4, sz0, sz1, sz2, hPayEq,
      hZRoom, hZHand, hZPriv, hZMem, by
        unfold closeThen closeRoll payEnd at *
        simpa only [bind_assoc] using hEpId ▸ hTot ▸ hBid ▸ hg⟩
  · have hRowMem : (e, p ++ r :: q) ∈ L.settledEpochs := sp ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have hNotBoth : ¬ (0 < amt c r ∧ 0 < (dbEpoch c e (p ++ r :: q)).totalBids) := fun ⟨hB, hT⟩ =>
      hNotPos (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (hBid ▸ hB)),
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (hTot ▸ hT))⟩)
    exact ⟨t.serialize L c, 0, hl, k0, k1, k2, k5, k8, k5ne6, hnd, k0 ▸ slot_writable hb _ nd0 hreq_2,
      k1 ▸ slot_writable hb _ nd1 hreq_3, k2 ▸ slot_writable hb _ nd2 hreq_4, sz0, sz1, sz2,
      (zeroPay (inv.accounting.epochs _ hRowMem).1 (amt c r)
        (List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_self ..))) hNotBoth).symm,
      stackRoom_ser (n := 449) (by decide), rfl, rfl, fun _ _ => rfl, by
        unfold closeThen closeRoll payEnd at *
        simpa only [bind_assoc] using hEpId ▸ hTot ▸ hBid ▸ hg⟩
theorem op4_xfer_branch {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u z0 z1 z2 : SvmState} {pay : UInt64} {qDec bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (pr : Op4Pre L c t e r u z0 pay)
    (eq : d = commitTx c t.metas t.signers u) (hOwnE : dbOwner c e = L.progId) (hOwnR : dbOwner c r = L.progId)
    (hZ1Sp : z1.stackSp = z0.stackSp) (hZ1Hd : z1.cpiHandler = z0.cpiHandler)
    (hZ1Pr : z1.callerSlotPrivileges = z0.callerSlotPrivileges)
    (hZ1Other : ∀ (j : Nat) (hj : j < t.metas.length), 4 ≤ j → Nd c t j hj → SlotMem L c t z1 j hj)
    (hCloseAllow : ∀ (W : Mask), (∀ i, 368 ≤ i → i < 384 → W L.cfgKey i) →
    (∀ i, 96 ≤ i → i < 112 → W e i) → (∀ i, i < 120 → W r i) →
    ∀ x : Ptr, ¬ AllowedByte t c W x → z1.mem x = (t.serialize L c).mem x)
    (hXfer : CPI.tokenTransferCheckedSigned (V t c 8) (V t c 5) (V t c 7) (V t c 6) (V t c 4)
    pay qDec TAG_REW_AUTH (V t c 0).keyPtr bump z1 = .ok () z2) (hUMem : u.mem = z2.mem) :
    Local t c u (edits L c 4 e r) ∧ (∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨
    inSpan (V t c 1).dataPtr 112 x ∨ inSpan (V t c 2).dataPtr 120 x) → u.mem x = z1.mem x) ∧
    bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey ∧ bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey := by
  have hl := pr.hl
  have nd5 := pr.nd 5 (by decide)
  have nd6 := pr.nd 6 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb (by omega : 0 < t.metas.length) (pr.nd 0 (by decide))
  have hK0 := slot_kPtr hb (by omega) (pr.nd 0 (by decide))
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb (by omega : 4 < t.metas.length) (pr.nd 4 (by decide))
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb (by omega : 5 < t.metas.length) nd5
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb (by omega : 6 < t.metas.length) nd6
  obtain ⟨hLo7, hHi7⟩ := slot_bounds hb (by omega : 7 < t.metas.length) (pr.nd 7 (by decide))
  obtain ⟨hLo8, hHi8⟩ := slot_bounds hb (by omega : 8 < t.metas.length) (pr.nd 8 (by decide))
  have hD5 := slot_dPtr hb (by omega : 5 < t.metas.length) nd5
  have hD6 := slot_dPtr hb (by omega : 6 < t.metas.length) nd6
  have hC : (8 : UInt64).toNat = 8 ∧ (64 : UInt64).toNat = 64 ∧ (72 : UInt64).toNat = 72 ∧
      (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (120 : UInt64).toNat = 120 ∧
      (165 : UInt64).toNat = 165 ∧ (253 : UInt64).toNat = 253 := by decide
  have hM5 := hZ1Other 5 (by omega) (by decide) nd5
  have hM6 := hZ1Other 6 (by omega) (by decide) nd6
  have d56 := disj_nd hb (by omega : 5 < t.metas.length) (by omega : 6 < t.metas.length) (by decide) nd5 nd6
  have hQNoDel : z1.readU32 ((V t c 5).dataPtr + 72) = 0 := by
    have hSz5I : 108 < (dbData c L.quoteVaultKey).size := by
      have hI := inv.custody.quoteInitialized
      unfold dbByte byteArrayRead at hI
      split at hI
      · assumption
      · exact absurd hI (by decide)
    rw [← pr.k5] at hSz5I
    exact (pr.k5 ▸ m_slot_u32 (off := 72) hb (by omega) nd5 (by omega) hM5).trans inv.custody.quoteDelegate
  have hDist56 : accKey z1 (V t c 5) ≠ accKey z1 (V t c 6) := by
    unfold accKey
    rw [m_slot_key hb (by omega) nd5 hM5, m_slot_key hb (by omega) nd6 hM6, pr.k5]
    exact pr.k5ne6
  have hTpId : accKey z1 (V t c 8) = splTokenProgId ∨ accKey z1 (V t c 8) = splToken2022ProgId :=
    Or.inl ((m_slot_key hb (by omega) (pr.nd 8 (by decide))
      (hZ1Other 8 (by omega) (by decide) (pr.nd 8 (by decide)))).trans pr.k8)
  have hLen5 := m_slot_len hb (by omega) nd5 hM5
  have hLen6 := m_slot_len hb (by omega) nd6 hM6
  obtain ⟨_, hLe5, hAdd6, hBal5, hBal6, hW5, hW6, hOwn6, hLen5Eq, hLen6Eq, hXMem⟩ :=
    transferSigned_default_ok (progId := L.progId) ⟨hZ1Sp ▸ pr.z0Room.1, hZ1Sp ▸ pr.z0Room.2⟩
      (hZ1Hd.trans pr.z0Hand) hTpId hLo8 (by omega) hLo5 (by omega) hLo6 (by omega) hLo7 (by omega)
      hLo4 (by omega) (by omega) (by omega) hDist56 (spDisj hC.2.2.2.2.2.2.2 hC.2.2.2.2.2.2.2 (by omega)) hQNoDel hXfer
  have hSz5 : (dbData c L.quoteVaultKey).size = 165 := (pr.k5 ▸ hLen5).symm.trans (congrArg UInt64.toNat hLen5Eq)
  have hSz6 : (dbData c (t.metas[6]'(by omega)).key).size = 165 := hLen6.symm.trans (congrArg UInt64.toNat hLen6Eq)
  have hOwn6Db := (m_slot_own hb (by omega) nd6 hM6).symm.trans hOwn6
  have h64_5 := slot_dOff_k (off := 64) hb (by omega) pr.k5 hSz5 nd5 (by decide)
  have h64_6 := slot_dOff_k (off := 64) hb (by omega) (k := (t.metas[6]'(by omega)).key) rfl hSz6 nd6 (by decide)
  have h72_5 := addConst (p := V t c 5) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have h72_6 := addConst (p := V t c 6) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have mkLoc (W : Mask) (h0 : ∀ i, 368 ≤ i → i < 384 → W L.cfgKey i) (h1 : ∀ i, 96 ≤ i → i < 112 → W e i)
      (h2 : ∀ i, i < 120 → W r i) (h5 : ∀ i, 64 ≤ i → i < 72 → W L.quoteVaultKey i)
      (h6 : ∀ i, 64 ≤ i → i < 72 → W (t.metas[6]'(by omega)).key i) : Local t c u W :=
    local_of_allowed hb fun x hx => (congrFun hUMem x).trans ((hXMem x (allow_lo hx) (by
      rintro (hS | hD | hLS | hLD)
      all_goals have := inSp (by assumption)
      · exact allow_u (by omega) nd5 pr.k5 hSz5 hx (by omega) (by omega) (h5 _ (by omega) (by omega))
      · exact allow_u (by omega) nd6 rfl hSz6 hx (by omega) (by omega) (h6 _ (by omega) (by omega))
      · exact allow_lam (by omega) nd5 hx (by omega) (by omega)
      · exact allow_lam (by omega) nd6 hx (by omega) (by omega))).trans (hCloseAllow W h0 h1 h2 x hx))
  have hLoc : Local t c u (edits L c 4 e r) := mkLoc (edits L c 4 e r) (w4_cfg L c e r) (w4_ep L c e r) (w4_rc L c e r)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨Or.inr rfl, rfl, h1, h2⟩)) fun _ h1 h2 =>
      if hT6 : (t.metas[6]'(by omega)).key = L.targetEscrowKey then
        hT6 ▸ Or.inr (Or.inr (Or.inl ⟨by decide, rfl, h1, h2⟩))
      else Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, pr.k5ne6.symm, hT6⟩
  have hPriv1 := hZ1Pr.trans pr.z0Priv
  simp only [splBalance, show (SPL_TOKEN_AMOUNT_OFF : UInt64) = 64 from rfl] at hLe5 hAdd6 hBal5 hBal6
  have hPre5 : (z1.readU64 ((V t c 5).dataPtr + 64)).toNat = bal c L.quoteVaultKey :=
    congrArg UInt64.toNat (pr.k5 ▸ m_slot_u64 (off := 64) hb (by omega) nd5 (fitSz (pr.k5 ▸ hSz5) (by decide)) hM5)
  have hQvEq : bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey := by
    have hPost5 := (eq ▸ commit_bal hb hLoc (by omega) pr.k5 nd5
        (writable_of_priv hb (by omega) pr.k5 nd5 hPriv1 hW5) hSz5).trans
      (congrArg UInt64.toNat (readU64_eq_of_mem_eq fun _ _ => congrFun hUMem _))
    have hSub5 := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr hLe5)
    rw [hPost5, hBal5, hSub5, ← hPre5]
    omega
  have hEscMono : bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey := by
    by_cases hT6 : (t.metas[6]'(by omega)).key = L.targetEscrowKey
    · have hPre6 : (z1.readU64 ((V t c 6).dataPtr + 64)).toNat = bal c L.targetEscrowKey :=
        congrArg UInt64.toNat (hT6 ▸ m_slot_u64 (off := 64) hb (by omega) nd6 (fitSz hSz6 (by decide)) hM6)
      have hPost6 := (eq ▸ commit_bal hb hLoc (by omega) hT6 nd6 (writable_of_priv hb (by omega) hT6 nd6 hPriv1 hW6)
        (hT6 ▸ hSz6)).trans (congrArg UInt64.toNat (readU64_eq_of_mem_eq fun _ _ => congrFun hUMem _))
      have hAdd6N : (z1.readU64 ((V t c 6).dataPtr + 64) + pay).toNat =
          (z1.readU64 ((V t c 6).dataPtr + 64)).toNat + pay.toNat :=
        (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt hAdd6)
      rw [hPost6, hBal6, hAdd6N, hPre6]
      omega
    · have hFrNoT : Frame c d (fun k i => edits L c 4 e r k i ∧ k ≠ L.targetEscrowKey) := eq ▸ liftFrame (mkLoc _
        (fun i h1 h2 => ⟨w4_cfg L c e r i h1 h2, (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).2⟩)
        (fun i h1 h2 => ⟨w4_ep L c e r i h1 h2, (inv.accounting.binding.not_vault hOwnE).2⟩)
        (fun i hi => ⟨w4_rc L c e r i hi, (inv.accounting.binding.not_vault hOwnR).2⟩)
        (fun _ h1 h2 => ⟨Or.inr (Or.inl ⟨Or.inr rfl, rfl, h1, h2⟩), inv.custody.distinct⟩)
        (fun _ _ _ => ⟨Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, pr.k5ne6.symm, hT6⟩, hT6⟩))
      exact Nat.le_of_eq (congrArg (fun x => (byteArrayReadU64 x 64).toNat) (hFrNoT.same fun _ hW => hW.2 rfl)).symm
  refine ⟨hLoc, fun x hx => ?_, hQvEq, hEscMono⟩
  have dj (j : Nat) (hj : j < t.metas.length) (hne : j ≠ 5 ∧ j ≠ 6) (ndj : Nd c t j hj)
      (hIn : (V t c j).dataPtr.toNat ≤ x.toNat ∧ x.toNat < (V t c j).dataPtr.toNat +
        (dbData c (t.metas[j]'hj).key).size) : u.mem x = z1.mem x := by
    have _ := slot_dPtr hb hj ndj
    have ⟨_, _⟩ := slot_bounds hb hj ndj
    have _ := disj_nd hb hj (by omega : 5 < t.metas.length) hne.1 ndj nd5
    have _ := disj_nd hb hj (by omega : 6 < t.metas.length) hne.2 ndj nd6
    refine (congrFun hUMem x).trans (hXMem x (by omega) ?_)
    unfold SplTokenSpecs.SplTransferFootprintTight
    rintro (hS | hD | hLS | hLD)
    all_goals have := inSp (by assumption)
    all_goals omega
  rcases hx with hC | hE | hR
  all_goals have := inSp (by assumption)
  · exact dj 0 (by omega) ⟨by decide, by decide⟩ (pr.nd 0 (by decide)) (by
      rw [pr.k0, pr.sz0]
      omega)
  · exact dj 1 (by omega) ⟨by decide, by decide⟩ (pr.nd 1 (by decide)) (by
      rw [pr.k1, pr.sz1]
      omega)
  · exact dj 2 (by omega) ⟨by decide, by decide⟩ (pr.nd 2 (by decide)) (by
      rw [pr.k2, pr.sz2]
      omega)
end Percolator.Verify.AbstractRewardDbOp4Pre
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp4Pre."
