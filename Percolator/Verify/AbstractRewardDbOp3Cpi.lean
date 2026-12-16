import Percolator.Verify.AbstractRewardDbBurnInv
import Percolator.Verify.AbstractRewardDbOp2Tail
import Percolator.Verify.AbstractRewardDbOp3Tail
import LeanSVM.Verify.LinkedCpiAuto
/-! CPI branch specs (`op3_burn_branch`, `op3_sink_branch`) converging on `Op3Mid` for `op3`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp3Cpi
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardSettleAndTrace AbstractRewardDbWorld AbstractRewardDbLocal AbstractRewardDbSlots
open AbstractRewardDbCpiInv AbstractRewardDbBurnInv AbstractRewardDbOp2Tail AbstractRewardDbOp3Tail
structure Op3Mid (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e : Pubkey) (u z1 : SvmState) (qp : UInt64) : Prop where
  hl : 6 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  nd0 : Nd c t 0 (by omega)
  nd1 : Nd c t 1 (by omega)
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  qpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids
  spLo : 8 ≤ z1.stackSp.toNat
  spHi : z1.stackSp.toNat ≤ STACK_MEM_HI.toNat
  allow : ∀ x : Ptr, ¬ AllowedByte t c (edits L c 3 e e) x → z1.mem x = (t.serialize L c).mem x
  cfgEp : ∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x) →
    z1.mem x = (t.serialize L c).mem x
  qMono : (∀ x : Ptr, ¬ AllowedByte t c (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) x →
      z1.mem x = (t.serialize L c).mem x) ∨
    (∃ (j6 : 6 < t.metas.length), Nd c t 6 j6 ∧
      (t.metas[6]'j6).key = L.quoteVaultKey ∧ metaIsWritable t.metas L.quoteVaultKey = true ∧
      (dbData c L.quoteVaultKey).size = 165 ∧ bal c L.quoteVaultKey ≤ (z1.readU64 ((V t c 6).dataPtr + 64)).toNat)
  tail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
    (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids) (dbWord c e EpochOff.virtBids) qp z1 = .ok () u
private theorem op3_cfgEp {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z z0 z1 : SvmState} {e : Pubkey}
    {u : SvmState} {j3 hj' : Nat} (hb : t.Bound L c) (p : Op3Pre L c t e u z)
    (h3Eq : j3 = 3) (hj3 : j3 < t.metas.length) (hjp : hj' < t.metas.length) (hne0 : 0 ≠ hj') (hne1 : 1 ≠ hj')
    (ndj : Nd c t hj' hjp) (hZ0 : SerOk L c t z0) (hOut : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ ((V t c j3).toNat ≤ x.toNat ∧ x.toNat < (V t c j3).toNat + 253 ∨
    (V t c hj').toNat ≤ x.toNat ∧ x.toNat < (V t c hj').toNat + 253) → z1.mem x = z0.mem x)
    (hSz3 : (dbData c (t.metas[j3]'hj3).key).size = 165) (hSzJ : (dbData c (t.metas[hj']'hjp).key).size ≤ 165) :
    ∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x) →
    z1.mem x = (t.serialize L c).mem x := by
  have hl := p.hl
  have nd0 := p.nd 0 (by decide)
  have nd1 := p.nd 1 (by decide)
  have nd3 : Nd c t j3 hj3 := h3Eq ▸ p.nd 3 (by decide)
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have hD0 := slot_dPtr hb (by omega : 0 < t.metas.length) nd0
  have hD1 := slot_dPtr hb (by omega : 1 < t.metas.length) nd1
  have hLo0 := (slot_bounds hb (by omega : 0 < t.metas.length) nd0).1
  have hLo1 := (slot_bounds hb (by omega : 1 < t.metas.length) nd1).1
  have d03 := disj_nd hb (by omega : 0 < t.metas.length) hj3 (by omega) nd0 nd3
  have d0J := disj_nd hb (by omega : 0 < t.metas.length) hjp hne0 nd0 ndj
  have d13 := disj_nd hb (by omega : 1 < t.metas.length) hj3 (by omega) nd1 nd3
  have d1J := disj_nd hb (by omega : 1 < t.metas.length) hjp hne1 nd1 ndj
  rw [p.k0, p.sz0] at d03 d0J
  rw [p.k1, p.sz1] at d13 d1J
  intro x hx
  rcases hx with hC | hE
  all_goals have := inSp (by assumption)
  all_goals exact (hOut x (by omega) (by omega)).trans (hZ0 x (by omega))
theorem op3_burn_branch {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {u z z0 z1 : SvmState} {qp amt : UInt64} {bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (p : Op3Pre L c t e u z)
    (hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids)
    (hZ0Room : StackRoom z0 353) (hZ0Hand : z0.cpiHandler = defaultCpiHandler) (hZ0Mem : SerOk L c t z0)
    (hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId)
    (hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0)
    (hCpi : tokenBurnSigned (V t c 5) (V t c 3) (V t c 4) (V t c 2) amt (V t c 0).keyPtr bump z0 = .ok () z1)
    (hTail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId) (dbWord c e EpochOff.quotePot)
    (dbWord c e EpochOff.totalBids) (dbWord c e EpochOff.virtBids) qp z1 = .ok () u) : Op3Mid L c t e u z1 qp := by
  have hl := p.hl
  have nd3 := p.nd 3 (by decide)
  have nd4 := p.nd 4 (by decide)
  have hC : (8 : UInt64).toNat = 8 ∧ (36 : UInt64).toNat = 36 ∧ (64 : UInt64).toNat = 64 := by decide
  have ⟨hLo2, hHi2⟩ := slot_bounds hb (by omega : 2 < t.metas.length) (p.nd 2 (by decide))
  have ⟨hLo3, hHi3⟩ := slot_bounds hb (by omega : 3 < t.metas.length) nd3
  have ⟨hLo4, hHi4⟩ := slot_bounds hb (by omega : 4 < t.metas.length) nd4
  have ⟨hLo5, hHi5⟩ := slot_bounds hb (by omega : 5 < t.metas.length) (p.nd 5 (by decide))
  have hD3 := slot_dPtr hb (by omega : 3 < t.metas.length) nd3
  have hD4 := slot_dPtr hb (by omega : 4 < t.metas.length) nd4
  obtain ⟨hBSp, hTmOwn, hTmLen, hEscLen, hBMem⟩ := tokenBurnSigned_default_ok
    (room := hZ0Room.mono (by decide)) hZ0Hand hTpId hLo5 (by omega) hLo3 (by omega) hLo4 (by omega)
    hLo2 (by omega) hEscNoDel hCpi
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hSpNat : z1.stackSp.toNat = z0.stackSp.toNat - 344 := by
    have := hZ0Room.1
    rw [hBSp, u64_sub_toNat_noWrap (by omega), h344]
  have hM3 : SlotMem L c t z0 3 (by omega) := fun x hx _ => hZ0Mem x (by omega)
  have hM4 : SlotMem L c t z0 4 (by omega) := fun x hx _ => hZ0Mem x (by omega)
  have hSz3' : (dbData c (t.metas[3]'(by omega)).key).size = 165 :=
    (m_slot_len hb (by omega) nd3 hM3).symm.trans (congrArg UInt64.toNat hEscLen)
  have hSz4 : (dbData c (t.metas[4]'(by omega)).key).size = 82 :=
    (m_slot_len hb (by omega) nd4 hM4).symm.trans (congrArg UInt64.toNat hTmLen)
  have hTmFor : dbOwner c (t.metas[4]'(by omega)).key ≠ L.progId ∧
      (t.metas[4]'(by omega)).key ≠ L.quoteVaultKey ∧ (t.metas[4]'(by omega)).key ≠ L.targetEscrowKey :=
    ⟨(m_slot_own hb (by omega) nd4 hM4).symm.trans hTmOwn ▸ inv.accounting.binding.notToken.symm,
      mintNeQuote inv hSz4, mintNeTarget inv hSz4⟩
  have h64_3 := slot_dOff_k (off := 64) hb (by omega) (k := (t.metas[3]'(by omega)).key) rfl hSz3' nd3 (by decide)
  have h36_4 := slot_dOff_k (off := 36) hb (by omega) (k := (t.metas[4]'(by omega)).key) rfl hSz4 nd4 (by decide)
  have hNoQ : ∀ x : Ptr, ¬ AllowedByte t c (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) x →
      z1.mem x = (t.serialize L c).mem x := fun x hx =>
    (hBMem x (allow_lo hx) (fun hin => have := inSp hin
      allow_u (by omega) nd3 p.k3 (p.k3 ▸ hSz3') hx (by omega) (by omega)
        ⟨Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩)), inv.custody.distinct.symm⟩)
      (fun hin => have := inSp hin
        allow_u (by omega) nd4 rfl hSz4 hx (by omega) (by omega) ⟨Or.inl hTmFor, hTmFor.2.1⟩)).trans
      (hZ0Mem x (allow_lo hx))
  have ⟨hZ01, hZ02⟩ := hZ0Room
  exact ⟨hl, p.k0, p.k1, p.nd 0 (by decide), p.nd 1 (by decide), p.w0, p.w1, p.sz0, p.sz1, hQpEq,
    by omega, by omega, fun x hx => hNoQ x (fun h => h.elim (fun h1 => hx (Or.inl h1)) fun ⟨j, hj, hnd, h2⟩ =>
      hx (Or.inr ⟨j, hj, hnd, h2.elim Or.inl fun ⟨i, hi, hw, hEq⟩ => Or.inr ⟨i, hi, hw.1, hEq⟩⟩)),
    op3_cfgEp hb p rfl (by omega) (by omega) (by decide) (by decide) nd4 hZ0Mem
      (fun x hx hDis => hBMem x hx (fun hin => have := inSp hin
        hDis (Or.inl (by omega))) (fun hin => have := inSp hin
          hDis (Or.inr (by omega)))) hSz3' (by omega), Or.inl hNoQ, hTail⟩
theorem op3_sink_branch {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {u z z0 z1 : SvmState} {qp : UInt64} {bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (p : Op3Pre L c t e u z)
    (hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids)
    (hZ0Room : StackRoom z0 457) (hZ0Hand : z0.cpiHandler = defaultCpiHandler)
    (hZ0Priv : z0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges) (hZ0Mem : SerOk L c t z0)
    (hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId)
    (hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0)
    (hCpi : (do
      SolanaM.require (UInt64.ofNat t.metas.length >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor (V t c 5)
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok)
        ((V t c 0).dataPtr + RewOff.burnSinkTok)) RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (V t c 3)) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 (V t c 0).dataPtr RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned (V t c 5) (V t c 3) (V t c 4) burnSinkTok (V t c 2)
        (dbWord c e EpochOff.totalBids) tDec TAG_REW_AUTH (V t c 0).keyPtr bump) z0 = .ok () z1)
    (hTail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId) (dbWord c e EpochOff.quotePot)
      (dbWord c e EpochOff.totalBids) (dbWord c e EpochOff.virtBids) qp z1 = .ok () u) : Op3Mid L c t e u z1 qp := by
  have hl := p.hl
  have nd0 := p.nd 0 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  have hC : (8 : UInt64).toNat = 8 ∧ (64 : UInt64).toNat = 64 ∧
      (165 : UInt64).toNat = 165 ∧ (253 : UInt64).toNat = 253 := by decide
  have ⟨_, hHi0⟩ := slot_bounds hb (by omega : 0 < t.metas.length) nd0
  have ⟨hLo2, hHi2⟩ := slot_bounds hb (by omega : 2 < t.metas.length) nd2
  have ⟨hLo3, hHi3⟩ := slot_bounds hb (by omega : 3 < t.metas.length) nd3
  have ⟨hLo4, hHi4⟩ := slot_bounds hb (by omega : 4 < t.metas.length) nd4
  have ⟨hLo5, hHi5⟩ := slot_bounds hb (by omega : 5 < t.metas.length) nd5
  have hD0 := slot_dPtr hb (by omega : 0 < t.metas.length) nd0
  have hD3 := slot_dPtr hb (by omega : 3 < t.metas.length) nd3
  svm_symexec hCpi 8
  have hl7 : 7 ≤ t.metas.length := slot_len_ge hb (serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers
    t.ix L.progId defaultCpiHandler hb.bounds).parseIxOnly_valid (by decide) (txAccSpecs_length .. ▸ hreq)
  have j6 : 6 < t.metas.length := by omega
  have hNx5 : AccountView.nextCursor (V t c 5) z0 = .ok (V t c 6) z0 :=
    have h80 := addConst (p := V t c 5) (c := ABI.accDataLenOffset) (n := 80) rfl (by omega)
    LinkedCpiAuto.nextCursor_of_hdr_agree (hZ0Mem _ hLo5) (fun _ => u64_eq_of_range (by omega) fun x _ _ =>
      hZ0Mem x (by omega)) (slot_nextCursor hb (by omega))
  cases hNx5.symm.trans hcursor
  have nd6 : Nd c t 6 j6 := by
    have hm := ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hrequireNonDup).1
    have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
    have hLo6 : ACC_MEM_LO.toNat ≤ (V t c 6).toNat := by
      unfold V
      rw [hv.accPtr_toNat (txAccSpecs_length c t.metas t.signers ▸ Nat.le_of_lt j6)]
      omega
    exact nonDup_of_marker_on_validInput hv (txAccSpecs_length c t.metas t.signers ▸ j6) ((hZ0Mem _ hLo6).symm.trans hm)
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb j6 nd6
  have hD6 := slot_dPtr hb j6 nd6
  have hM3 : SlotMem L c t z0 3 (by omega) := fun x hx _ => hZ0Mem x (by omega)
  have hM6 : SlotMem L c t z0 6 j6 := fun x hx _ => hZ0Mem x (by omega)
  have d36 := disj_nd hb (by omega) j6 (by decide) nd3 nd6
  have hK0Ptr := slot_kPtr hb (by omega : 0 < t.metas.length) nd0
  have hz3 := z_slot_len hb (by omega) nd3 hZ0Mem
  have hz6 := z_slot_len hb j6 nd6 hZ0Mem
  obtain ⟨hBSp, _, hAdd6, _, hBal6, _, hW6, hOwn6, hLen3Eq, hLen6Eq, hXMem⟩ := transferSigned_default_ok
    (progId := L.progId) (hZ0Room.mono (by decide)) hZ0Hand hTpId hLo5 (by omega) hLo3 (by omega) hLo6 (by omega)
    hLo4 (by omega) hLo2 (by omega) (by omega) (by omega) hreq_2 (spDisj hC.2.2.2 hC.2.2.2 (by omega)) hEscNoDel hCpi
  have h448 : (448 : UInt64).toNat = 448 := rfl
  have hSpNat : z1.stackSp.toNat = z0.stackSp.toNat - 448 := by
    have := hZ0Room.1
    rw [hBSp, u64_sub_toNat_noWrap (by omega), h448]
  have hSz3' : (dbData c (t.metas[3]'(by omega)).key).size = 165 :=
    (m_slot_len hb (by omega) nd3 hM3).symm.trans (congrArg UInt64.toNat hLen3Eq)
  have hSz6 : (dbData c (t.metas[6]'j6).key).size = 165 :=
    (m_slot_len hb j6 nd6 hM6).symm.trans (congrArg UInt64.toNat hLen6Eq)
  have hOwn6Db := (m_slot_own hb j6 nd6 hM6).symm.trans hOwn6
  have hK6NeTgt : (t.metas[6]'j6).key ≠ L.targetEscrowKey := by
    rw [z_slot_key hb (by omega) nd3 hZ0Mem, z_slot_key hb j6 nd6 hZ0Mem, p.k3] at hreq_2
    exact Ne.symm hreq_2
  have h64_3 := slot_dOff_k (off := 64) hb (by omega) (k := (t.metas[3]'(by omega)).key) rfl hSz3' nd3 (by decide)
  have h64_6 := slot_dOff_k (off := 64) hb j6 (k := (t.metas[6]'j6).key) rfl hSz6 nd6 (by decide)
  have h72_3 := addConst (p := V t c 3) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have h72_6 := addConst (p := V t c 6) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have mkAllow (W : Mask) (hW3 : ∀ i, 64 ≤ i → i < 72 → W L.targetEscrowKey i)
      (hW6 : ∀ i, 64 ≤ i → i < 72 → W (t.metas[6]'j6).key i) :
      ∀ x : Ptr, ¬ AllowedByte t c W x → z1.mem x = (t.serialize L c).mem x := fun x hx =>
    (hXMem x (allow_lo hx) (by
      rintro (hS | hD | hLS | hLD)
      all_goals have := inSp (by assumption)
      · exact allow_u (by omega) nd3 p.k3 (p.k3 ▸ hSz3') hx (by omega) (by omega) (hW3 _ (by omega) (by omega))
      · exact allow_u j6 nd6 rfl hSz6 hx (by omega) (by omega) (hW6 _ (by omega) (by omega))
      · exact allow_lam (by omega) nd3 hx (by omega) (by omega)
      · exact allow_lam j6 nd6 hx (by omega) (by omega))).trans (hZ0Mem x (allow_lo hx))
  have ⟨hZ01, hZ02⟩ := hZ0Room
  refine ⟨hl, p.k0, p.k1, nd0, p.nd 1 (by decide), p.w0, p.w1, p.sz0, p.sz1, hQpEq, by omega, by omega,
    mkAllow (edits L c 3 e e) (fun _ h1 h2 => Or.inr (Or.inr (Or.inl ⟨by decide, rfl, h1, h2⟩))) fun _ h1 h2 =>
      if hQ6 : (t.metas[6]'j6).key = L.quoteVaultKey then hQ6 ▸ Or.inr (Or.inl ⟨Or.inl rfl, rfl, h1, h2⟩)
      else Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, hQ6, hK6NeTgt⟩,
    op3_cfgEp hb p rfl (by omega) j6 (by decide) (by decide) nd6 hZ0Mem (fun x hx hDis =>
      hXMem x hx (by
        unfold SplTokenSpecs.SplTransferFootprintTight inSpan
        omega)) hSz3' (by omega), ?_, hTail⟩
  · by_cases hQ6 : (t.metas[6]'j6).key = L.quoteVaultKey
    · right
      have hPre6 : (splBalance z0 (V t c 6)).toNat = bal c L.quoteVaultKey :=
        congrArg UInt64.toNat (hQ6 ▸ z_slot_u64 (off := 64) hb j6 nd6 (fitSz hSz6 (by decide)) hZ0Mem)
      have hPost6 : (z1.readU64 ((V t c 6).dataPtr + 64)).toNat = bal c L.quoteVaultKey + (E c e).totalBids := by
        change (splBalance z1 (V t c 6)).toNat = _
        rw [hBal6, (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt hAdd6), hPre6]
        rfl
      exact ⟨j6, nd6, hQ6, writable_of_priv hb j6 hQ6 nd6 hZ0Priv hW6, hQ6 ▸ hSz6, by omega⟩
    · exact Or.inl (mkAllow (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey)
        (fun _ h1 h2 => ⟨Or.inr (Or.inr (Or.inl ⟨by decide, rfl, h1, h2⟩)), inv.custody.distinct.symm⟩)
        (fun _ _ _ => ⟨Or.inl ⟨hOwn6Db ▸ inv.accounting.binding.notToken.symm, hQ6, hK6NeTgt⟩, hQ6⟩))
end Percolator.Verify.AbstractRewardDbOp3Cpi
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp3Cpi."
