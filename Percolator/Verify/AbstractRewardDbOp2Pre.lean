import Percolator.Verify.AbstractRewardDbOp2Tail
/-! Prefix inversion for `op2` (`handleSubmitBid`): extracts slots `0..7` and receipt branch into `bidCreditTail`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp2Pre
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld
open AbstractRewardDbLocal AbstractRewardDbSlots AbstractRewardDbOp2Tail
structure Op2Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) (e r : Pubkey) (u z1 : SvmState) : Prop where
  hl : 8 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k2 : (t.metas[2]'(by omega)).key = r
  k5 : (t.metas[5]'(by omega)).key = L.targetEscrowKey
  k7 : (t.metas[7]'(by omega)).key = dbPubkey c L.cfgKey RewOff.targetTokProg
  k4ne5 : (t.metas[4]'(by omega)).key ≠ L.targetEscrowKey
  nd : ∀ j : Nat, (hj : j < 8) → Nd c t j (by omega)
  sig3 : (t.metas[3]'(by omega)).key ∈ t.signers
  w1 : metaIsWritable t.metas e = true
  w2 : metaIsWritable t.metas r = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  sz2 : (dbData c r).size = 120
  own2 : dbOwner c r = L.progId
  z1Room : StackRoom z1 377
  z1Hand : z1.cpiHandler = defaultCpiHandler
  z1Priv : z1.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  z1Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (V t c 2).dataPtr 120 x →
    z1.mem x = (t.serialize L c).mem x
  preRc : magic c r = 0 ∨ RewardReceiptBound L c r e (dbWord c e EpochOff.epochId)
  z1Mg : z1.readU32 ((V t c 2).dataPtr + BidOff.magic) = MAGIC_BID
  z1Cfg : readPubkey z1 ((V t c 2).dataPtr + BidOff.cfg) = L.cfgKey
  z1Ep : readPubkey z1 ((V t c 2).dataPtr + BidOff.epochAcc) = e
  z1Id : z1.readU64 ((V t c 2).dataPtr + BidOff.epochId) = dbWord c e EpochOff.epochId
  z1Amt : (z1.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat = if magic c r = 0 then 0 else amt c r
  tail : ∃ amount : UInt64, bidCreditTail (V t c 0) (V t c 1) (V t c 2) (V t c 3) (V t c 4)
    (V t c 5) (V t c 6) (V t c 7) amount (dbWord c e EpochOff.epochId) z1 = .ok () u
theorem op2_pre {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 2) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) : ∃ z1 : SvmState, Op2Pre L c t e r u z1 := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_bid_iff j).mp ok
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hl : 8 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq.1
  cases (slot_nextCursor hb (by omega : 0 < t.metas.length)).symm.trans hcursor
  cases (slot_nextCursor hb (by omega : 1 < t.metas.length)).symm.trans hcursor_1
  cases (slot_nextCursor hb (by omega : 2 < t.metas.length)).symm.trans hcursor_2
  cases (slot_nextCursor hb (by omega : 3 < t.metas.length)).symm.trans hcursor_3
  cases (slot_nextCursor hb (by omega : 4 < t.metas.length)).symm.trans hcursor_4
  cases (slot_nextCursor hb (by omega : 5 < t.metas.length)).symm.trans hcursor_5
  cases (slot_nextCursor hb (by omega : 6 < t.metas.length)).symm.trans hcursor_6
  have hnd : ∀ idx : Nat, (hi : idx < 8) → Nd c t idx (by omega) := fun idx hi => match idx with
    | 0 => slot_nonDup hb _ hrequireNonDup | 1 => slot_nonDup hb _ hrequireNonDup_1
    | 2 => slot_nonDup hb _ hrequireNonDup_2 | 3 => slot_nonDup hb _ hrequireNonDup_3
    | 4 => slot_nonDup hb _ hrequireNonDup_4 | 5 => slot_nonDup hb _ hrequireNonDup_5
    | 6 => slot_nonDup hb _ hrequireNonDup_6 | 7 => slot_nonDup hb _ hrequireNonDup_7
  have nd0 := hnd 0 (by decide)
  have nd1 := hnd 1 (by decide)
  have nd2 := hnd 2 (by decide)
  have nd5 := hnd 5 (by decide)
  have k0 := slot_AtKey (by omega) hb.cfg
  have k1 := slot_AtKey (by omega) ep
  have k2 := slot_AtKey (by omega) rc
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb (by omega) nd0 hreq_5
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb (by omega) nd1 hreq_8
  obtain ⟨_, z, hClk, hg⟩ := SymExec.step_bind hg
  obtain ⟨hZRoom, hZHand, hZPriv, hZMem⟩ := getSlot_room (n := 377) (by decide) hClk
  svm_symexec hg
  have k5 : (t.metas[5]'(by omega)).key = L.targetEscrowKey := (z_slot_key hb (by omega) nd5 hZMem).symm.trans
    (hreq_15.trans ((k0 ▸ z_slot_pk (off := RewOff.targetEscrow) hb (by omega) nd0
      (fitSz (k0 ▸ sz0) (by decide)) (by decide) hZMem).trans inv.accounting.binding.targetKey))
  have k7 : (t.metas[7]'(by omega)).key = dbPubkey c L.cfgKey RewOff.targetTokProg :=
    (z_slot_key hb (by omega) (hnd 7 (by decide)) hZMem).symm.trans (hreq_17.trans (k0 ▸
      z_slot_pk (off := RewOff.targetTokProg) hb (by omega) nd0 (fitSz (k0 ▸ sz0) (by decide)) (by decide) hZMem))
  have k4ne5 : (t.metas[4]'(by omega)).key ≠ L.targetEscrowKey := fun heq =>
    hreq_18 (((z_slot_key hb (by omega) (hnd 4 (by decide)) hZMem).trans heq).trans
      (k5.symm.trans (z_slot_key hb (by omega) nd5 hZMem).symm))
  have ⟨hLo2, hHi2⟩ := slot_bounds hb (by omega : 2 < t.metas.length) nd2
  have hD2 := slot_dPtr hb (by omega) nd2
  have sz2 : (dbData c r).size = 120 :=
    k2 ▸ ((z_slot_len hb (by omega) nd2 hZMem).symm.trans (congrArg UInt64.toNat hreq_21))
  have own2 : dbOwner c r = L.progId := k2 ▸ z_slot_own_pid hb (by omega) nd2 j.parse hZMem hreq_20
  have hEpIdZ : z.readU64 ((V t c 1).dataPtr + EpochOff.epochId) = dbWord c e EpochOff.epochId :=
    k1 ▸ z_slot_u64 (off := EpochOff.epochId) hb (by omega) nd1 (fitSz (k1 ▸ sz1) (by decide)) hZMem
  have hRcMgZ : z.readU32 ((V t c 2).dataPtr + BidOff.magic) = magic c r := by
    have := k2 ▸ sz2
    have hEq : z.readU32 ((V t c 2).dataPtr + BidOff.magic) = (t.serialize L c).readU32 (V t c 2).dataPtr := by
      change z.readU32 ((V t c 2).dataPtr + 0) = _
      rw [UInt64.add_zero]
      exact u32_eq_of_range (by omega) fun x _ _ => hZMem x (by omega)
    exact hEq.trans (k2 ▸ slot_magic_eq hb (by omega) nd2 (fitSz (k2 ▸ sz2) (by decide)))
  rcases (do_ite_ok_iff ..).mp hg with ⟨hFr, hg⟩ | ⟨hTop, hg⟩
  · have hMg0 : magic c r = 0 := hRcMgZ.symm.trans (eq_of_beq hFr)
    svm_symexec hg 2
    obtain ⟨_, z1, hFresh, hTail⟩ := SymExec.step_bind (show ((do
        zeroWords (V t c 2).dataPtr 0 (BidOff.size >>> 3)
        storeU32 (V t c 2).dataPtr BidOff.magic MAGIC_BID
        pubkeyCopy ((V t c 2).dataPtr + BidOff.cfg) (V t c 0).keyPtr
        pubkeyCopy ((V t c 2).dataPtr + BidOff.epochAcc) (V t c 1).keyPtr
        pubkeyCopy ((V t c 2).dataPtr + BidOff.bidder) (V t c 3).keyPtr
        storeU64 (V t c 2).dataPtr BidOff.epochId (z.readU64 ((V t c 1).dataPtr + EpochOff.epochId))) >>= fun _ =>
      bidCreditTail (V t c 0) (V t c 1) (V t c 2) (V t c 3) (V t c 4) (V t c 5) (V t c 6) (V t c 7)
        (z.readU64 (j.ix.ptr + 1)) (z.readU64 ((V t c 1).dataPtr + EpochOff.epochId))) z = .ok () u from by
      unfold bidCreditTail
      simpa only [bind_assoc, Nat.reduceAdd] using hg)
    obtain ⟨hLo0, hHi0⟩ := slot_bounds_k hb (by omega : 0 < t.metas.length) k0 sz0 nd0
    obtain ⟨hLo1, hHi1⟩ := slot_bounds_k hb (by omega : 1 < t.metas.length) k1 sz1 nd1
    have hSz2' : (dbData c (t.metas[2]'(by omega)).key).size = 120 := k2 ▸ sz2
    have hK0 := slot_kPtr hb (by omega) nd0
    have hK1 := slot_kPtr hb (by omega) nd1
    have d20 := disj_k hb (by omega) (by omega) (by decide) nd2 nd0 k2 k0 sz2 sz0
    have d21 := disj_k hb (by omega) (by omega) (by decide) nd2 nd1 k2 k1 sz2 sz1
    have hC : (120 : UInt64).toNat = 120 ∧ (32 : UInt64).toNat = 32 := by decide
    obtain ⟨hFMem, hFSt, ⟨hFHand, hFPriv⟩, hFMg, hFCfg, hFEp, hFId, hFAmt⟩ :=
      freshReceipt_spec (spVal rfl (by omega) (by omega)) (spVal rfl (by omega) (by omega))
        (spVal rfl (by omega) (by omega)) (spDisj hC.1 hC.2 (by omega)) (spDisj hC.1 hC.2 (by omega)) hFresh
    have hF1 := hFSt.1
    have hZR1 := hZRoom.1
    have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨z1, hl, k0, k1, k2, k5, k7, k4ne5, hnd, slot_isSigner hb (by omega) (hnd 3 (by decide)) hreq_1,
      k1 ▸ slot_writable hb (by omega) nd1 hreq_2, k2 ▸ slot_writable hb (by omega) nd2 hreq_3,
      sz0, sz1, sz2, own2, ⟨by omega, Nat.le_trans hFSt.2 hZRoom.2⟩, hFHand.trans hZHand, hFPriv.trans hZPriv,
      fun x hx hN => (hFMem x (fun h => h.elim (fun _ => by
        have := hZRoom.2
        omega) hN)).trans (hZMem x hx),
      Or.inl hMg0, hFMg, hFCfg.trans ((z_slot_key hb (by omega) nd0 hZMem).trans k0),
      hFEp.trans ((z_slot_key hb (by omega) nd1 hZMem).trans k1), hFId.trans hEpIdZ,
      (by
        rw [ite_eq_left hMg0, hFAmt]
        rfl), ⟨_, hEpIdZ ▸ hTail⟩⟩
  · have hMgNe0 : magic c r ≠ 0 := fun h0 => hTop (by
      rw [hRcMgZ, h0]
      rfl)
    svm_symexec hg 9
    exact ⟨z, hl, k0, k1, k2, k5, k7, k4ne5, hnd, slot_isSigner hb (by omega) (hnd 3 (by decide)) hreq_1,
      k1 ▸ slot_writable hb (by omega) nd1 hreq_2, k2 ▸ slot_writable hb (by omega) nd2 hreq_3,
      sz0, sz1, sz2, own2, hZRoom, hZHand, hZPriv, fun x hx _ => hZMem x hx,
      Or.inr ⟨own2, hRcMgZ.symm.trans hreq_22,
        (k2 ▸ z_slot_pk (off := BidOff.cfg) hb (by omega) nd2 (fitSz (k2 ▸ sz2) (by decide))
          (by decide) hZMem).symm.trans (hreq_23.trans ((z_slot_key hb (by omega) nd0 hZMem).trans k0)),
        (k2 ▸ z_slot_pk (off := BidOff.epochAcc) hb (by omega) nd2 (fitSz (k2 ▸ sz2) (by decide))
          (by decide) hZMem).symm.trans (hreq_24.trans ((z_slot_key hb (by omega) nd1 hZMem).trans k1)),
        (k2 ▸ z_slot_u64 (off := BidOff.epochId) hb (by omega) nd2 (fitSz (k2 ▸ sz2) (by decide))
          hZMem).symm.trans (hreq_26.trans hEpIdZ)⟩,
      hreq_22, hreq_23.trans ((z_slot_key hb (by omega) nd0 hZMem).trans k0),
      hreq_24.trans ((z_slot_key hb (by omega) nd1 hZMem).trans k1), hreq_26.trans hEpIdZ,
      (ite_eq_right hMgNe0).symm ▸ congrArg UInt64.toNat
        (k2 ▸ z_slot_u64 (off := BidOff.amount) hb (by omega) nd2 (fitSz (k2 ▸ sz2) (by decide)) hZMem),
      ⟨_, hEpIdZ ▸ hg⟩⟩
end Percolator.Verify.AbstractRewardDbOp2Pre
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp2Pre."
