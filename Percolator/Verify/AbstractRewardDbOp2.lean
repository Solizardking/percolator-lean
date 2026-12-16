import Percolator.Verify.AbstractRewardDbPres4
import Percolator.Verify.AbstractRewardDbOp2Pre
/-! Execution inversion, persistent readback, and `CompleteRewardDbInv` preservation for `op2` (`handleSubmitBid`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp2
open LeanSVM Input Verify MathSpecs CPI Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardDbWorld AbstractRewardDbPres4 AbstractRewardDbLocal AbstractRewardDbSlots
open AbstractRewardDbCpiInv AbstractRewardDbOp2Tail AbstractRewardDbOp2Pre
theorem z1_other {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z1 : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (j2 : 2 < t.metas.length) (hne : j ≠ 2)
    (ndj : Nd c t j hj) (nd2 : Nd c t 2 j2) (sz2 : (dbData c (t.metas[2]'j2).key).size = 120)
    (hZ1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (V t c 2).dataPtr 120 x →
    z1.mem x = (t.serialize L c).mem x) : SlotMem L c t z1 j hj := fun x hx1 hx2 => by
  have := (slot_bounds hb hj ndj).1
  have := (slot_bounds hb j2 nd2).2
  have := slot_dPtr hb j2 nd2
  have := disj_nd hb hj j2 hne ndj nd2
  exact hZ1 x (by omega) fun hin => by
    have := inSp hin
    have : (120 : UInt64).toNat = 120 := rfl
    omega
theorem mask2_and_obs2 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 2) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) : Frame c d (edits L c 2 e r) ∧ D2 L c d e r := by
  have ⟨inv, us, _, hb, _⟩ := h
  obtain ⟨z1, p⟩ := op2_pre h ep rc ok
  have hl := p.hl
  have nd1 := p.nd 1 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  have hM {j : Nat} (hj : j < t.metas.length) (hne : j ≠ 2) (ndj : Nd c t j hj) : SlotMem L c t z1 j hj :=
    z1_other hb hj (by omega) hne ndj nd2 (p.k2 ▸ p.sz2) p.z1Mem
  obtain ⟨hLo1, hHi1⟩ := slot_bounds_k hb (by omega : 1 < t.metas.length) p.k1 p.sz1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds_k hb (by omega : 2 < t.metas.length) p.k2 p.sz2 nd2
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb (by omega : 3 < t.metas.length) (p.nd 3 (by decide))
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb (by omega : 4 < t.metas.length) nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb (by omega : 5 < t.metas.length) nd5
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb (by omega : 6 < t.metas.length) (p.nd 6 (by decide))
  obtain ⟨hLo7, hHi7⟩ := slot_bounds hb (by omega : 7 < t.metas.length) (p.nd 7 (by decide))
  have hD1 := slot_dPtr hb (by omega) nd1
  have hD2 := slot_dPtr hb (by omega) nd2
  have hD4 := slot_dPtr hb (by omega) nd4
  have hD5 := slot_dPtr hb (by omega) nd5
  have hM4 := hM (by omega) (by decide) nd4
  have hM5 := hM (by omega) (by decide) nd5
  have hTokId : accKey z1 (V t c 7) = splTokenProgId ∨ accKey z1 (V t c 7) = splToken2022ProgId := by
    unfold accKey
    rw [m_slot_key hb (by omega) (p.nd 7 (by decide)) (hM (by omega) (by decide) (p.nd 7 (by decide))),
      p.k7, ← inv.custody.targetProgram]
    exact inv.accounting.binding.targetOwner
  have hSrcLenEq := m_slot_len hb (by omega) nd4 hM4
  have hEscLenEq := m_slot_len hb (by omega) nd5 hM5
  have hDistinct : accKey z1 (V t c 4) ≠ accKey z1 (V t c 5) := by
    unfold accKey
    rw [m_slot_key hb (by omega) nd4 hM4, m_slot_key hb (by omega) nd5 hM5, p.k5]
    exact p.k4ne5
  have d45 := disj_nd hb (by omega) (by omega) (by decide) nd4 nd5
  have d12 := disj_k hb (by omega) (by omega) (by decide) nd1 nd2 p.k1 p.k2 p.sz1 p.sz2
  have d14 := disj_k hb (by omega) (by omega) (by decide) nd1 nd4 p.k1 rfl p.sz1 rfl
  have d15 := disj_k hb (by omega) (by omega) (by decide) nd1 nd5 p.k1 rfl p.sz1 rfl
  have d24 := disj_k hb (by omega) (by omega) (by decide) nd2 nd4 p.k2 rfl p.sz2 rfl
  have d25 := disj_k hb (by omega) (by omega) (by decide) nd2 nd5 p.k2 rfl p.sz2 rfl
  have h64_1 := slot_dOff_k (off := EpochOff.totalBids) hb (by omega) p.k1 p.sz1 nd1 (by decide)
  have h112_2 := slot_dOff_k (off := BidOff.amount) hb (by omega) p.k2 p.sz2 nd2 (by decide)
  have hC : (253 : UInt64).toNat = 253 ∧ (112 : UInt64).toNat = 112 ∧ (120 : UInt64).toNat = 120 ∧
      (65 : UInt64).toNat = 65 ∧ (8 : UInt64).toNat = 8 ∧ (165 : UInt64).toNat = 165 ∧ (64 : UInt64).toNat = 64 ∧
      EpochOff.totalBids.toNat = 64 ∧ BidOff.amount.toNat = 112 := by decide
  have h72_4 := addConst (p := V t c 4) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have h72_5 := addConst (p := V t c 5) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have hD64_4 := addConst (p := (V t c 4).dataPtr) (c := 64) (n := 64) rfl (by omega)
  have hD64_5 := addConst (p := (V t c 5).dataPtr) (c := 64) (n := 64) rfl (by omega)
  obtain ⟨amtArg, hTail⟩ := p.tail
  obtain ⟨hSrcOwn, hAuthSrc, hEscWrt, hSrcLen, hEscLen, hEscLt, hTotEq, hAmtEq, hTailMem⟩ :=
    bidCreditTail_default_ok (progId := L.progId) p.z1Room p.z1Hand hTokId hLo7 (by omega) hLo4
      (by omega) hLo5 (by omega) hLo6 (by omega) hLo3 (by omega) hDistinct
      (spDisj hC.1 hC.1 (by omega)) (by omega) (by omega) (spVal rfl (by omega) (by omega))
      (spVal rfl (by omega) (by omega)) (spDisj hC.2.1 hC.2.2.1 (by omega)) (spDisj hC.2.1 hC.2.2.2.2.1 (by omega))
      (spDisj hC.2.2.1 hC.2.2.2.2.1 (by omega))
      (fun x hx hF => by
        unfold inSpanNat at hx
        unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hF
        omega)
      (fun x hx hF => by
        unfold inSpanNat at hx
        unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hF
        omega) hTail
  have hSz4 : (dbData c (t.metas[4]'(by omega)).key).size = 165 := hSrcLenEq ▸ hSrcLen ▸ rfl
  have hSz5 : (dbData c L.targetEscrowKey).size = 165 := (p.k5 ▸ hEscLenEq) ▸ hEscLen ▸ rfl
  have h64_5 := slot_dOff_k (off := 64) hb (by omega) p.k5 hSz5 nd5 (by decide)
  have h64_4 := slot_dOff_k (off := 64) hb (by omega) (k := (t.metas[4]'(by omega)).key) rfl hSz4 nd4 (by decide)
  have hSrcOwnDb : dbOwner c (t.metas[4]'(by omega)).key = splTokenProgId :=
    (m_slot_own hb (by omega) nd4 hM4).symm.trans hSrcOwn
  have hSrcNeQuote : (t.metas[4]'(by omega)).key ≠ L.quoteVaultKey := by
    apply srcNeQuote inv us p.sig3
    rcases hAuthSrc with hOw | hDel
    · left
      change readPubkey z1 ((V t c 4).dataPtr + 32) = accKey z1 (V t c 3) at hOw
      rw [← m_slot_pk (off := 32) hb (by omega) nd4 (fitSz hSz4 (by decide)) (by decide) hM4, hOw]
      exact m_slot_key hb (by omega) (p.nd 3 (by decide)) (hM (by omega) (by decide) (p.nd 3 (by decide)))
    · exact Or.inr ((m_slot_u32 (off := 72) hb (by omega) nd4 (fitSz hSz4 (by decide)) hM4).symm.trans hDel)
  have hLoc : Local t c u (edits L c 2 e r) := local_of_allowed hb fun x hx => by
    have hxLo := allow_lo hx
    have hNotRc : ¬ inSpan (V t c 2).dataPtr 120 x := fun hin =>
      have := inSp hin
      allow_u (by omega) nd2 p.k2 p.sz2 hx (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
    refine (hTailMem x hxLo ?_ ?_ fun hin => hNotRc (by
      have := inSp hin
      unfold inSpan
      omega)).trans (p.z1Mem x hxLo hNotRc)
    · rintro (hS | hD | hLS | hLD)
      all_goals have := inSp (by assumption)
      · exact allow_u (by omega) nd4 rfl hSz4 hx (by omega) (by omega)
          (Or.inl ⟨hSrcOwnDb ▸ inv.accounting.binding.notToken.symm, hSrcNeQuote, p.k4ne5⟩)
      · exact allow_u (by omega) nd5 p.k5 hSz5 hx (by omega) (by omega)
          (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩)))
      · exact allow_lam (by omega) nd4 hx (by omega) (by omega)
      · exact allow_lam (by omega) nd5 hx (by omega) (by omega)
    · intro hin
      have := inSp hin
      exact allow_u (by omega) nd1 p.k1 p.sz1 hx (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩)))))
  have w5 := writable_of_priv hb (by omega) p.k5 nd5 p.z1Priv hEscWrt
  have hFr : Frame c d (edits L c 2 e r) := eq ▸ liftFrame hLoc
  have hSz1U := (hLoc e (V t c 1) ⟨1, (by omega), p.k1, nd1, rfl⟩ p.w1).2.1
  have hSz2U := (hLoc r (V t c 2) ⟨2, (by omega), p.k2, nd2, rfl⟩ p.w2).2.1
  have hRcPres : ∀ x : Ptr, (V t c 2).dataPtr.toNat ≤ x.toNat → x.toNat < (V t c 2).dataPtr.toNat + 112 →
      u.mem x = z1.mem x := fun x hx1 hx2 =>
    hTailMem x (by omega) (by
      rintro (hS | hD | hLS | hLD)
      all_goals unfold inSpan at *
      all_goals omega)
      (outSp h64_1 hC.2.2.2.2.1 (by omega) hx1 hx2) (outSp h112_2 hC.2.2.2.2.1 (by omega) hx1 hx2)
  have hO2 (off : UInt64) (h : off.toNat ≤ 120) := slot_dOff_k hb (by omega) p.k2 p.sz2 nd2 h
  have hBO : BidOff.magic.toNat = 0 ∧ BidOff.cfg.toNat = 8 ∧
      BidOff.epochAcc.toNat = 40 ∧ BidOff.epochId.toNat = 104 := by decide
  have hRcBoundD : RewardReceiptBound L d r e (dbWord c e EpochOff.epochId) :=
    have _ := hO2 BidOff.magic (by decide)
    have _ := hO2 BidOff.cfg (by decide)
    have _ := hO2 BidOff.epochAcc (by decide)
    have _ := hO2 BidOff.epochId (by decide)
    ⟨(hFr.owner r).trans p.own2,
     (eq ▸ commit_dbWord (off := BidOff.magic) hb (by omega) p.k2 nd2 p.w2 hSz2U (fitSz p.sz2 (by decide)) ▸
       (readU64_toUInt32 _ _).symm ▸ (u32_eq_of_range (by omega) fun x _ _ => hRcPres x (by omega) (by omega)).trans
       p.z1Mg),
     (eq ▸ commit_dbPubkey (off := BidOff.cfg) hb (by omega) p.k2 nd2 p.w2 hSz2U (fitSz p.sz2 (by decide)) (by decide) ▸
       (pk_eq_of_range (by omega) fun x _ _ => hRcPres x (by omega) (by omega)).trans p.z1Cfg),
     (eq ▸ commit_dbPubkey (off := BidOff.epochAcc) hb (by omega) p.k2 nd2 p.w2 hSz2U (fitSz p.sz2 (by decide))
       (by decide) ▸ (pk_eq_of_range (by omega) fun x _ _ => hRcPres x (by omega) (by omega)).trans p.z1Ep),
     (eq ▸ commit_dbWord (off := BidOff.epochId) hb (by omega) p.k2 nd2 p.w2 hSz2U (fitSz p.sz2 (by decide)) ▸
       (u64_eq_of_range (by omega) fun x _ _ => hRcPres x (by omega) (by omega)).trans p.z1Id)⟩
  have hEscPre : (splBalance z1 (V t c 5)).toNat = bal c L.targetEscrowKey :=
    congrArg UInt64.toNat (p.k5 ▸ m_slot_u64 (off := 64) hb (by omega) nd5 (fitSz (p.k5 ▸ hSz5) (by decide)) hM5)
  have hEpPre : (z1.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat = (E c e).totalBids :=
    congrArg UInt64.toNat (p.k1 ▸ m_slot_u64 (off := EpochOff.totalBids) hb (by omega) nd1
      (fitSz (p.k1 ▸ p.sz1) (by decide)) (hM (by omega) (by decide) nd1))
  have hEscPost := eq ▸ commit_bal hb hLoc (by omega) p.k5 nd5 w5 hSz5
  have hEpPost : (E d e).totalBids = (u.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat :=
    eq ▸ congrArg UInt64.toNat (commit_dbWord hb (by omega) p.k1 nd1 p.w1 hSz1U (fitSz p.sz1 (by decide)))
  have hRcPost : amt d r = (u.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat :=
    eq ▸ congrArg UInt64.toNat (commit_dbWord hb (by omega) p.k2 nd2 p.w2 hSz2U (fitSz p.sz2 (by decide)))
  have hSpl64 : (SPL_TOKEN_AMOUNT_OFF : UInt64) = 64 := rfl
  unfold splBalance at hEscLt hTotEq hAmtEq hEscPre
  rw [hSpl64] at hEscLt hTotEq hAmtEq hEscPre
  exact ⟨hFr, p.preRc, hRcBoundD, (u.readU64 ((V t c 5).dataPtr + 64)).toNat -
      (z1.readU64 ((V t c 5).dataPtr + 64)).toNat, by omega, (by
        rw [hEscPost, ← hEscPre]
        omega), by rw [hEpPost, hTotEq, hEpPre], by rw [hRcPost, hAmtEq, p.z1Amt]⟩
theorem op2 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 2) (act : L.activeEpoch? = some e) (ep : AtKey t 1 e) (rc : AtKey t 2 r) :
    CompleteRewardDbInv a (L.bid r) d := by
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask2_and_obs2 h ep rc ok eq
  exact AbstractRewardStep.preserves_inv h.1 (.op2 e r act fr obs)
end Percolator.Verify.AbstractRewardDbOp2
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp2."
