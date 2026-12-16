import Percolator.Verify.AbstractRewardDbPres4
import Percolator.Verify.AbstractRewardDbOp3Cpi
/-! Execution inversion, persistent readback, and `CompleteRewardDbInv` preservation for `op3` (`handleSettleEpoch`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp3
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardSettleAndTrace AbstractRewardTraceInv AbstractRewardDbWorld AbstractRewardDbPres4
open AbstractRewardDbLocal AbstractRewardDbSlots AbstractRewardDbCpiInv AbstractRewardDbOp3Tail AbstractRewardDbOp3Cpi
theorem op3_mid {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (ep : AtKey t 1 e) (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z1 qp, Op3Mid L c t e u z1 qp := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z, p⟩ := op3_pre h ep ok
  have hl := p.hl
  have nd1 := p.nd 1 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd5 := p.nd 5 (by decide)
  have hZ1W (off : UInt64) (hf : off.toNat + 8 ≤ 112) : z.readU64 ((V t c 1).dataPtr + off) = dbWord c e off :=
    p.k1 ▸ z_slot_u64 hb (by omega) nd1 (p.k1 ▸ p.sz1 ▸ hf) p.zMem
  have hQPot := hZ1W EpochOff.quotePot (by decide)
  have hVirt := hZ1W EpochOff.virtBids (by decide)
  have hTot := hZ1W EpochOff.totalBids (by decide)
  have hEpId := hZ1W EpochOff.epochId (by decide)
  have hmid := p.mid
  unfold settleMid at hmid
  svm_symexec hmid 12
  rcases (do_ite_ok_iff ..).mp hmid with ⟨_, hmid⟩ | ⟨hNotPos, hmid⟩
  · svm_symexec hmid 1
    obtain ⟨qp, z0, hMd, hmid⟩ := SymExec.step_bind hmid
    have hDenNat : (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) +
        z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids)).toNat = (E c e).totalBids + (E c e).virtBids :=
      (u64_add_toNat_noWrap hadd).trans (by rw [hTot, hVirt]
                                            rfl)
    obtain ⟨hDenPos, hQpNat, hZ0Room, hZ0Hand, hZ0Priv, hZ0Mem⟩ :=
      mulDiv64_acc_ok (need := 457) p.zRoom p.zHand p.zPriv p.zMem hMd
    have hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := by
      unfold epochQuotePaidNat batchPayoutNat
      rw [hDenNat] at hQpNat hDenPos
      rw [hQPot, hTot] at hQpNat
      rw [ite_eq_right (by omega)]
      exact hQpNat
    have hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId := by
      unfold accKey
      rw [z_slot_key hb (by omega) nd5 hZ0Mem, p.k5, ← inv.custody.targetProgram]
      exact inv.accounting.binding.targetOwner
    have hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0 := by
      have hSz3 : 108 < (dbData c L.targetEscrowKey).size := by
        have hI := inv.custody.targetInitialized
        unfold dbByte byteArrayRead at hI
        split at hI
        · assumption
        · exact absurd hI (by decide)
      have h72c : (72 : UInt64).toNat = 72 := rfl
      rw [← p.k3] at hSz3
      have hLo3 := (slot_bounds hb (by omega : 3 < t.metas.length) nd3).1
      exact (p.k3 ▸ m_slot_u32 (off := 72) hb (by omega) nd3 (by omega) fun x hx _ => hZ0Mem x (by omega)).trans
        inv.custody.targetDelegate
    dsimp only at hmid
    rcases (do_ite_ok_iff ..).mp hmid with ⟨_, hmid⟩ | ⟨_, hmid⟩
    · obtain ⟨_, z1, hCpi, hTail⟩ := SymExec.step_bind hmid
      exact ⟨z1, qp, op3_burn_branch inv hb p hQpEq (hZ0Room.mono (by decide)) hZ0Hand hZ0Mem hTpId
        hEscNoDel hCpi (hEpId ▸ hQPot ▸ hTot ▸ hVirt ▸ hTail)⟩
    · obtain ⟨_, z1, hCpi, hTail⟩ := SymExec.step_bind (show ((do
          SolanaM.require (UInt64.ofNat t.metas.length >= 7) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor (V t c 5)
          RewardModule.requireNonDup burnSinkTok
          SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok)
            ((V t c 0).dataPtr + RewOff.burnSinkTok)) RErr.sinkMismatch
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (V t c 3)) (AccountView.keyPtr burnSinkTok)))
            PErr.aliasedAccounts
          let tDec ← loadU8 (V t c 0).dataPtr RewOff.targetDecimals
          CPI.tokenTransferCheckedSigned (V t c 5) (V t c 3) (V t c 4) burnSinkTok (V t c 2)
            (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)) tDec TAG_REW_AUTH (V t c 0).keyPtr
            (z.readU8 ((V t c 0).dataPtr + RewOff.pdaBump))) >>= fun _ =>
          settleTail2 (V t c 0) (V t c 1) (z.readU64 ((V t c 1).dataPtr + EpochOff.epochId))
            (z.readU64 ((V t c 1).dataPtr + EpochOff.quotePot)) (z.readU64 ((V t c 1).dataPtr + EpochOff.totalBids))
            (z.readU64 ((V t c 1).dataPtr + EpochOff.virtBids)) qp) z0 = .ok () u from by
        unfold settleTail2
        simpa only [bind_assoc] using hmid)
      exact ⟨z1, qp, op3_sink_branch inv hb p hQpEq hZ0Room hZ0Hand hZ0Priv hZ0Mem hTpId hEscNoDel (hTot ▸ hCpi)
        (hEpId ▸ hQPot ▸ hTot ▸ hVirt ▸ hTail)⟩
  · have hTot0 : (E c e).totalBids = 0 := by
      change (dbWord c e EpochOff.totalBids).toNat = 0
      rw [← hTot, UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNotPos))
        (Nat.zero_le _))]
      rfl
    have hQp0 : (0 : UInt64).toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := by
      unfold epochQuotePaidNat batchPayoutNat
      rw [hTot0]
      split
      · rfl
      · simp
    refine ⟨z, 0, hl, p.k0, p.k1, p.nd 0 (by decide), nd1, p.w0, p.w1, p.sz0, p.sz1, hQp0,
      Nat.le_trans (by decide) p.zRoom.1, p.zRoom.2, fun x hx => p.zMem x (allow_lo hx), fun x hx => by
        have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 := by decide
        have := slot_dPtr hb (by omega : 0 < t.metas.length) (p.nd 0 (by decide))
        have := slot_dPtr hb (by omega : 1 < t.metas.length) nd1
        have := (slot_bounds hb (by omega : 0 < t.metas.length) (p.nd 0 (by decide))).1
        have := (slot_bounds hb (by omega : 1 < t.metas.length) nd1).1
        rcases hx with hC | hE
        all_goals have := inSp (by assumption)
        all_goals exact p.zMem x (by omega),
      Or.inl (fun x hx => p.zMem x (allow_lo hx)), hEpId ▸ hQPot ▸ hTot ▸ hVirt ▸ hmid⟩
theorem mask3_and_obs3 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (act : L.activeEpoch? = some e) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) : Frame c d (edits L c 3 e e) ∧ D3 L c d e := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z1, qp, m⟩ := op3_mid h ep ok
  have hl := m.hl
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb (by omega : 0 < t.metas.length) m.nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb (by omega : 1 < t.metas.length) m.nd1
  have hD0 := slot_dPtr hb (by omega : 0 < t.metas.length) m.nd0
  have hD1 := slot_dPtr hb (by omega : 1 < t.metas.length) m.nd1
  have d01 := disj_nd hb (by omega : 0 < t.metas.length) (by omega : 1 < t.metas.length) (by decide) m.nd0 m.nd1
  have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (8 : UInt64).toNat = 8 ∧
      (56 : UInt64).toNat = 56 ∧ (64 : UInt64).toNat = 64 ∧ (344 : UInt64).toNat = 344 ∧
      EpochOff.settled.toNat = 4 ∧ EpochOff.quotePaid.toNat = 72 := by decide
  rw [m.k0, m.sz0, m.k1, m.sz1] at d01
  rw [m.k0, m.sz0] at hHi0
  rw [m.k1, m.sz1] at hHi1
  obtain ⟨_, hSett1, hQpU, hAct0, hRollU, hPendU, hTailMem⟩ :=
    settleTail2_spec m.spLo m.spHi (by omega) (spVal rfl (by omega) (by omega))
      (spVal rfl (by omega) (by omega)) (spDisj hC.1 hC.2.1 (by omega)) m.tail
  have hEp4 := slot_dOff_k (off := EpochOff.settled) hb (by omega) m.k1 m.sz1 m.nd1 (by decide)
  have hEp72 := slot_dOff_k (off := EpochOff.quotePaid) hb (by omega) m.k1 m.sz1 m.nd1 (by decide)
  have hC344 := slot_dOff_k (off := 344) hb (by omega) m.k0 m.sz0 m.nd0 (by decide)
  have hTailStep (W : Mask) (hW0 : ∀ i, 344 ≤ i → i < 400 → W L.cfgKey i)
      (hW1 : W e 4 ∧ ∀ i, 72 ≤ i → i < 80 → W e i)
      (hZ1 : ∀ x : Ptr, ¬ AllowedByte t c W x → z1.mem x = (t.serialize L c).mem x) : Local t c u W := by
    apply local_of_allowed hb
    intro x hx
    refine (hTailMem x (allow_lo hx) ?_ ?_ ?_).trans (hZ1 x hx)
    · intro hEq
      have := congrArg UInt64.toNat hEq
      exact allow_u (by omega) m.nd1 m.k1 m.sz1 hx (by omega) (by omega)
        ((show x.toNat - ((V t c 1).toNat + 88) = 4 from by omega) ▸ hW1.1)
    · intro hin
      have := inSp hin
      exact allow_u (by omega) m.nd1 m.k1 m.sz1 hx (by omega) (by omega) (hW1.2 _ (by omega) (by omega))
    · intro hin
      have := inSp hin
      exact allow_u (by omega) m.nd0 m.k0 m.sz0 hx (by omega) (by omega) (hW0 _ (by omega) (by omega))
  have hLoc : Local t c u (edits L c 3 e e) := hTailStep (edits L c 3 e e)
    (fun i h1 _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, h1⟩)⟩))))
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩)))),
     fun i h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
       Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩))⟩))))⟩ m.allow
  have hFr : Frame c d (edits L c 3 e e) := eq ▸ liftFrame hLoc
  have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, (by omega), m.k0, m.nd0, rfl⟩ m.w0).2.1
  have hSz1U := (hLoc e (V t c 1) ⟨1, (by omega), m.k1, m.nd1, rfl⟩ m.w1).2.1
  have hZ1Cfg (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
      z1.readU64 ((V t c 0).dataPtr + off) = dbWord c L.cfgKey off :=
    have hO := slot_dOff_k (off := off) hb (by omega) m.k0 m.sz0 m.nd0 (by omega)
    (u64_eq_of_range (by omega) fun x _ _ => m.cfgEp x (Or.inl (by
        unfold inSpan
        omega))).trans
      (m.k0 ▸ slot_readU64 hb (by omega) m.nd0 (fitSz (m.k0 ▸ m.sz0) (by omega)))
  have hRollPre := hZ1Cfg RewOff.rolloverQuote (by decide)
  have hPendPre := hZ1Cfg RewOff.pendingClaims (by decide)
  have hQMono : bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey := by
    rcases m.qMono with hNoQ | ⟨j6, nd6, k6, w6, sz6, hLe6⟩
    · have hENeQ := (inv.accounting.binding.not_vault (inv.epochs.active e act).1).1
      have hFrNoQ : Frame c d (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) := eq ▸ liftFrame (hTailStep _
        (fun i h1 _ => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, h1⟩)⟩))),
          (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).1⟩)
        ⟨⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩)))), hENeQ⟩,
         fun i h1 h2 => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
           Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩))⟩)))), hENeQ⟩⟩ hNoQ)
      unfold bal N dbWord
      rw [hFrNoQ.same fun _ hW => hW.2 rfl]
      exact Nat.le_refl _
    · obtain ⟨_, hHi6⟩ := slot_bounds hb j6 nd6
      have h64_6 := slot_dOff_k (off := 64) hb j6 k6 sz6 nd6 (by decide)
      have d06 := disj_nd hb (by omega : 0 < t.metas.length) j6 (by decide) m.nd0 nd6
      have d16 := disj_nd hb (by omega : 1 < t.metas.length) j6 (by decide) m.nd1 nd6
      rw [m.k0, m.sz0, k6, sz6] at d06
      rw [m.k1, m.sz1, k6, sz6] at d16
      have hEq6 : u.readU64 ((V t c 6).dataPtr + 64) = z1.readU64 ((V t c 6).dataPtr + 64) :=
        u64_eq_of_range (by omega) fun x h1 h2 => hTailMem x (by omega)
          (fun hEq => by have := congrArg UInt64.toNat hEq
                         omega)
          (outSp hEp72 hC.2.2.1 (by omega) h1 h2) (outSp hC344 hC.2.2.2.1 (by omega) h1 h2)
      rw [eq, commit_bal hb hLoc j6 k6 nd6 w6 sz6, congrArg UInt64.toNat hEq6]
      exact hLe6
  refine ⟨hFr, (eq ▸ commit_dbByte (by omega) m.k1 m.nd1 m.w1 hSz1U (fitSz m.sz1 (by decide))).trans hSett1,
    (congrArg UInt64.toNat (eq ▸ commit_dbWord hb (by omega) m.k1 m.nd1 m.w1 hSz1U
      (fitSz m.sz1 (by decide)))).trans ((congrArg UInt64.toNat hQpU).trans m.qpEq),
    (congrArg UInt64.toNat (eq ▸ commit_dbWord hb (by omega) m.k0 m.nd0 m.w0 hSz0U
      (fitSz m.sz0 (by decide)))).trans (congrArg UInt64.toNat hAct0), ?_, ?_, hQMono⟩
  · unfold R N
    rw [eq, commit_dbWord hb (by omega) m.k0 m.nd0 m.w0 hSz0U (fitSz m.sz0 (by decide)), hRollU, hRollPre, m.qpEq]
    rfl
  · unfold P N
    rw [eq, commit_dbWord hb (by omega) m.k0 m.nd0 m.w0 hSz0U (fitSz m.sz0 (by decide)), hPendU, hPendPre, m.qpEq]
theorem op3 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 3) (act : L.activeEpoch? = some e) (ep : AtKey t 1 e) :
    CompleteRewardDbInv a (L.settle e) d := by
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask3_and_obs3 h act ep ok eq
  exact AbstractRewardStep.preserves_inv h.1 (.op3 e act fr obs)
end Percolator.Verify.AbstractRewardDbOp3
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp3."
