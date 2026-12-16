import Percolator.Verify.AbstractRewardDbPres4
import Percolator.Verify.AbstractRewardDbOp4Pre
/-! Execution inversion, persistent readback, and `CompleteRewardDbInv` preservation for `op4` (`handleClaimQuote`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp4
open LeanSVM Input Verify MathSpecs CPI Percolator RewardModule AbstractRewardAccountDb
open AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardDbWorld AbstractRewardDbPres4 AbstractRewardDbLocal AbstractRewardDbSlots
open AbstractRewardDbCpiInv AbstractRewardDbOp4Close AbstractRewardDbOp4Pre
theorem mask4_and_obs4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) : Frame c d (edits L c 4 e r) ∧ D4 L c d e r := by
  have ⟨inv, _, _, hb, _⟩ := h
  obtain ⟨z0, pay, pr⟩ := op4_pre h sp ep rc ok
  have hl := pr.hl
  have nd0 := pr.nd 0 (by decide)
  have nd1 := pr.nd 1 (by decide)
  have nd2 := pr.nd 2 (by decide)
  have nd3 := pr.nd 3 (by decide)
  obtain ⟨_, hHi0⟩ := slot_bounds hb (by omega : 0 < t.metas.length) nd0
  obtain ⟨_, hHi1⟩ := slot_bounds hb (by omega : 1 < t.metas.length) nd1
  obtain ⟨_, hHi2⟩ := slot_bounds hb (by omega : 2 < t.metas.length) nd2
  obtain ⟨_, hHi3⟩ := slot_bounds hb (by omega : 3 < t.metas.length) nd3
  have hD0 := slot_dPtr hb (by omega : 0 < t.metas.length) nd0
  have hD1 := slot_dPtr hb (by omega : 1 < t.metas.length) nd1
  have hD2 := slot_dPtr hb (by omega : 2 < t.metas.length) nd2
  have d01 := disj_k hb (by omega) (by omega) (by decide) nd0 nd1 pr.k0 pr.k1 pr.sz0 pr.sz1
  have d02 := disj_k hb (by omega) (by omega) (by decide) nd0 nd2 pr.k0 pr.k2 pr.sz0 pr.sz2
  have d03 := disj_k hb (by omega) (by omega) (by decide) nd0 nd3 pr.k0 rfl pr.sz0 rfl
  have d12 := disj_k hb (by omega) (by omega) (by decide) nd1 nd2 pr.k1 pr.k2 pr.sz1 pr.sz2
  have d13 := disj_k hb (by omega) (by omega) (by decide) nd1 nd3 pr.k1 rfl pr.sz1 rfl
  have d23 := disj_k hb (by omega) (by omega) (by decide) nd2 nd3 pr.k2 rfl pr.sz2 rfl
  have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (208 : UInt64).toNat = 208 ∧
      (120 : UInt64).toNat = 120 ∧ (88 : UInt64).toNat = 88 ∧ (16 : UInt64).toNat = 16 ∧
      (8 : UInt64).toNat = 8 ∧ (96 : UInt64).toNat = 96 ∧ (368 : UInt64).toNat = 368 := by decide
  rw [pr.k0, pr.sz0] at hHi0
  rw [pr.k1, pr.sz1] at hHi1
  rw [pr.k2, pr.sz2] at hHi2
  obtain ⟨z1, hPayEnd, hZ1Sp, hZ1Hd, hZ1Pr, hZ1Mem, hZ1Mg, hZ1Cb, hZ1Cq, hZ1Pend, hZ1Roll⟩ :=
    closeThen_spec (cfg := V t c 0) (ep := V t c 1) (rc := V t c 2) (bd := V t c 3) (by omega) (by omega)
      (by omega) (by omega) hD2 (spDisj hC.1 hC.2.1 (by omega)) (spDisj hC.1 hC.2.2.1 (by omega))
      (spDisj hC.1 hC.2.2.2.2.1 (by omega)) (spDisj hC.2.1 hC.2.2.1 (by omega))
      (spDisj hC.2.1 hC.2.2.2.2.1 (by omega)) (spDisj hC.2.2.1 hC.2.2.2.2.1 (by omega)) pr.tail
  have hRc72 := addConst (p := V t c 2) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have hBd72 := addConst (p := V t c 3) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have hEp96 := slot_dOff_k (off := 96) hb (by omega) pr.k1 pr.sz1 nd1 (by decide)
  have hC368 := slot_dOff_k (off := 368) hb (by omega) pr.k0 pr.sz0 nd0 (by decide)
  have hCloseAllow (W : Mask) (hW0 : ∀ i, 368 ≤ i → i < 384 → W L.cfgKey i)
      (hW1 : ∀ i, 96 ≤ i → i < 112 → W e i) (hW2 : ∀ i, i < 120 → W r i)
      (x : Ptr) (hx : ¬ AllowedByte t c W x) : z1.mem x = (t.serialize L c).mem x :=
    (hZ1Mem x (by
      rintro (hR | hLR | hLB | hE | hC)
      all_goals have := inSp (by assumption)
      · exact allow_u (by omega) nd2 pr.k2 pr.sz2 hx (by omega) (by omega) (hW2 _ (by omega))
      · exact allow_lam (by omega) nd2 hx (by omega) (by omega)
      · exact allow_lam (by omega) nd3 hx (by omega) (by omega)
      · exact allow_u (by omega) nd1 pr.k1 pr.sz1 hx (by omega) (by omega) (hW1 _ (by omega) (by omega))
      · exact allow_u (by omega) nd0 pr.k0 pr.sz0 hx (by omega) (by omega) (hW0 _ (by omega) (by omega)))).trans
      (pr.z0Mem x (allow_lo hx))
  have hZ0Ep (off : UInt64) (hf : off.toNat + 8 ≤ 112) : z0.readU64 ((V t c 1).dataPtr + off) = dbWord c e off :=
    pr.k1 ▸ z_slot_u64 hb (by omega) nd1 (pr.k1 ▸ pr.sz1 ▸ hf) pr.z0Mem
  have hZ0Cfg (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
      z0.readU64 ((V t c 0).dataPtr + off) = dbWord c L.cfgKey off :=
    pr.k0 ▸ z_slot_u64 hb (by omega) nd0 (pr.k0 ▸ pr.sz0 ▸ hf) pr.z0Mem
  have hZ1Other (j : Nat) (hj : j < t.metas.length) (h4 : 4 ≤ j) (ndj : Nd c t j hj) : SlotMem L c t z1 j hj :=
    let ⟨_, _⟩ := slot_bounds hb hj ndj
    have _ := disj_k hb hj (by omega : 0 < t.metas.length) (by omega) ndj nd0 rfl pr.k0 rfl pr.sz0
    have _ := disj_k hb hj (by omega : 1 < t.metas.length) (by omega) ndj nd1 rfl pr.k1 rfl pr.sz1
    have _ := disj_k hb hj (by omega : 2 < t.metas.length) (by omega) ndj nd2 rfl pr.k2 rfl pr.sz2
    have _ := disj_k hb hj (by omega : 3 < t.metas.length) (by omega) ndj nd3 rfl rfl rfl rfl
    fun x hx1 hx2 => (hZ1Mem x (by
      rintro (hR | hLR | hLB | hE | hC)
      all_goals have := inSp (by assumption)
      all_goals omega)).trans (pr.z0Mem x (by omega))
  have hRowMem : (e, p ++ r :: q) ∈ L.settledEpochs := sp ▸ List.mem_append_right _ (List.mem_cons_self ..)
  have hOwnE := (inv.epochs.settled _ hRowMem).1
  have hOwnR : dbOwner c r = L.progId :=
    ((inv.receipts.settled _ hRowMem).2 r).mp (List.mem_append_right _ (List.mem_cons_self ..)) |>.1
  have hFinish (hLoc : Local t c u (edits L c 4 e r))
      (hUCore : ∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x ∨
        inSpan (V t c 2).dataPtr 120 x) → u.mem x = z1.mem x)
      (hQvEq : bal d L.quoteVaultKey + pay.toNat = bal c L.quoteVaultKey)
      (hEscMono : bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey) : Frame c d (edits L c 4 e r) ∧ D4 L c d e r := by
    have hFr : Frame c d (edits L c 4 e r) := eq ▸ liftFrame hLoc
    have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, (by omega), pr.k0, nd0, rfl⟩ pr.w0).2.1
    have hSz1U := (hLoc e (V t c 1) ⟨1, (by omega), pr.k1, nd1, rfl⟩ pr.w1).2.1
    have hSz2U := (hLoc r (V t c 2) ⟨2, (by omega), pr.k2, nd2, rfl⟩ pr.w2).2.1
    have hUEp (off : UInt64) (hf : off.toNat + 8 ≤ 112) :
        u.readU64 ((V t c 1).dataPtr + off) = z1.readU64 ((V t c 1).dataPtr + off) :=
      have _ := slot_dOff_k (off := off) hb (by omega) pr.k1 pr.sz1 nd1 (by omega)
      u64_eq_of_range (by omega) fun x _ _ => hUCore x (Or.inr (Or.inl (by
        unfold inSpan
        omega)))
    have hUCfg (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
        u.readU64 ((V t c 0).dataPtr + off) = z1.readU64 ((V t c 0).dataPtr + off) :=
      have _ := slot_dOff_k (off := off) hb (by omega) pr.k0 pr.sz0 nd0 (by omega)
      u64_eq_of_range (by omega) fun x _ _ => hUCore x (Or.inl (by
        unfold inSpan
        omega))
    rw [hZ0Ep EpochOff.claimedBids (by decide)] at hZ1Cb
    rw [hZ0Ep EpochOff.claimedBids (by decide), hZ0Ep EpochOff.claimedQuote (by decide),
      hZ0Ep EpochOff.quotePaid (by decide), pr.payEq] at hZ1Cq
    rw [hZ0Ep EpochOff.claimedBids (by decide), hZ0Cfg RewOff.pendingClaims (by decide),
      hZ0Ep EpochOff.claimedQuote (by decide), hZ0Ep EpochOff.quotePaid (by decide), pr.payEq] at hZ1Pend
    rw [hZ0Ep EpochOff.claimedBids (by decide), hZ0Cfg RewOff.rolloverQuote (by decide),
      hZ0Ep EpochOff.claimedQuote (by decide), hZ0Ep EpochOff.quotePaid (by decide), pr.payEq] at hZ1Roll
    exact ⟨hFr, (by
      unfold magic
      rw [eq, commit_dbWord (off := 0) hb (by omega) pr.k2 nd2 pr.w2 hSz2U (fitSz pr.sz2 (by decide)),
        readU64_toUInt32, UInt64.add_zero]
      exact (u32_eq_of_range (by omega) fun x h1 h2 => hUCore x (Or.inr (Or.inr ⟨h1, by omega⟩))).trans
        (by simpa only [BidOff.magic, UInt64.add_zero] using hZ1Mg)),
      (congrArg UInt64.toNat (eq ▸ commit_dbWord hb (by omega) pr.k1 nd1 pr.w1 hSz1U
        (fitSz pr.sz1 (by decide)))).trans ((congrArg UInt64.toNat (hUEp _ (by decide))).trans hZ1Cb),
      (congrArg UInt64.toNat (eq ▸ commit_dbWord hb (by omega) pr.k1 nd1 pr.w1 hSz1U
        (fitSz pr.sz1 (by decide)))).trans ((congrArg UInt64.toNat (hUEp _ (by decide))).trans hZ1Cq),
      (by
        rw [P, N, eq, commit_dbWord hb (by omega) pr.k0 nd0 pr.w0 hSz0U (fitSz pr.sz0 (by decide)),
          hUCfg RewOff.pendingClaims (by decide)]
        exact hZ1Pend),
      (congrArg UInt64.toNat (eq ▸ commit_dbWord hb (by omega) pr.k0 nd0 pr.w0 hSz0U
        (fitSz pr.sz0 (by decide)))).trans ((congrArg UInt64.toNat (hUCfg _ (by decide))).trans hZ1Roll),
      pr.payEq ▸ hQvEq, hEscMono⟩
  rcases paySplit hPayEnd with ⟨hPay0, hUMem⟩ | ⟨_, _, hXfer, hUMem⟩
  · have hFrNoV : Frame c d (fun k i => edits L c 4 e r k i ∧ k ≠ L.quoteVaultKey ∧ k ≠ L.targetEscrowKey) :=
      eq ▸ liftFrame (local_of_allowed hb fun x hx => (congrFun hUMem x).trans (hCloseAllow _
        (fun i h1 h2 => ⟨w4_cfg L c e r i h1 h2, inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner⟩)
        (fun i h1 h2 => ⟨w4_ep L c e r i h1 h2, inv.accounting.binding.not_vault hOwnE⟩)
        (fun i hi => ⟨w4_rc L c e r i hi, inv.accounting.binding.not_vault hOwnR⟩) x hx))
    apply hFinish (local_of_allowed hb fun x hx =>
        (congrFun hUMem x).trans (hCloseAllow _ (w4_cfg L c e r) (w4_ep L c e r) (w4_rc L c e r) x hx))
      (fun x _ => congrFun hUMem x)
    · simp [bal, N, dbWord, hFrNoV.same fun _ hW => hW.2.1 rfl, hPay0]
    · exact Nat.le_of_eq (congrArg (fun x => (byteArrayReadU64 x 64).toNat)
        (hFrNoV.same fun _ hW => hW.2.2 rfl)).symm
  · obtain ⟨hLoc, hUCore, hQvEq, hEscMono⟩ :=
      op4_xfer_branch inv hb pr eq hOwnE hOwnR hZ1Sp hZ1Hd hZ1Pr hZ1Other hCloseAllow hXfer hUMem
    exact hFinish hLoc hUCore hQvEq hEscMono
theorem op4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    {b f : Rows} {p q : List Pubkey} (h : Run a L c d t 4) (sp : Split L e r b f p q)
    (ep : AtKey t 1 e) (rc : AtKey t 2 r) : CompleteRewardDbInv a (cut L e b f p q) d := by
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask4_and_obs4 h sp ep rc ok eq
  exact AbstractRewardStep.preserves_inv h.1 (.op4 e r b f p q sp fr obs)
end Percolator.Verify.AbstractRewardDbOp4
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp4."
