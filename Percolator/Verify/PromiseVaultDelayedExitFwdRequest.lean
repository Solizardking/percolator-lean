import Percolator.Verify.PromiseVaultDelayedExitFwdPfl

/-!
# PercolatorVault exit queue, forward (#200 G3): `RequestWithdrawVault`

`vault_request_withdraw_exists`: compiled `PercolatorVault.dispatch` commits the owner's request as an `ExitStep`,
over any chain with a flat vault portfolio (`FlatNav`).
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault

variable {P : AgavePolicy} {pid vault receipt owner pfl perc : Pubkey} {c : Chain} {ix : ByteArray}
  (S : LocalTxSetup c (M5 vault receipt owner pfl perc) [owner] ix pid)

/-- **`RequestWithdrawVault` exists**: for the receipt owner with `0 < burn ≤ shares ≤ totalShares`, no pending request
    and a flat portfolio, compiled `dispatch` commits. The receipt queues `burn` (offset 88) with unlock slot
    `c.slot + withdrawDelaySlots` (offset 96) and request slot `c.slot` (offset 112), and the vault's pending total
    (offset 296) grows by `burn`. -/
theorem vault_request_withdraw_exists (signed : P.Signed [owner])
    (R : Receipt pid vault receipt owner c) (N : FlatNav vault pfl perc c) (tag : byteArrayRead ix 0 = 5)
    (len : 9 ≤ ix.size) (pos : 0 < byteArrayReadU64 ix 1)
    (le : byteArrayReadU64 ix 1 ≤ u64 (c.acctOrEmpty receipt) 72)
    (tot : u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152)
    (dead : DEAD_PV_SHARES ≤ u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1)
    (idle : u64 (c.acctOrEmpty receipt) 88 = 0)
    (due : c.slot.toNat + (u64 (c.acctOrEmpty vault) 264).toNat < 2 ^ 64)
    (fitPend : (u64 (c.acctOrEmpty vault) 296).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      Kept pid vault receipt owner c (commitTx c (M5 vault receipt owner pfl perc) [owner] t) ∧
      u64 ((commitTx c (M5 vault receipt owner pfl perc) [owner] t).acctOrEmpty receipt) 88 = byteArrayReadU64 ix 1 ∧
      u64 ((commitTx c (M5 vault receipt owner pfl perc) [owner] t).acctOrEmpty receipt) 112 = c.slot ∧
      u64 ((commitTx c (M5 vault receipt owner pfl perc) [owner] t).acctOrEmpty receipt) 96 =
        c.slot + u64 (c.acctOrEmpty vault) 264 ∧
      u64 ((commitTx c (M5 vault receipt owner pfl perc) [owner] t).acctOrEmpty vault) 296 =
        u64 (c.acctOrEmpty vault) 296 + byteArrayReadU64 ix 1 := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have fo := S.facts 2 slot!
  have fp := S.facts 3 slot!
  have fq := S.facts 4 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  obtain ⟨t, p, ⟨q₁, q₀, q₂, q₃⟩, k⟩ := commit (P := P) (Q := fun t =>
      t.readU64 ((rd S) + 88) = byteArrayReadU64 ix 1 ∧ t.readU64 ((rd S) + 112) = c.slot ∧
      t.readU64 ((rd S) + 96) = c.slot + u64 (c.acctOrEmpty vault) 264 ∧
      t.readU64 ((vd S) + 296) = u64 (c.acctOrEmpty vault) 296 + byteArrayReadU64 ix 1)
      S signed R ((dispatch_sel S (Nat.lt_of_lt_of_le (by decide) len)).2.1 tag) (by
    obtain ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, cross, pad⟩ :=
      entry S R
    have hp := TxForward.fwd_parseIxOnly S.slots
    have c1 : Cur S S.slots.sPre 0 1 := TxForward.fwd_nextCursor S.slots (i := 0) slot!
    have c2 : Cur S S.slots.sPre 1 2 := TxForward.fwd_nextCursor S.slots (i := 1) slot!
    have c3 : Cur S S.slots.sPre 2 3 := TxForward.fwd_nextCursor S.slots (i := 2) slot!
    have c4 : Cur S S.slots.sPre 3 4 := TxForward.fwd_nextCursor S.slots (i := 3) slot!
    have g0 : (decide (UInt64.ofNat (M5 vault receipt owner pfl perc).length ≥ 5) &&
        decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true :=
      Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len))⟩
    have m0 : (S.slots.sPre.readU8 (S.slots.slotPtr 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fv.marker
    have m1 : (S.slots.sPre.readU8 (S.slots.slotPtr 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fr.marker
    have m2 : (S.slots.sPre.readU8 (S.slots.slotPtr 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fo.marker
    have m3 : (S.slots.sPre.readU8 (S.slots.slotPtr 3) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fp.marker
    have m4 : (S.slots.sPre.readU8 (S.slots.slotPtr 4) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fq.marker
    have pkey : decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 4)) =
        readPubkey S.slots.sPre ((vd S) + PvOff.percProg)) = true :=
      decide_eq_true (fq.key.trans ((fv.readPubkey 8 (vfit _ (by decide))).trans N.percKey).symm)
    have xw : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1 := S.ixWord 1 len
    have ra : S.slots.sPre.readU64 ((rd S) + PvRecOff.shares) = u64 (c.acctOrEmpty receipt) 72 :=
      fr.readU64 PvRecOff.shares (rfit _ (by decide))
    have rb : S.slots.sPre.readU64 ((vd S) + PvOff.totalShares) = u64 (c.acctOrEmpty vault) 152 :=
      fv.readU64 PvOff.totalShares (vfit _ (by decide))
    have rpend : S.slots.sPre.readU64 ((vd S) + PvOff.totalPendingShares) = u64 (c.acctOrEmpty vault) 296 :=
      fv.readU64 PvOff.totalPendingShares (vfit _ (by decide))
    have hle : (byteArrayReadU64 ix 1).toNat ≤ (u64 (c.acctOrEmpty vault) 152).toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)
    have hd : S.slots.sPre.readU64 ((vd S) + PvOff.totalShares) ≠ 0 := by
      rw [rb]
      intro h
      rw [h] at hle
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) hle)
    have hq : floorMulDiv (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)).toNat
        (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat
        (S.slots.sPre.readU64 ((vd S) + PvOff.totalShares)).toNat < 2 ^ 64 := by
      rw [xw, rb]
      exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hle)) (UInt64.toNat_lt _)
    have guard : (decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) > 0) &&
        decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) ≤
          S.slots.sPre.readU64 ((rd S) + PvRecOff.shares)) &&
        decide (S.slots.sPre.readU64 ((rd S) + PvRecOff.shares) ≤ S.slots.sPre.readU64 ((vd S) + PvOff.totalShares)) &&
        decide (S.slots.sPre.readU64 ((vd S) + PvOff.totalShares) -
          S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) ≥ DEAD_PV_SHARES)) = true := by
      rw [xw, ra, rb]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
    have noPend : (S.slots.sPre.readU64 ((rd S) + PvRecOff.pendingWithdrawShares) == 0) = true :=
      beq_iff_eq.mpr ((fr.readU64 PvRecOff.pendingWithdrawShares (rfit _ (by decide))).trans idle)
    have hslot : S.slots.sPre.slot = c.slot := rfl
    have rdl : S.slots.sPre.readU64 ((vd S) + PvOff.withdrawDelaySlots) = u64 (c.acctOrEmpty vault) 264 :=
      fv.readU64 PvOff.withdrawDelaySlots (vfit _ (by decide))
    have nmk : ¬ (UInt64.ofNat (M5 vault receipt owner pfl perc).length - 5 > 0) := by
      change ¬ (UInt64.ofNat 5 - 5 > 0)
      decide
    have pfl5 := fun (t : SvmState) (acc : MemStackOr S.slots.sPre t (fun _ => False)) =>
      pflAt S R N (ip := 3) (iq := 4) slot! slot! rfl rfl (by decide) (by decide) (by decide) (by decide) acc
        (fun _ h => h.elim)
    have vk := fun (t : SvmState) (acc : MemStackOr S.slots.sPre t (fun _ => False)) =>
      (acc.readPubkey_outside vSpan (off := PvOff.vaultPortfolio) (by decide) (fun _ _ h => h)).trans
        ((fv.readPubkey 72 (vfit _ (by decide))).trans N.pflKey)
    have room64 : StackRoom S.slots.sPre 128 := S.room (by decide)
    unfold M5 Cur at *
    unfold handleRequestWithdrawVault PercolatorVault.requireNonDup checkPvVault
    generalize TxSlotBundle.sPre S.slots = sPre at *
    generalize TxBuilderAuto.ixSlice S.slots = ixs at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    svm_fwd_step
    svm_fwd_step using [c1]
    svm_fwd_step using [c2]
    svm_fwd_step using [c3]
    svm_fwd_step using [c4]
    iterate 28 svm_fwd_step
    svm_fwd_step using [fwd_pvClock]
    rename_i now w _ _ hnow hsp hmem
    have dueW : now.toNat + (w.readU64 ((vd S) + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64 := by
      rw [hnow, hmem.readU64_outside vSpan (by decide) (fun _ _ h => h), hslot, rdl]
      exact due
    show TxForward.TxExecution _ _ _ _
    iterate 2 svm_fwd_step
    rw [ite_eq_right nmk]
    svm_fwd_step
    refine fwd_ctx room64 hsp fun _ s5 fS room5 _ => ?_
    have acc5 := hmem.trans_same fS
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_nav S N (pfl5 _ acc5) (vk _ acc5)]
    simp only [ite_bind]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_payout]
    rename_i payout m _ _ _ _ _ fM
    have accM := acc5.trans_same fM
    have vwM : (m.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true := by
      rw [accM.readU8_outside (hdrSpan fv) (off := ABI.accIsWritableOffset) (by decide) (fun h => h)]
      exact vW
    have addM : (m.readU64 ((vd S) + PvOff.totalPendingShares)).toNat + (sPre.readU64 (ixs.ptr + 1)).toNat <
        2 ^ 64 := by
      rw [accM.readU64_outside vSpan (by decide) (fun _ _ h => h), rpend, xw]
      exact fitPend
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    wstep f1 e1 s1
    svm_fwd_step using [fwd_accrue rSpan]
    rename_i _ _ _ _ f2
    wstep f4 e4 s4
    wstep f5 e5 s5
    wstep f6 e6 s6
    have last := TxForward.fwd_storeU64 (rd S) PvRecOff.exitCapPayout payout s6
      (rSpan.field_noWrap (off := PvRecOff.exitCapPayout) (w := 8) (by decide)).2.1
    obtain ⟨F, r88, r112, r96⟩ := queue_frame rSpan f4 f5 f6 last.mem
    have F1t := (f2.weaken fun _ => span_mono rSpan (by decide) (by decide) (by decide)).trans_same F
    exact ⟨(), _, last.weaken (pad _ (by decide)),
      ((accM.weaken (w2 := exitWrites (rd S) (vd S)) fun _ h => h.elim).trans_same
        (f1.weaken fun _ h => .inr h)).trans_same (F1t.weaken fun _ h => .inl h),
      (r88.trans e4.1).trans xw, (r112.trans e5.1).trans (hnow.trans hslot), (r96.trans e6.1).trans (by
        rw [hnow, hmem.readU64_outside vSpan (by decide) (fun _ _ h => h), hslot, rdl]),
      (F1t.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide)
        fun x hv hr => cross 88 64 296 8 (by decide) (by decide) x hr hv).trans (e1.1.trans (by
          rw [accM.readU64_outside vSpan (by decide) (fun _ _ h => h), rpend, xw]))⟩)
  exact ⟨t, p, k, (p.readU64 ⟨1, slot!⟩ receipt 88 (rfit _ (by decide))).trans q₁,
    (p.readU64 ⟨1, slot!⟩ receipt 112 (rfit _ (by decide))).trans q₀,
    (p.readU64 ⟨1, slot!⟩ receipt 96 (rfit _ (by decide))).trans q₂,
    (p.readU64 ⟨0, slot!⟩ vault 296 (vfit _ (by decide))).trans q₃⟩

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."
