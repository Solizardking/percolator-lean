import Percolator.Verify.PromiseVaultDelayedExitFwdWithdrawPre

/-!
# PercolatorVault exit queue, forward (#200 G3): zero-payout `WithdrawVault`

`vault_withdraw_after_delay_exists`: once the unlock slot has passed, the owner's `WithdrawVault` of exactly the
queued shares commits as an `ExitStep` of compiled `dispatch`, on a flat portfolio, when the pro-rata payout
`floor(burn * (capital + totalLockedMm) / totalShares)` is zero and the burn is partial (`burn < shares`).
A positive payout needs the Core CPI, which `ExitStep`'s `defaultCpiHandler` rejects. A full burn moves lamports,
outside the data-only commit footprint.
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault

variable {P : AgavePolicy} {pid vault receipt owner destTok dex pfl auth mint dexVault tokProg perc : Pubkey}
  {c : Chain} {ix : ByteArray}
  (S : LocalTxSetup c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner] ix pid)

local notation "fd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 5)

/-- **`WithdrawVault` after the delay exists** (zero payout `dust`, partial burn `part`). The queued shares are
    burned from the receipt and the vault's supply, and the request is cleared. -/
theorem vault_withdraw_after_delay_exists (signed : P.Signed [owner])
    (R : Receipt pid vault receipt owner c) (N : FlatNav vault pfl perc c)
    (dexKey : pk (c.acctOrEmpty vault) 40 = dex) (tok : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId)
    (tag : byteArrayRead ix 0 = 3) (len : 9 ≤ ix.size) (pos : 0 < byteArrayReadU64 ix 1)
    (part : byteArrayReadU64 ix 1 < u64 (c.acctOrEmpty receipt) 72)
    (tot : u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152)
    (dead : DEAD_PV_SHARES ≤ u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1)
    (queued : u64 (c.acctOrEmpty receipt) 88 = byteArrayReadU64 ix 1)
    (pend : u64 (c.acctOrEmpty receipt) 88 ≤ u64 (c.acctOrEmpty vault) 296)
    (lock : (u64 (c.acctOrEmpty receipt) 80).toNat + (u64 (c.acctOrEmpty vault) 136).toNat ≤ c.slot.toNat)
    (delay : 0 < u64 (c.acctOrEmpty vault) 264) (due : u64 (c.acctOrEmpty receipt) 96 ≤ c.slot)
    (dust : (byteArrayReadU64 ix 1).toNat * (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat /
      (u64 (c.acctOrEmpty vault) 152).toNat = 0) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      u64 ((commitTx c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner]
        t).acctOrEmpty receipt) 88 = 0 ∧
      u64 ((commitTx c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner]
        t).acctOrEmpty receipt) 72 = u64 (c.acctOrEmpty receipt) 72 - byteArrayReadU64 ix 1 ∧
      u64 ((commitTx c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner]
        t).acctOrEmpty vault) 152 = u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1 := by
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  obtain ⟨t, p, q₁, q₂, q₃⟩ := commitStep (P := P) (Q := fun t => t.readU64 ((rd S) + 88) = 0 ∧
      t.readU64 ((rd S) + 72) = u64 (c.acctOrEmpty receipt) 72 - byteArrayReadU64 ix 1 ∧
      t.readU64 ((vd S) + 152) = u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1)
      S signed ((dispatch_sel S (Nat.lt_of_lt_of_le (by decide) len)).1 tag) (by
    obtain ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, cross, -⟩ :=
      entry S R
    obtain ⟨hp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, oW, al,
      percK, dexK, tokOk⟩ := wdEntry S R N dexKey tok len
    obtain ⟨hslot, ixSpan, ixFit, xw, r80, r88, v136, v296, pflF, addL, subP, v72, r72, v152, n11, roomB, v264, r96,
      r120, dpos, nf, remNe, posD, leD, bz, capQ, nGe, hd, hq, ixOut, guard⟩ :=
      wdReads S R N len pos part tot dead queued pend lock delay dust
    unfold M11 Cur at *
    unfold handleWithdrawVault PercolatorVault.requireNonDup checkPvVault pvDepositMktCount pvQueuedPayout
      pvExitCapLimit pvApplyWithdrawReceipt pvCommitExitQueue pvRequireExitGate
    generalize TxSlotBundle.sPre S.slots = sPre at *
    generalize TxBuilderAuto.ixSlice S.slots = ixs at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    svm_fwd_step
    svm_fwd_step using [c1]
    svm_fwd_step using [c2]
    svm_fwd_step using [c3]
    svm_fwd_step using [c4]
    svm_fwd_step using [c5]
    svm_fwd_step using [c6]
    svm_fwd_step using [c7]
    svm_fwd_step using [c8]
    svm_fwd_step using [c9]
    svm_fwd_step using [c10]
    iterate 26 svm_fwd_step
    svm_fwd_step using [tokOk]
    iterate 10 svm_fwd_step
    svm_fwd_step using [fwd_pvClock]
    rename_i now w _ _ hnow hsp hmem
    have eR80 := (hmem.readU64_outside rSpan (off := PvRecOff.lastDepositSlot) (by decide) (fun _ _ h => h)).trans r80
    have eV136 := (hmem.readU64_outside vSpan (off := PvOff.lockupSlots) (by decide) (fun _ _ h => h)).trans v136
    have eR88 := (hmem.readU64_outside rSpan (off := PvRecOff.pendingWithdrawShares) (by decide)
      (fun _ _ h => h)).trans r88
    have eV296 := (hmem.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide) (fun _ _ h => h)).trans v296
    have eIx := (hmem.readU64_outside ixSpan (off := 1) ixFit (fun _ _ h => h)).trans xw
    have eIm := (pflF w _ hmem (fun _ h => h.elim)).im
    have geL : decide (now ≥ u64 (c.acctOrEmpty receipt) 80 + u64 (c.acctOrEmpty vault) 136) = true := by
      rw [hnow, hslot]
      exact decide_eq_true (UInt64.le_iff_toNat_le.mpr ((u64_add_toNat_noWrap addL).symm ▸ lock))
    show TxForward.TxExecution _ _ _ _
    iterate 2 svm_fwd_step
    simp only [eR80, eV136]
    iterate 4 svm_fwd_step
    simp only [eIm, eR80, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    iterate 4 svm_fwd_step
    simp only [eIx, eR88, eV296, ite_self]
    svm_fwd_step
    wstep f1 e1 s1
    have Gv1 : MemStackOr sPre s1 (inSpan ((vd S) + PvOff.totalPendingShares) 8) :=
      (hmem.weaken fun _ h => h.elim).trans_same f1
    have hWv : ∀ x, inSpan ((vd S) + PvOff.totalPendingShares) 8 x → dataW (rd S) (vd S) x :=
      fun _ h => .inl (span_mono vSpan (by decide) (by decide) (by decide) h)
    have rdV := fun (t : SvmState) (G : MemStackOr sPre t (inSpan ((vd S) + PvOff.totalPendingShares) 8))
        (off : UInt64) (h : off.toNat + 8 ≤ 296) => G.readU64_outside vSpan (off := off) (Nat.le_trans h (by decide))
      (fun _ hx => span_disj vSpan (.inl h) (Nat.le_trans h (by decide)) (by decide) hx)
    have rdR := fun (t : SvmState) (G : MemStackOr sPre t (inSpan ((vd S) + PvOff.totalPendingShares) 8))
        (off : UInt64) (h : off.toNat + 8 ≤ 152) => G.readU64_outside rSpan (off := off) h
      (fun x hx => cross off 8 296 8 h (by decide) x hx)
    have vk := fun (t : SvmState) (G : MemStackOr sPre t (inSpan ((vd S) + PvOff.totalPendingShares) 8)) =>
      (G.readPubkey_outside vSpan (off := PvOff.vaultPortfolio) (by decide)
        (fun _ hx => span_disj vSpan (.inl (by decide)) (by decide) (by decide) hx)).trans v72
    have A1 := pflF s1 _ Gv1 hWv
    have key1 : decide (readPubkey s1 (AccountView.keyPtr (S.slots.slotPtr 5)) =
        readPubkey s1 ((vd S) + PvOff.vaultPortfolio)) = true := decide_eq_true (A1.pkey.trans (vk s1 Gv1).symm)
    have len1 := A1.len
    have im1 : (s1.readU64 ((fd S) + PflOff.totalIm) == 0) = true := beq_iff_eq.mpr A1.im
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step
    rw [ite_eq_right n11]
    svm_fwd_step
    refine fwd_ctx roomB (e1.2.trans hsp) fun _ s5 fS room5 sp5 => ?_
    have Gv5 := Gv1.trans_same (fS.weaken fun _ h => h.elim)
    have A5 := pflF s5 _ Gv5 hWv
    have eIx5 := (Gv5.readU64_outside ixSpan (off := 1) ixFit
      (fun x hx => ixOut 1 8 PvOff.totalPendingShares 8 x len (by decide) hx)).trans xw
    have eR72 := (rdR s5 Gv5 PvRecOff.shares (by decide)).trans r72
    have eV152 := (rdV s5 Gv5 PvOff.totalShares (by decide)).trans v152
    show TxForward.TxExecution _ _ _ _
    iterate 3 svm_fwd_step
    svm_fwd_step using [fwd_nav S N A5 (vk s5 Gv5)]
    svm_fwd_step using [fwd_spot A5.im]
    iterate 3 svm_fwd_step
    simp only [eIx5, eR72, eV152]
    svm_fwd_step
    simp only [ite_bind]
    svm_fwd_step using [fwd_payout]
    rename_i live m _ _ hv hlo hhi fM
    have live0 : live = 0 := UInt64.toNat_inj.mp (hv.trans dust)
    subst live0
    have Gvm := Gv5.trans_same (fM.weaken fun _ h => h.elim)
    have eV264 := (rdV m Gvm PvOff.withdrawDelaySlots (by decide)).trans v264
    have eR88m := (rdR m Gvm PvRecOff.pendingWithdrawShares (by decide)).trans r88
    have eR96m := (rdR m Gvm PvRecOff.withdrawUnlockSlot (by decide)).trans r96
    have eR120m := (rdR m Gvm PvRecOff.exitCapPayout (by decide)).trans r120
    have dueD : decide (now ≥ u64 (c.acctOrEmpty receipt) 96) = true := by
      rw [hnow, hslot]
      exact decide_eq_true due
    have roomM : StackRoom m 8 := by
      have a := roomB.1
      have b := roomB.2
      rw [sp5] at hlo hhi
      rw [StackRoom]
      omega
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step
    simp only [eV264, ite_eq_left dpos, bind_assoc]
    iterate 2 svm_fwd_step
    simp only [eR88m, eR96m]
    iterate 4 svm_fwd_step
    simp only [eR120m]
    svm_fwd_step
    rename_i capL m2 _ _ _ _ fM2
    simp only [UInt64.zero_le, ↓reduceIte]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step
    svm_fwd_step using [fwd_accrue rSpan]
    rename_i _ _ _ _ fAcc
    wstep fT eT s8
    simp only [ite_eq_right remNe, bind_assoc]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step
    wstep f72 e72 s9
    wstep f128 - s10
    have G10 : MemStackOr sPre s10 (burnW (rd S) (vd S)) :=
      (((((Gvm.weaken fun _ h => .inl (span_mono vSpan (by decide) (by decide) (by decide) h)).trans_same
        (fM2.weaken fun _ h => h.elim)).trans_same
        (fAcc.weaken fun _ h => .inr (.inr h))).trans_same
        (fT.weaken fun _ h => .inl (span_mono vSpan (by decide) (by decide) (by decide) h))).trans_same
        (f72.weaken fun _ h => .inr (.inl h))).trans_same
        ((frame_up rSpan 128 24 _ (by decide) (by decide) (by decide) f128).weaken fun _ h => .inr (.inr h))
    have eR88s := (G10.readU64_outside rSpan (off := PvRecOff.pendingWithdrawShares) (by decide) (fun x hx hw =>
      hw.elim (cross 88 8 0 304 (by decide) (by decide) x hx) (fun h => h.elim
        (span_disj rSpan (.inr (by decide)) (by decide) (by decide) hx)
        (span_disj rSpan (.inl (by decide)) (by decide) (by decide) hx)))).trans r88
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step
    simp only [eR88s, gt_iff_lt, ge_iff_le, pos, UInt64.le_refl, ↓reduceIte, bind_assoc]
    show TxForward.TxExecution _ _ _ _
    wstep f88 e88 s11
    wstep f112 - s12
    wstep f96 - s13
    wstep f120 - s14
    obtain ⟨F11, r88, -⟩ := queue_frame rSpan f88 f112 f96 f120
    have F9 := (frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) f128).trans_same F11
    have F8 := (frame_up rSpan 72 80 _ (by decide) (by decide) (by decide) f72).trans_same
      (F9.weaken fun _ => span_mono rSpan (by decide) (by decide) (by decide))
    have G14 : MemStackOr sPre s14 (dataW (rd S) (vd S)) :=
      (G10.weaken fun _ h => h.elim .inl fun h => .inr (h.elim (span_mono rSpan (by decide) (by decide) (by decide))
        (span_mono rSpan (by decide) (by decide) (by decide)))).trans_same
        (F11.weaken fun _ h => .inr (span_mono rSpan (by decide) (by decide) (by decide) h))
    have A14 := pflF s14 _ G14 (fun _ h => h)
    rw [ite_eq_right (UInt64.lt_irrefl 0)]
    show TxForward.TxExecution _ _ _ _
    iterate 3 svm_fwd_step
    simp only [A14.cap, A14.lock, beq_self_eq_true, Bool.true_or]
    svm_fwd_step
    exact ⟨(), s14, (TxForward.fwd_require true _ s14 rfl).weaken (fun _ h => h.elim),
      r88.trans e88.1,
      (F9.readU64_outside rSpan (off := PvRecOff.shares) (by decide)
        (fun _ hx => span_disj rSpan (.inl (by decide)) (by decide) (by decide) hx)).trans e72.1,
      (F8.readU64_outside vSpan (off := PvOff.totalShares) (by decide)
        (fun x hv hr => cross 72 80 152 8 (by decide) (by decide) x hr hv)).trans eT.1⟩)
  exact ⟨t, p, (p.readU64 ⟨1, slot!⟩ receipt 88 (rfit _ (by decide))).trans q₁,
    (p.readU64 ⟨1, slot!⟩ receipt 72 (rfit _ (by decide))).trans q₂,
    (p.readU64 ⟨0, slot!⟩ vault 152 (vfit _ (by decide))).trans q₃⟩

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."
