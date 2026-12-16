import Percolator.Verify.AbstractSameSlotPoolVaultWdBook

/-!
Pre-CPI withdrawal-rights accounting, pool-ownership preservation, and
slot-length readbacks for `PercolatorVault` Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWdRights

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolTypes Percolator.Verify.AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultWdBook

private theorem live_iff {p : Pool} {c : Chain} {r : Pubkey} :
    liveReceiptB vaultReceiptLayout p.program p.key c r = true ↔
      (c.acctOrEmpty r).owner = p.program ∧ (c.acctOrEmpty r).data.size = PvRecOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty r).data 0 = MAGIC_PVREC ∧
      byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.vault.toNat = p.key := by
  rw [liveReceiptB_iff]
  unfold isLiveReceiptFor Chain.acctOrEmpty
  cases c.accts r with
  | none => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => absurd h.2.1 (by decide : (0 : Nat) ≠ 152)⟩
  | some a => exact ⟨fun ⟨_, h, k⟩ => Option.some.inj h ▸ k, fun k => ⟨a, rfl, k⟩⟩

theorem wd_staged_rights {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {burn payout mk nm : UInt64}
    {u t : SvmState} {b : TxSlotBundle c metas signers ix p.program 11} {minLen : Nat}
    (hk : p.kind = .vault) (st : WdStaged p c metas signers ix hCpi a burn payout mk nm u t b minLen) :
    ∀ r, rights p (commitTx c metas signers u) r +
      (if b.key 0 = p.key ∧ b.key 2 = p.owner ∧ b.key 1 = r then
        burn.toNat else 0) ≤ rights p c r := by
  let mid := commitTx c metas signers u
  have hFacts := withdraw_pre_cpi_facts b st.nd st.frame
  intro r
  by_cases hr0 : r = b.key 0
  · subst r
    have rb0 := TxCommitFrame.readback_of_fields st.poolWr (hFacts.1 0).1 (hFacts.1 0).2
    have hsz0 : (mid.acctOrEmpty (b.key 0)).data.size = 304 := by
      rw [rb0.data_eq, readByteArray_size]
      exact st.poolSz
    have hKeyNe : b.key 1 ≠ b.key 0 := by
      intro eq
      have h0 : (c.acctOrEmpty (b.key 0)).data.size = 304 := st.poolSz
      have h1 : (c.acctOrEmpty (b.key 1)).data.size = 152 := st.recSz
      rw [eq] at h1
      omega
    rw [ite_eq_right_iff.mpr fun h => absurd h.2.2 hKeyNe, vault_rights_zero_of_not_live hk
      (Bool.eq_false_iff.mpr fun hl => absurd (hsz0.symm.trans (live_iff.mp hl).2.1) (by decide))]
    exact Nat.zero_le _
  · by_cases hr1 : r = b.key 1
    · subst r
      have rb1 := TxCommitFrame.readback_of_fields st.recWr (hFacts.1 1).1 (hFacts.1 1).2
      have hPost64 (off : UInt64) (hf : off.toNat + 8 ≤ 152) :=
        slot_post_readU64 b (st.nd 1) rb1 (fun _ _ => rfl) off (st.recSz.symm ▸ hf)
      have hPost32 (off : UInt64) (hf : off.toNat + 4 ≤ 152) :=
        slot_post_readU32 b (st.nd 1) rb1 (fun _ _ => rfl) off (st.recSz.symm ▸ hf)
      have hPostPk (off : UInt64) (hf : off.toNat + 32 ≤ 152) :=
        slot_post_readPubkey b (st.nd 1) rb1 (fun _ _ => rfl) off (st.recSz.symm ▸ hf)
      have hPre64 (off : UInt64) (hf : off.toNat + 8 ≤ 152) :=
        slot_pre_readU64 b (st.nd 1) (s := b.sPre) rfl off (st.recSz.symm ▸ hf)
      have hPrePk (off : UInt64) (hf : off.toNat + 32 ≤ 152) :=
        slot_pre_readPubkey b (st.nd 1) (s := b.sPre) rfl off (st.recSz.symm ▸ hf)
      have hDead (hMag : u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED) :
          liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) ≠ true := fun hl =>
        absurd ((live_iff.mp hl).2.2.1.symm.trans ((hPost32 PvRecOff.magic (by decide)).trans hMag)) (by decide)
      by_cases hMatch : b.key 0 = p.key ∧ b.key 2 = p.owner
      · simp only [hMatch.1, hMatch.2, and_self, ↓reduceIte]
        have hCondC : (liveReceiptB vaultReceiptLayout p.program p.key c (b.key 1) &&
            (byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
            true := by
          rw [live_iff.mpr ⟨st.recOwn, st.recSz,
            (slot_pre_readU32 b (st.nd 1) (s := b.sPre) rfl PvRecOff.magic
              (st.recSz.symm ▸ (by decide))).symm.trans st.oldMag,
            (hPrePk PvRecOff.vault (by decide)).symm.trans (st.oldVault.trans hMatch.1)⟩, Bool.true_and,
            beq_iff_eq]
          exact (hPrePk PvRecOff.owner (by decide)).symm.trans (st.oldOwner.trans hMatch.2)
        have hRecC : receipt p c (b.key 1) =
            ⟨(b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat,
             (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat,
             (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat,
             (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat⟩ := by
          unfold receipt
          simp only [hk, hCondC, ↓reduceIte]
          change (⟨(byteArrayReadU64 (b.acct 1).data PvRecOff.shares.toNat).toNat,
            (byteArrayReadU64 (b.acct 1).data PvRecOff.pendingWithdrawShares.toNat).toNat,
            (byteArrayReadU64 (b.acct 1).data PvRecOff.lastDepositSlot.toNat).toNat,
            (byteArrayReadU64 (b.acct 1).data PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ : ReceiptClock) = _
          rw [← hPre64 PvRecOff.shares (by decide),
              ← hPre64 PvRecOff.pendingWithdrawShares (by decide),
              ← hPre64 PvRecOff.lastDepositSlot (by decide),
              ← hPre64 PvRecOff.withdrawUnlockSlot (by decide), Fin.val_one]
        have hTimC : timing p c =
            ⟨(b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat,
             (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat⟩ := by
          unfold timing
          simp only [hk, ← hMatch.1]
          change Timing.mk (byteArrayReadU64 (b.acct 0).data PvOff.lockupSlots.toNat).toNat
            (byteArrayReadU64 (b.acct 0).data PvOff.withdrawDelaySlots.toNat).toNat = _
          have hV64 (off : UInt64) (hf : off.toNat + 8 ≤ 304) :=
            slot_pre_readU64 b (st.nd 0) (s := b.sPre) rfl off (st.poolSz.symm ▸ hf)
          rw [← hV64 PvOff.lockupSlots (by decide),
              ← hV64 PvOff.withdrawDelaySlots (by decide), Fin.val_zero]
        have hMidBounds : (receipt p mid (b.key 1)).shares ≤
              (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat -
                burn.toNat ∧
            (receipt p mid (b.key 1)).pending ≤
              (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat -
                burn.toNat := by
          unfold receipt
          simp only [hk]
          split
          · rename_i hcond
            by_cases hEq : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = burn
            · exact absurd (Bool.and_eq_true_iff.mp hcond).1 (hDead (st.closed hEq))
            · obtain ⟨hs, hp, _, _, _⟩ := st.partialEff hEq
              dsimp only
              rw [hPost64 PvRecOff.shares (by decide),
                hPost64 PvRecOff.pendingWithdrawShares (by decide), Fin.val_one, hs, hp]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        unfold rights
        rw [st.tim]
        change eligible (timing p c) c.slot.toNat (receipt p mid (b.key 1)) +
          burn.toNat ≤
          eligible (timing p c) c.slot.toNat (receipt p c (b.key 1))
        apply eligible_after_withdraw
        · intro _
          rw [hRecC, hTimC]
          exact st.lockOk
        · intro hpos
          rw [hTimC] at hpos
          obtain ⟨hle, hunl⟩ := st.delayOk hpos
          rw [hRecC]
          exact ⟨UInt64.le_iff_toNat_le.mp hle, UInt64.le_iff_toNat_le.mp hunl, hMidBounds.2⟩
        · intro _
          rw [hRecC]
          exact ⟨UInt64.le_iff_toNat_le.mp st.covered, hMidBounds.1⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hMatch), Nat.add_zero,
          vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr fun hcond => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            by_cases hEq : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = burn
            · exact hDead (st.closed hEq) hcond.1
            · obtain ⟨_, _, _, hv, ho⟩ := st.partialEff hEq
              exact hMatch ⟨((hPostPk PvRecOff.vault (by decide)).trans hv).symm.trans
                (live_iff.mp hcond.1).2.2.2, ((hPostPk PvRecOff.owner (by decide)).trans ho).symm.trans hcond.2⟩)]
        exact Nat.zero_le _
    · have hFalseIf : ¬(b.key 0 = p.key ∧ b.key 2 = p.owner ∧ b.key 1 = r) :=
        fun h => hr1 h.2.2.symm
      simp only [hFalseIf, ↓reduceIte, Nat.add_zero]
      unfold rights
      rw [st.tim, receipt_eq_of_frame hFacts.2 (fun hc => hc.elim hr0 hr1)]
      exact Nat.le_refl _

end Percolator.Verify.AbstractSameSlotPoolVaultWdRights

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWdRights."
