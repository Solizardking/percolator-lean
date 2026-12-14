import Percolator.Verify.TypedSameSlotPoolVaultWdBook

/-!
Pre-CPI withdrawal-rights accounting, pool-ownership preservation, and
slot-length readbacks for `PercolatorVault` Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdRights

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultWdBook

private abbrev pre_u64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11}
    (nd : ∀ i, b.nonDup i = true) (i : Fin 11) (off : UInt64)
    (hfit : off.toNat + 8 ≤ (b.acct i).data.size) :=
  slot_pre_readU64 b (nd i) (s := b.sPre) rfl off hfit

private abbrev pre_u32 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11}
    (nd : ∀ i, b.nonDup i = true) (i : Fin 11) (off : UInt64)
    (hfit : off.toNat + 4 ≤ (b.acct i).data.size) :=
  slot_pre_readU32 b (nd i) (s := b.sPre) rfl off hfit

private abbrev pre_pk {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11}
    (nd : ∀ i, b.nonDup i = true) (i : Fin 11) (off : UInt64)
    (hfit : off.toNat + 32 ≤ (b.acct i).data.size) :=
  slot_pre_readPubkey b (nd i) (s := b.sPre) rfl off hfit

theorem wd_staged_rights {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (st : WdStaged p c metas signers ix hCpi a payout mk nm u t b) :
    ∀ r, rights p (commitTx c metas signers u) r +
      (if b.key 0 = p.key ∧ b.key 2 = p.owner ∧ b.key 1 = r then
        (byteArrayReadU64 ix 1).toNat else 0) ≤ rights p c r := by
  let mid := commitTx c metas signers u
  have hFacts := withdraw_pre_cpi_facts b st.nd st.frame
  have hKeyNe : b.key 1 ≠ b.key 0 := by
    intro eq
    have h0 : (c.acctOrEmpty (b.key 0)).data.size = 304 := st.poolSz
    have h1 : (c.acctOrEmpty (b.key 1)).data.size = 152 := st.recSz
    rw [eq] at h1
    omega
  intro r
  by_cases hr0 : r = b.key 0
  · subst r
    have hfalse : ¬(b.key 0 = p.key ∧ b.key 2 = p.owner ∧ b.key 1 = b.key 0) :=
      fun h => hKeyNe h.2.2
    simp only [hfalse, ↓reduceIte, Nat.add_zero]
    have rb0 := TxCommitFrame.readback_of_fields st.poolWr (hFacts.1 0).1 (hFacts.1 0).2
    have hsz0 : (mid.acctOrEmpty (b.key 0)).data.size = 304 := by
      rw [rb0.data_eq, readByteArray_size]
      exact st.poolSz
    have hCond0 : (liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0) &&
        (byteArrayReadPubkey (mid.acctOrEmpty (b.key 0)).data PvRecOff.owner.toNat == p.owner)) =
        false := by
      have hL0 : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0) = false := by
        unfold liveReceiptB
        cases hm : mid.accts (b.key 0) with
        | none => rfl
        | some am =>
            have hd : (mid.acctOrEmpty (b.key 0)).data = am.data := by
              simp only [Chain.acctOrEmpty, hm]
            rw [hd] at hsz0
            simp only [vaultReceiptLayout, hsz0]
            have hne : (304 == PvRecOff.size.toNat) = false := by decide
            simp only [hne, Bool.and_false, Bool.false_and]
      simp only [hL0, Bool.false_and]
    rw [vault_rights_zero_of_cond_false hk hCond0]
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
      have hRec0OfClosed (hMag : u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED) :
          receipt p mid (b.key 1) = ⟨0, 0, 0, 0⟩ := by
        have hMagM : byteArrayReadU32 (mid.acctOrEmpty (b.key 1)).data 0 = MAGIC_CLOSED :=
          (hPost32 PvRecOff.magic (by decide)).trans hMag
        have hFalse : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) = false := by
          unfold liveReceiptB
          cases hm : mid.accts (b.key 1) with
          | none => rfl
          | some am =>
              have hd : (mid.acctOrEmpty (b.key 1)).data = am.data := by
                simp only [Chain.acctOrEmpty, hm]
              rw [hd] at hMagM
              simp only [vaultReceiptLayout, hMagM, show (MAGIC_CLOSED == MAGIC_PVREC) = false from rfl,
                Bool.and_false, Bool.false_and]
        unfold receipt
        simp only [hk, hFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hMatch : b.key 0 = p.key ∧ b.key 2 = p.owner
      · simp only [hMatch.1, hMatch.2, and_self, ↓reduceIte]
        have hPresC : ∃ old, c.accts (b.key 1) = some old := by
          cases hc : c.accts (b.key 1) with
          | some old => exact ⟨old, rfl⟩
          | none =>
              have h0 : (c.acctOrEmpty (b.key 1)).data.size = 0 := by
                simp only [Chain.acctOrEmpty, hc]
                rfl
              have h152 : (c.acctOrEmpty (b.key 1)).data.size = 152 := st.recSz
              omega
        obtain ⟨old, hold⟩ := hPresC
        have hDataC : (c.acctOrEmpty (b.key 1)).data = old.data := by
          simp only [Chain.acctOrEmpty, hold]
        have hCondC : (liveReceiptB vaultReceiptLayout p.program p.key c (b.key 1) &&
            (byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
            true := by
          have hMagC : byteArrayReadU32 old.data 0 = MAGIC_PVREC := by
            rw [← hDataC]
            exact (pre_u32 st.nd 1 PvRecOff.magic (by rw [st.recSz]
                                                      decide)).symm.trans st.oldMag
          have hVC : byteArrayReadPubkey old.data PvRecOff.vault.toNat = p.key := by
            rw [← hDataC]
            exact (pre_pk st.nd 1 PvRecOff.vault (by rw [st.recSz]
                                                     decide)).symm.trans (st.oldVault.trans hMatch.1)
          have hOC : byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat =
              p.owner :=
            (pre_pk st.nd 1 PvRecOff.owner (by rw [st.recSz]
                                               decide)).symm.trans (st.oldOwner.trans hMatch.2)
          have hOwnC : old.owner = p.program := by
            have := st.recOwn
            change (c.acctOrEmpty (b.key 1)).owner = p.program at this
            simpa only [Chain.acctOrEmpty, hold] using this
          have hSzC : old.data.size = 152 := by
            have := st.recSz
            change (c.acctOrEmpty (b.key 1)).data.size = 152 at this
            simpa only [Chain.acctOrEmpty, hold] using this
          simp only [liveReceiptB, hold, vaultReceiptLayout, hOwnC, hSzC, hMagC, hVC, hOC,
            beq_self_eq_true, Bool.and_true]
          decide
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
          rw [← pre_u64 st.nd 1 PvRecOff.shares (by rw [st.recSz]
                                                    decide),
              ← pre_u64 st.nd 1 PvRecOff.pendingWithdrawShares (by rw [st.recSz]
                                                                   decide),
              ← pre_u64 st.nd 1 PvRecOff.lastDepositSlot (by rw [st.recSz]
                                                             decide),
              ← pre_u64 st.nd 1 PvRecOff.withdrawUnlockSlot (by rw [st.recSz]
                                                                decide), Fin.val_one]
        have hTimC : timing p c =
            ⟨(b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat,
             (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat⟩ := by
          unfold timing
          simp only [hk, ← hMatch.1]
          change Timing.mk (byteArrayReadU64 (b.acct 0).data PvOff.lockupSlots.toNat).toNat
            (byteArrayReadU64 (b.acct 0).data PvOff.withdrawDelaySlots.toNat).toNat = _
          rw [← pre_u64 st.nd 0 PvOff.lockupSlots (by rw [st.poolSz]
                                                      decide),
              ← pre_u64 st.nd 0 PvOff.withdrawDelaySlots (by rw [st.poolSz]
                                                             decide), Fin.val_zero]
        have hMidBounds : (receipt p mid (b.key 1)).shares ≤
              (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat -
                (byteArrayReadU64 ix 1).toNat ∧
            (receipt p mid (b.key 1)).pending ≤
              (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat -
                (byteArrayReadU64 ix 1).toNat := by
          by_cases hEq : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = byteArrayReadU64 ix 1
          · rw [hRec0OfClosed (st.closed hEq)]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · obtain ⟨hs, hp, _, _, _⟩ := st.partialEff hEq
            unfold receipt
            simp only [hk]
            split
            · dsimp only
              rw [hPost64 PvRecOff.shares (by decide),
                hPost64 PvRecOff.pendingWithdrawShares (by decide), Fin.val_one, hs, hp]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        unfold rights
        rw [st.tim]
        change eligible (timing p c) c.slot.toNat (receipt p mid (b.key 1)) +
          (byteArrayReadU64 ix 1).toNat ≤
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
      · rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hMatch), Nat.add_zero]
        have hRecZero : receipt p mid (b.key 1) = ⟨0, 0, 0, 0⟩ := by
          by_cases hEq : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = byteArrayReadU64 ix 1
          · exact hRec0OfClosed (st.closed hEq)
          · obtain ⟨_, _, _, hv, ho⟩ := st.partialEff hEq
            have hVM : byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.vault.toNat =
                b.key 0 := (hPostPk PvRecOff.vault (by decide)).trans hv
            have hOM : byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat =
                b.key 2 := (hPostPk PvRecOff.owner (by decide)).trans ho
            unfold receipt
            simp only [hk]
            by_cases hcond : (liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) &&
                (byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat ==
                  p.owner)) = true
            · exfalso
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨hlm, hom⟩ := hcond
              unfold liveReceiptB at hlm
              cases hm : mid.accts (b.key 1) with
              | none =>
                  simp only [hm] at hlm
                  cases hlm
              | some am =>
                  have hd : (mid.acctOrEmpty (b.key 1)).data = am.data := by
                    simp only [Chain.acctOrEmpty, hm]
                  simp only [hm, vaultReceiptLayout, Bool.and_eq_true, beq_iff_eq] at hlm
                  rw [hd] at hVM
                  exact hMatch ⟨hVM.symm.trans hlm.2, hOM.symm.trans hom⟩
            · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        unfold rights
        rw [hRecZero]
        have hE0 : eligible (timing p mid) mid.slot.toNat ⟨0, 0, 0, 0⟩ = 0 := by
          unfold eligible
          split
          · rfl
          · split
            · split
              · rfl
              · rfl
            · rfl
        rw [hE0]
        exact Nat.zero_le _
    · have hFalseIf : ¬(b.key 0 = p.key ∧ b.key 2 = p.owner ∧ b.key 1 = r) :=
        fun h => hr1 h.2.2.symm
      simp only [hFalseIf, ↓reduceIte, Nat.add_zero]
      unfold rights
      rw [st.tim, receipt_eq_of_frame hFacts.2 (fun hc => hc.elim hr0 hr1)]
      exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolVaultWdRights

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdRights."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdRights.wd_staged_rights
