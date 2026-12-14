import Percolator.Verify.TypedSameSlotPoolVaultDepBook

/-!
Pre-CPI withdrawal-rights monotonicity (`rights p mid r ≤ rights p c r`) for
`PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepRights

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle
open Percolator.Verify.TypedSameSlotPoolVaultDepBook

theorem dep_staged_rights {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {accs : Ptr} {staged : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 10}
    (hk : p.kind = .vault) (prot : (timing p c).protectedPool)
    (st : DepStaged p c metas signers ix hCpi a accs staged b) :
    ∀ r, rights p (commitTx c metas signers staged) r ≤ rights p c r := by
  let mid := commitTx c metas signers staged
  have hdirty := dep_frame_dirty st.pre.nd st.pre.poolSize st.pre.recSize st.frame
  intro r
  by_cases hr0 : r = b.key 0
  · subst hr0
    have rb0 := (TxCommitFrame.readback_of_header st.pre.wrPool
      (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 0))).1
    have hsz : (mid.acctOrEmpty (b.key 0)).data.size = PvOff.size.toNat := by
      rw [rb0.data_eq, readByteArray_size, st.pre.poolSize]
    have hlive : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0) = false := by
      unfold liveReceiptB
      cases hl : mid.accts (b.key 0) with
      | none => rfl
      | some acct =>
          have ha : acct.data.size = PvOff.size.toNat := by
            have := hsz
            simp only [Chain.acctOrEmpty, hl] at this
            exact this
          have hne : (acct.data.size == vaultReceiptLayout.size) = false := by
            rw [ha]
            decide
          simp only [hne, Bool.and_false, Bool.false_and]
    have hzero : rights p mid (b.key 0) = 0 :=
      vault_rights_zero_of_cond_false hk (by simp only [hlive, Bool.false_and])
    rw [hzero]
    exact Nat.zero_le _
  · by_cases hr1 : r = b.key 1
    · subst hr1
      by_cases hcond : (liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) &&
          (byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
          true
      · have rb1 := (TxCommitFrame.readback_of_header st.pre.wrRec
          (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 1))).1
        have hsz1 : (b.acct 1).data.size = 152 := st.pre.recSize
        have hPost64 (off : UInt64) (hfit : off.toNat + 8 ≤ 152) :=
          slot_post_readU64 b (st.pre.nd 1) rb1 (fun _ _ => rfl) off (by omega)
        have hPre64 (off : UInt64) (hfit : off.toNat + 8 ≤ 152) :
            (serializeTxWithCpi c metas signers ix p.program hCpi).readU64 (b.dataPtr 1 + off) =
              byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data off.toNat :=
          slot_pre_readU64 b (st.pre.nd 1) (s := serializeTxWithCpi c metas signers ix p.program hCpi)
            rfl off (by omega)
        have hRecM : receipt p mid (b.key 1) =
            ⟨(staged.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat,
             (staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat⟩ := by
          unfold receipt
          simp only [hk, hcond, ↓reduceIte]
          rw [hPost64 PvRecOff.shares (by decide),
            hPost64 PvRecOff.pendingWithdrawShares (by decide),
            hPost64 PvRecOff.lastDepositSlot (by decide),
            hPost64 PvRecOff.withdrawUnlockSlot (by decide), Fin.val_one]
        have hLast : (receipt p mid (b.key 1)).last = c.slot.toNat := by
          rw [hRecM]
          exact congrArg UInt64.toNat st.recLast
        unfold rights
        rw [st.tim]
        change eligible (timing p c) c.slot.toNat (receipt p mid (b.key 1)) ≤
          eligible (timing p c) c.slot.toNat (receipt p c (b.key 1))
        by_cases hmag : (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
            (b.dataPtr 1 + PvRecOff.magic) = 0
        · have hPend0 : (receipt p mid (b.key 1)).pending = 0 := by
            rw [hRecM]
            have hp := st.recPend
            simp only [beq_iff_eq.mpr hmag, ↓reduceIte] at hp
            exact congrArg UInt64.toNat hp
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast (Or.inl hPend0)
        · obtain ⟨hm, hv, ho⟩ := st.recExist hmag
          have hPost32 := slot_post_readU32 b (st.pre.nd 1) rb1 (fun _ _ => rfl) PvRecOff.magic
            (by rw [hsz1]
                decide)
          have hPostV := slot_post_readPubkey b (st.pre.nd 1) rb1 (fun _ _ => rfl) PvRecOff.vault
            (by rw [hsz1]
                decide)
          have hPostO := slot_post_readPubkey b (st.pre.nd 1) rb1 (fun _ _ => rfl) PvRecOff.owner
            (by rw [hsz1]
                decide)
          have hPre32 := slot_pre_readU32 b (st.pre.nd 1)
            (s := serializeTxWithCpi c metas signers ix p.program hCpi) rfl PvRecOff.magic
            (by rw [hsz1]
                decide)
          have hPreV := slot_pre_readPubkey b (st.pre.nd 1)
            (s := serializeTxWithCpi c metas signers ix p.program hCpi) rfl PvRecOff.vault
            (by rw [hsz1]
                decide)
          have hPreO := slot_pre_readPubkey b (st.pre.nd 1)
            (s := serializeTxWithCpi c metas signers ix p.program hCpi) rfl PvRecOff.owner
            (by rw [hsz1]
                decide)
          have hCondC : (liveReceiptB vaultReceiptLayout p.program p.key c (b.key 1) &&
              (byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) =
              true := by
            have hpres : ∃ old, c.accts (b.key 1) = some old := by
              cases hc : c.accts (b.key 1) with
              | some old => exact ⟨old, rfl⟩
              | none =>
                  have h0 : (c.acctOrEmpty (b.key 1)).data.size = 0 := by
                    simp only [Chain.acctOrEmpty, hc]
                    rfl
                  have h152 : (c.acctOrEmpty (b.key 1)).data.size = 152 := hsz1
                  omega
            obtain ⟨old, hold⟩ := hpres
            have hdataC : (c.acctOrEmpty (b.key 1)).data = old.data := by
              simp only [Chain.acctOrEmpty, hold]
            have hownC : old.owner = p.program := by
              have := st.pre.recOwned
              change (c.acctOrEmpty (b.key 1)).owner = p.program at this
              simpa only [Chain.acctOrEmpty, hold] using this
            have hszC : old.data.size = 152 := by
              have := st.pre.recSize
              change (c.acctOrEmpty (b.key 1)).data.size = 152 at this
              simpa only [Chain.acctOrEmpty, hold] using this
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hlm, hom⟩ := hcond
            unfold liveReceiptB at hlm
            cases hmAc : mid.accts (b.key 1) with
            | none =>
                simp only [hmAc] at hlm
                cases hlm
            | some am =>
                have hdataM : (mid.acctOrEmpty (b.key 1)).data = am.data := by
                  simp only [Chain.acctOrEmpty, hmAc]
                simp only [hmAc, Bool.and_eq_true, beq_iff_eq] at hlm
                simp only [beq_iff_eq] at hom
                have hmagEq : byteArrayReadU32 old.data 0 = MAGIC_PVREC := by
                  change byteArrayReadU32 old.data PvRecOff.magic.toNat = MAGIC_PVREC
                  rw [← hdataC]
                  change byteArrayReadU32 (b.acct 1).data PvRecOff.magic.toNat = MAGIC_PVREC
                  rw [← hPre32, Fin.val_one, ← hm, ← Fin.val_one (n := 10)]
                  exact hPost32.symm.trans (hdataM.symm ▸ hlm.1.2)
                have hvEq : byteArrayReadPubkey old.data 8 = p.key := by
                  change byteArrayReadPubkey old.data PvRecOff.vault.toNat = p.key
                  rw [← hdataC]
                  change byteArrayReadPubkey (b.acct 1).data PvRecOff.vault.toNat = p.key
                  rw [← hPreV, Fin.val_one, ← hv, ← Fin.val_one (n := 10)]
                  exact hPostV.symm.trans (hdataM.symm ▸ hlm.2)
                have hoEq : byteArrayReadPubkey old.data PvRecOff.owner.toNat = p.owner := by
                  rw [← hdataC]
                  change byteArrayReadPubkey (b.acct 1).data PvRecOff.owner.toNat = p.owner
                  rw [← hPreO, Fin.val_one, ← ho, ← Fin.val_one (n := 10)]
                  exact hPostO.symm.trans hom
                simp only [Bool.and_eq_true, beq_iff_eq]
                refine ⟨?_, by rw [hdataC]
                               exact hoEq⟩
                unfold liveReceiptB
                simp only [hold, hownC, hszC, hmagEq, vaultReceiptLayout,
                  Bool.and_eq_true, beq_iff_eq]
                exact ⟨⟨⟨trivial, rfl⟩, trivial⟩, hvEq⟩
          have hRecC : receipt p c (b.key 1) =
              ⟨(byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.shares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.pendingWithdrawShares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.lastDepositSlot.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data
                  PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
            unfold receipt
            simp only [hk, hCondC, ↓reduceIte]
          have hPendEq : (receipt p mid (b.key 1)).pending = (receipt p c (b.key 1)).pending := by
            rw [hRecM, hRecC]
            have hp := st.recPend
            simp only [beq_false_of_ne hmag, Bool.false_eq_true, ↓reduceIte] at hp
            rw [hp, hPre64 PvRecOff.pendingWithdrawShares (by decide)]
          have hUnlEq : (receipt p mid (b.key 1)).unlock = (receipt p c (b.key 1)).unlock := by
            rw [hRecM, hRecC]
            have hu := st.recUnl
            simp only [beq_false_of_ne hmag, Bool.false_eq_true, ↓reduceIte] at hu
            rw [hu, hPre64 PvRecOff.withdrawUnlockSlot (by decide)]
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast
            (Or.inr ⟨hPendEq, hUnlEq⟩)
      · have hzero : rights p mid (b.key 1) = 0 :=
          vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr hcond)
        rw [hzero]
        exact Nat.zero_le _
    · unfold rights
      rw [st.tim, receipt_eq_of_frame st.outFrame (fun hc => hc.elim hr0 hr1)]
      exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolVaultDepRights

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepRights."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepRights.dep_staged_rights
