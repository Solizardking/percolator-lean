import Percolator.Verify.AbstractGovFreshLockInputs
import Percolator.Verify.TypedGovSplNonAmt

/-!
# Post-Commit Readback Helpers for Fresh `LockVoteCoins`

Extracts exact committed-chain readbacks (`VoteEscrow`, SPL balances, non-amount SPL bytes, and
untouched accounts) after fresh `LockVoteCoins` + voter-signed SPL `TransferChecked`.
-/

namespace Percolator.Verify.AbstractGovFreshLockCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockMidReads
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.AbstractGovFreshLockPrefix
open Percolator.Verify.AbstractGovFreshLockRun Percolator.Verify.TypedGovSplNonAmt

/-- Committed-chain post-state properties after fresh `LockVoteCoins`. -/
structure FreshLockPost (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey)
    (amount : UInt64) (c c' : Chain) : Prop where
  escrowLive : GovEscrowLive cfg escrowKey ownerKey c'
  escrowRec : escrowRecord c' escrowKey =
    { magic := GOV_ESCROW_MAGIC, realm := cfg.realmKey, owner := ownerKey,
      amount := amount, unlockSlot := 0 }
  vaultBal : (splTokenAmount c' cfg.vaultKey).toNat =
    (splTokenAmount c cfg.vaultKey).toNat + amount.toNat
  srcBal : (splTokenAmount c' ownerTokKey).toNat =
    (splTokenAmount c ownerTokKey).toNat - amount.toNat
  cleanOther : ∀ k, k ≠ escrowKey → k ≠ ownerTokKey → k ≠ cfg.vaultKey → c'.accts k = c.accts k
  vaultExists : (c'.accts cfg.vaultKey).isSome = true
  vaultOwner : (c'.acctOrEmpty cfg.vaultKey).owner = splTokenProgId
  vaultSize : (c'.acctOrEmpty cfg.vaultKey).data.size = 165
  vaultNonAmt : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
    byteArrayRead (c'.acctOrEmpty cfg.vaultKey).data off =
      byteArrayRead (c.acctOrEmpty cfg.vaultKey).data off
  srcExists : (c'.accts ownerTokKey).isSome = true
  srcOwner : (c'.acctOrEmpty ownerTokKey).owner = splTokenProgId
  srcSize : (c'.acctOrEmpty ownerTokKey).data.size = 165
  srcNonAmt : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
    byteArrayRead (c'.acctOrEmpty ownerTokKey).data off =
      byteArrayRead (c.acctOrEmpty ownerTokKey).data off

/-- Assemble `FreshLockPost` on the committed chain state from prefix + SPL CPI postconditions. -/
theorem freshLock_commit_post {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] (lockIx amount) cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hR : GovRealmLive cfg c)
    (hEEx : (c.accts escrowKey).isSome = true)
    (hEOwn : (c.acctOrEmpty escrowKey).owner = cfg.govProg)
    (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hSrcBal : amount.toNat ≤ (splTokenAmount c ownerTokKey).toNat)
    (hVaultFit : (splTokenAmount c cfg.vaultKey).toNat + amount.toNat < 2 ^ 64)
    {mid sPost : SvmState}
    (hFrMid : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + 0) VoteEscrow.size))
    (hEscMid : VoteEscrow.read mid (b.dataPtr 1) =
      { magic := GOV_ESCROW_MAGIC, realm := cfg.realmKey, owner := ownerKey,
        amount := amount, unlockSlot := 0 })
    (hPost : TransferPost (b.slotPtr 3) (b.slotPtr 5) amount mid sPost) :
    FreshLockPost cfg escrowKey ownerKey ownerTokKey amount c
      (commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey, escrowKey] sPost) := by
  have hSz3 : (b.acct 3).data.size = 165 := hSrc.destLive.size
  have hSz5 : (b.acct 5).data.size = 165 := hR.vaultSize
  have hSz1 : (b.acct 1).data.size = VoteEscrow.size.toNat := hESz
  have hFit1 : (0 : UInt64).toNat + VoteEscrow.size.toNat ≤ (b.acct 1).data.size := by
    rw [hSz1]
    decide
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 3, 5]) := by
    refine (hFrMid.trans_union hPost.memory).weaken fun x hx => ?_
    rcases hx with h1 | h3 | h5
    · exact ⟨1, by decide, nd 1, dirty_inSlot b (nd 1) hFit1 h1⟩
    · exact ⟨3, by decide, nd 3, dirty_inSlot b (nd 3) (by omega) h3⟩
    · exact ⟨5, by decide, nd 5, dirty_inSlot b (nd 5) (by omega) h5⟩
  have hWrt : ∀ k ∈ [escrowKey, ownerTokKey, cfg.vaultKey],
      metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) k = true := by
    simp [metaIsWritable, lockMetas, mkMetas]
  obtain ⟨eOld, heOld⟩ := Option.isSome_iff_exists.mp hEEx
  have hSp1 : SpanValid (b.dataPtr 1) VoteEscrow.size := dataPtr_spanValid b (nd 1) (by omega)
  have hD13 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 3) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := 1) (nd 1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := 3) (nd 3) (off := 64) (w := 8) (by omega)) (by decide) (nd 1) (nd 3)
  have hD15 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 5) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := 1) (nd 1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := 5) (nd 5) (off := 64) (w := 8) (by omega)) (by decide) (nd 1) (nd 5)
  have hEscPostMem : VoteEscrow.read sPost (b.dataPtr 1) = VoteEscrow.read mid (b.dataPtr 1) := by
    refine VoteEscrow.read_eq_of_mem_agree hSp1 fun x hx => ?_
    have := hSp1.1
    unfold spansDisjoint at hD13 hD15
    unfold inSpan at hx
    refine (hPost.memory x fun hOr => ?_).symm
    rcases hOr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  have hEscSzOld : eOld.data.size = VoteEscrow.size.toNat := ConstructiveChainAuto.acctOrEmpty_of_lookup heOld ▸ hESz
  have hEscOwnOld : eOld.owner = cfg.govProg := ConstructiveChainAuto.acctOrEmpty_of_lookup heOld ▸ hEOwn
  obtain ⟨hEEx', hEOwn', hESz', hERec'⟩ :=
    commitTx_struct_readback b hFrameAll (i := 1) (nd 1) heOld (hWrt escrowKey (by simp)) (svm_codec VoteEscrow)
      hEscSzOld
  have hRecFinal : escrowRecord (commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] sPost) escrowKey =
      { magic := GOV_ESCROW_MAGIC, realm := cfg.realmKey, owner := ownerKey,
        amount := amount, unlockSlot := 0 } :=
    hERec'.trans (hEscPostMem.trans hEscMid)
  have tok : ∀ {idx : Fin 7}, idx ≠ 1 → idx = 3 ∨ idx = 5 → (c.accts (b.key idx)).isSome = true →
      (c.acctOrEmpty (b.key idx)).owner = splTokenProgId → (c.acctOrEmpty (b.key idx)).data.size = 165 →
      metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) (b.key idx) = true →
      let c' := commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey, escrowKey] sPost
      (c'.accts (b.key idx)).isSome = true ∧ (c'.acctOrEmpty (b.key idx)).owner = splTokenProgId ∧
      (c'.acctOrEmpty (b.key idx)).data.size = 165 ∧
      splTokenAmount c' (b.key idx) = sPost.readU64 (b.dataPtr idx.val + UInt64.ofNat 64) ∧
      ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead (c'.acctOrEmpty (b.key idx)).data off =
        byteArrayRead (c.acctOrEmpty (b.key idx)).data off := by
    intro idx hne1 h35 hEx hOwn hSz hW
    obtain ⟨old, hOld⟩ := Option.isSome_iff_exists.mp hEx
    obtain ⟨new, hNew, hOwn', hSz', -, hByte, -, -, hU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (nd idx) hOld hW
    have hA : b.acct idx = old := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hOld]
    simp only [Chain.acctOrEmpty, splTokenAmount, hOld, hNew] at hOwn hSz ⊢
    refine ⟨rfl, hOwn'.trans hOwn, hSz'.trans hSz, hU64 64 (by omega), fun off hoff hOut => ?_⟩
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have hSzI : (b.acct idx).data.size = 165 := hA ▸ hSz
    have hNA := nonAmt_outside_spl b.hB (pid := cfg.govProg) (s := 3) (d := 5)
      (Nat.lt_of_lt_of_le (by decide) b.hLen) (Nat.lt_of_lt_of_le (by decide) b.hLen)
      (by decide) (b.hNonDup 3 (nd 3)) (b.hNonDup 5 (nd 5)) hSz3 hSz5 hoff (by omega)
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rw [hByte off (by omega), ← hA]
    refine (hPost.memory _ fun hBad => ?_).trans (mid_dataByte_eq (i := idx) (j := 1) (nd idx) (nd 1) hne1
      hFit1 (wi := 253) (by omega) off (by omega) hFrMid)
    rcases h35 with rfl | rfl
    · rcases hBad with hLt | h3 | h5
      · exact absurd (Nat.lt_of_lt_of_le hLt hSt) (Nat.not_lt.mpr hNA.1.1)
      · exact hNA.1.2.2 (.inl h3)
      · exact hNA.1.2.2 (.inr (.inl h5))
    · rcases hBad with hLt | h3 | h5
      · exact absurd (Nat.lt_of_lt_of_le hLt hSt) (Nat.not_lt.mpr hNA.2.1)
      · exact hNA.2.2.2 (.inl ⟨h3.1, Nat.lt_of_lt_of_le h3.2 (Nat.add_le_add_left (by decide) _)⟩)
      · exact hNA.2.2.2 (.inr (.inl h5))
  obtain ⟨hvEx, hvOwn, hvSz, hvAmt, hvNA⟩ := tok (idx := 5) (by decide) (.inr rfl) hR.vaultExists
    hR.vaultOwner hR.vaultSize (hWrt cfg.vaultKey (by simp))
  obtain ⟨hdEx, hdOwn, hdSz, hdAmt, hdNA⟩ := tok (idx := 3) (by decide) (.inl rfl) hSrc.destLive.exists_
    hSrc.destLive.ownerProg hSrc.destLive.size (hWrt ownerTokKey (by simp))
  have hBal3 : splBalance mid (b.slotPtr 3) = splTokenAmount c ownerTokKey :=
    mid_splBalance_eq (b := b) (i := 3) (j := 1) (nd 3) (nd 1) (by decide) hFit1 (by omega) hFrMid
  have hBal5 : splBalance mid (b.slotPtr 5) = splTokenAmount c cfg.vaultKey :=
    mid_splBalance_eq (b := b) (i := 5) (j := 1) (nd 5) (nd 1) (by decide) hFit1 (by omega) hFrMid
  exact {
    escrowLive := ⟨hEEx', hEOwn'.trans hEscOwnOld, hESz'.trans hEscSzOld,
      by simp [hRecFinal], by simp [hRecFinal], by simp [hRecFinal]⟩
    escrowRec := hRecFinal
    vaultBal := (congrArg UInt64.toNat (hvAmt.trans (hPost.destBalance.trans (congrArg (· + amount) hBal5)))).trans
      (u64_add_toNat_noWrap hVaultFit)
    srcBal := (congrArg UInt64.toNat (hdAmt.trans (hPost.sourceBalance.trans (congrArg (· - amount) hBal3)))).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSrcBal))
    cleanOther := fun k hk1 hk3 hk5 => by
      refine commitTx_clean_of_dataWrites b hFrameAll (fun i _ hki hIn => ?_) fun _ => ?_
      · have hi : i.val = 1 ∨ i.val = 3 ∨ i.val = 5 := by simpa using hIn
        rcases hi with h1 | h3 | h5
        · exact hk1 (hki.symm.trans (congrArg b.key (show i = 1 from Fin.ext h1)))
        · exact hk3 (hki.symm.trans (congrArg b.key (show i = 3 from Fin.ext h3)))
        · exact hk5 (hki.symm.trans (congrArg b.key (show i = 5 from Fin.ext h5)))
      · unfold metaIsWritable lockMetas mkMetas
        simp [Ne.symm hk1, Ne.symm hk3, Ne.symm hk5]
    vaultExists := hvEx
    vaultOwner := hvOwn
    vaultSize := hvSz
    vaultNonAmt := hvNA
    srcExists := hdEx
    srcOwner := hdOwn
    srcSize := hdSz
    srcNonAmt := hdNA
  }

end Percolator.Verify.AbstractGovFreshLockCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovFreshLockCommit."
