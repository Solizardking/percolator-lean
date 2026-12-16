import Percolator.Verify.TypedGovFreshLockInputs

/-!
# Post-Commit Readback Helpers for Fresh `LockVoteCoins`

Extracts exact committed-chain readbacks (`VoteEscrow`, SPL balances, non-amount SPL bytes, and
untouched accounts) after fresh `LockVoteCoins` + voter-signed SPL `TransferChecked`.
-/

namespace Percolator.Verify.TypedGovFreshLockCommit

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockMidReads
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedGovFreshLockPrefix
open Percolator.Verify.TypedGovFreshLockRun

private abbrev i1 : Fin 7 := ⟨1, by decide⟩
private abbrev i3 : Fin 7 := ⟨3, by decide⟩
private abbrev i5 : Fin 7 := ⟨5, by decide⟩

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

private theorem spl_nonAmt_pres {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] (lockIx amount) cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    {mid sPost : SvmState}
    (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hSz3 : (b.acct i3).data.size = 165) (hSz5 : (b.acct i5).data.size = 165)
    (hFrMid : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + 0) VoteEscrow.size))
    (hPostMem : MemStackOr mid sPost (transferBalanceWrites (b.slotPtr 3) (b.slotPtr 5)))
    {idx : Fin 7} (hne1 : idx ≠ i1) (h35 : idx = i3 ∨ idx = i5)
    {oldA newA : ChainAcct}
    (hO : c.accts (b.key idx) = some oldA)
    (hN : (commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey, escrowKey] sPost).accts
      (b.key idx) = some newA)
    (hSzO : oldA.data.size = 165)
    (hB : ∀ k, k < 165 → byteArrayRead newA.data k = sPost.mem (b.dataPtr idx.val + UInt64.ofNat k)) :
    ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead ((commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey)
        [ownerKey, escrowKey] sPost).acctOrEmpty (b.key idx)).data off =
        byteArrayRead (c.acctOrEmpty (b.key idx)).data off := by
  intro off hoff hOut
  have hFit1 : (0 : UInt64).toNat + VoteEscrow.size.toNat ≤ (b.acct i1).data.size := by
    change 0 + VoteEscrow.size.toNat ≤ (c.acctOrEmpty escrowKey).data.size
    rw [hESz]
    decide
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSzI : (b.acct idx).data.size = 165 := by
    change (c.acctOrEmpty (b.key idx)).data.size = 165
    unfold Chain.acctOrEmpty
    rw [hO]
    exact hSzO
  have hA : (b.acct idx).data = oldA.data := by
    change (c.acctOrEmpty (b.key idx)).data = oldA.data
    unfold Chain.acctOrEmpty
    rw [hO]
  have hPreB : b.sPre.mem (b.dataPtr idx.val + UInt64.ofNat off) = byteArrayRead oldA.data off := by
    have h := bundle_readDataU8 b (nd idx) (off := off) (by omega)
    rwa [hA] at h
  have hMidB : mid.mem (b.dataPtr idx.val + UInt64.ofNat off) =
      b.sPre.mem (b.dataPtr idx.val + UInt64.ofNat off) := by
    have h := mid_dataByte_eq (b := b) (i := idx) (j := i1) (nd idx) (nd i1) hne1 hFit1
      (wi := 253) (by omega) off (by omega) hFrMid
    exact h.trans (hA ▸ hPreB.symm)
  unfold Chain.acctOrEmpty
  rw [hO, hN, hB off hoff, ← hPreB, ← hMidB]
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSpI : SpanValid (b.dataPtr idx.val) 165 := dataPtr_spanValid b (nd idx) (by omega)
  have hOffToNat : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPt : (b.dataPtr idx.val + UInt64.ofNat off).toNat = (b.dataPtr idx.val).toNat + off := by
    rw [u64_add_toNat_noWrap (by
      have := hSpI.2
      omega), hOffToNat]
  refine hPostMem (b.dataPtr idx.val + UInt64.ofNat off) fun hBad => ?_
  rcases hBad with hSt | hTr
  · have := hSpI.1
    omega
  · rcases hTr with hIn3 | hIn5
    · rcases h35 with rfl | rfl
      · change (b.dataPtr 3 + UInt64.ofNat off).toNat = (b.dataPtr 3).toNat + off at hPt
        have hA3 : (b.dataPtr 3 + 64).toNat = (b.dataPtr 3).toNat + 64 :=
          u64_add_toNat_noWrap (by
            have : (b.dataPtr 3).toNat + (165 : UInt64).toNat < 2 ^ 64 := hSpI.2
            omega)
        change inSpan (b.dataPtr 3 + 64) 8 (b.dataPtr 3 + UInt64.ofNat off) at hIn3
        unfold inSpan at hIn3
        omega
      · change (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off at hPt
        have hD53 : spansDisjoint (b.dataPtr 5) 165 (b.dataPtr 3 + 64) 8 :=
          slots_disjoint (slot_data_span (b := b) (i := i5) (nd i5) (w := 165) (by omega))
            (slot_data_subspan (b := b) (i := i3) (nd i3) (off := 64) (w := 8) (by omega)) (by decide) (nd i5) (nd i3)
        change inSpan (b.dataPtr 3 + 64) 8 (b.dataPtr 5 + UInt64.ofNat off) at hIn3
        unfold spansDisjoint at hD53
        unfold inSpan at hIn3
        omega
    · rcases h35 with rfl | rfl
      · change (b.dataPtr 3 + UInt64.ofNat off).toNat = (b.dataPtr 3).toNat + off at hPt
        have hD35 : spansDisjoint (b.dataPtr 3) 165 (b.dataPtr 5 + 64) 8 :=
          slots_disjoint (slot_data_span (b := b) (i := i3) (nd i3) (w := 165) (by omega))
            (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by omega)) (by decide) (nd i3) (nd i5)
        change inSpan (b.dataPtr 5 + 64) 8 (b.dataPtr 3 + UInt64.ofNat off) at hIn5
        unfold spansDisjoint at hD35
        unfold inSpan at hIn5
        omega
      · change (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off at hPt
        have hA5 : (b.dataPtr 5 + 64).toNat = (b.dataPtr 5).toNat + 64 :=
          u64_add_toNat_noWrap (by
            have : (b.dataPtr 5).toNat + (165 : UInt64).toNat < 2 ^ 64 := hSpI.2
            omega)
        change inSpan (b.dataPtr 5 + 64) 8 (b.dataPtr 5 + UInt64.ofNat off) at hIn5
        unfold inSpan at hIn5
        omega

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
  have hSz1 : (b.acct i1).data.size = VoteEscrow.size.toNat := hESz
  have hSz3 : (b.acct i3).data.size = 165 := hSrc.destLive.size
  have hSz5 : (b.acct i5).data.size = 165 := hR.vaultSize
  have hFit1 : (0 : UInt64).toNat + VoteEscrow.size.toNat ≤ (b.acct i1).data.size := by
    rw [hSz1]
    decide
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 3, 5]) := by
    have hComp : MemStackOr b.sPre sPost
        (fun x => inSpan (b.dataPtr 1 + 0) VoteEscrow.size x ∨
          transferBalanceWrites (b.slotPtr 3) (b.slotPtr 5) x) :=
      hFrMid.trans_union hPost.memory
    refine hComp.weaken fun x hx => ?_
    rcases hx with h1 | h3 | h5
    · exact ⟨i1, by decide, nd i1, dirty_inSlot b (nd i1) hFit1 h1⟩
    · exact ⟨i3, by decide, nd i3, dirty_inSlot b (nd i3) (by omega) h3⟩
    · exact ⟨i5, by decide, nd i5, dirty_inSlot b (nd i5) (by omega) h5⟩
  have hWrt1 : metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) escrowKey = true := by
    simp [metaIsWritable, lockMetas, mkMetas]
  have hWrt3 : metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) ownerTokKey = true := by
    simp [metaIsWritable, lockMetas, mkMetas]
  have hWrt5 : metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) cfg.vaultKey = true := by
    simp [metaIsWritable, lockMetas, mkMetas]
  obtain ⟨eOld, heOld⟩ := Option.isSome_iff_exists.mp hEEx
  obtain ⟨vOld, hvOld⟩ := Option.isSome_iff_exists.mp hR.vaultExists
  obtain ⟨dOld, hdOld⟩ := Option.isSome_iff_exists.mp hSrc.destLive.exists_
  have hSp1 : SpanValid (b.dataPtr 1) VoteEscrow.size := dataPtr_spanValid b (nd i1) (by omega)
  have hD13 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 3) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := i3) (nd i3) (off := 64) (w := 8) (by omega)) (by decide) (nd i1) (nd i3)
  have hD15 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 5) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by omega)) (by decide) (nd i1) (nd i5)
  have hEscPostMem : VoteEscrow.read sPost (b.dataPtr 1) = VoteEscrow.read mid (b.dataPtr 1) := by
    refine VoteEscrow.read_eq_of_mem_agree hSp1 fun x hx => ?_
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
      have := hSp1.1
      unfold inSpan at hx
      omega
    exact (hPost.memory x fun hOr => hOr.elim hNotSt fun hTr => hTr.elim
      (fun h3 => by
        unfold spansDisjoint at hD13
        unfold inSpan at hx h3
        omega)
      (fun h5 => by
        unfold spansDisjoint at hD15
        unfold inSpan at hx h5
        omega)).symm
  have hEscSzOld : eOld.data.size = VoteEscrow.size.toNat := by
    simpa [Chain.acctOrEmpty, heOld] using hESz
  have hEscOwnOld : eOld.owner = cfg.govProg := by
    simpa [Chain.acctOrEmpty, heOld] using hEOwn
  obtain ⟨hEEx', hEOwn', hESz', hERec'⟩ :=
    commitTx_struct_readback b hFrameAll (i := i1) (nd i1) heOld hWrt1 (svm_codec VoteEscrow) hEscSzOld
  have hRecFinal : escrowRecord (commitTx c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] sPost) escrowKey =
      { magic := GOV_ESCROW_MAGIC, realm := cfg.realmKey, owner := ownerKey,
        amount := amount, unlockSlot := 0 } :=
    hERec'.trans (hEscPostMem.trans hEscMid)
  obtain ⟨vNew, hvNew, hvOwn, hvSz, -, hvByte, -, -, hvU64, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i5) (nd i5) hvOld hWrt5
  obtain ⟨dNew, hdNew, hdOwn, hdSz, -, hdByte, -, -, hdU64, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i3) (nd i3) hdOld hWrt3
  have hBal3 := mid_splBalance_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 (by omega) hFrMid
  have hBal5 := mid_splBalance_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 (by omega) hFrMid
  have hvSzOld : vOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hvOld] using hR.vaultSize
  have hdSzOld : dOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hdOld] using hSrc.destLive.size
  have hvOwnOld : vOld.owner = splTokenProgId := by simpa [Chain.acctOrEmpty, hvOld] using hR.vaultOwner
  have hdOwnOld : dOld.owner = splTokenProgId := by simpa [Chain.acctOrEmpty, hdOld] using hSrc.destLive.ownerProg
  refine {
    escrowLive := ⟨hEEx', hEOwn'.trans hEscOwnOld, hESz'.trans hEscSzOld,
      by simp [hRecFinal], by simp [hRecFinal], by simp [hRecFinal]⟩
    escrowRec := hRecFinal
    vaultBal := by
      change (commitTx c _ _ sPost).accts cfg.vaultKey = some vNew at hvNew
      change splBalance mid (b.slotPtr 5) = splTokenAmount c cfg.vaultKey at hBal5
      unfold splTokenAmount Chain.acctOrEmpty
      rw [hvNew, hvU64 64 (by omega)]
      have hEq : sPost.readU64 (b.dataPtr i5.val + UInt64.ofNat 64) = splBalance mid (b.slotPtr 5) + amount :=
        hPost.destBalance
      rw [hEq, hBal5]
      exact u64_add_toNat_noWrap hVaultFit
    srcBal := by
      change (commitTx c _ _ sPost).accts ownerTokKey = some dNew at hdNew
      change splBalance mid (b.slotPtr 3) = splTokenAmount c ownerTokKey at hBal3
      unfold splTokenAmount Chain.acctOrEmpty
      rw [hdNew, hdU64 64 (by omega)]
      have hEq : sPost.readU64 (b.dataPtr i3.val + UInt64.ofNat 64) = splBalance mid (b.slotPtr 3) - amount :=
        hPost.sourceBalance
      rw [hEq, hBal3]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSrcBal)
    cleanOther := fun k hk1 hk3 hk5 => by
      refine commitTx_clean_of_dataWrites b hFrameAll ?_ ?_
      · intro i _ hki hIn
        have hi : i.val = 1 ∨ i.val = 3 ∨ i.val = 5 := by simpa using hIn
        rcases hi with h1 | h3 | h5
        · exact hk1 (hki.symm.trans (congrArg b.key (show i = i1 from Fin.ext h1)))
        · exact hk3 (hki.symm.trans (congrArg b.key (show i = i3 from Fin.ext h3)))
        · exact hk5 (hki.symm.trans (congrArg b.key (show i = i5 from Fin.ext h5)))
      · intro _
        unfold metaIsWritable lockMetas mkMetas
        simp [Ne.symm hk1, Ne.symm hk3, Ne.symm hk5]
    vaultExists := by
      change (commitTx c _ _ sPost).accts cfg.vaultKey = some vNew at hvNew
      exact hvNew ▸ rfl
    vaultOwner := by
      change (commitTx c _ _ sPost).accts cfg.vaultKey = some vNew at hvNew
      simpa [Chain.acctOrEmpty, hvNew] using hvOwn.trans hvOwnOld
    vaultSize := by
      change (commitTx c _ _ sPost).accts cfg.vaultKey = some vNew at hvNew
      simpa [Chain.acctOrEmpty, hvNew] using hvSz.trans hvSzOld
    vaultNonAmt := spl_nonAmt_pres b nd hESz hSz3 hSz5 hFrMid hPost.memory (by decide) (Or.inr rfl)
      hvOld hvNew hvSzOld (fun k hk => hvByte k (by omega))
    srcExists := by
      change (commitTx c _ _ sPost).accts ownerTokKey = some dNew at hdNew
      exact hdNew ▸ rfl
    srcOwner := by
      change (commitTx c _ _ sPost).accts ownerTokKey = some dNew at hdNew
      simpa [Chain.acctOrEmpty, hdNew] using hdOwn.trans hdOwnOld
    srcSize := by
      change (commitTx c _ _ sPost).accts ownerTokKey = some dNew at hdNew
      simpa [Chain.acctOrEmpty, hdNew] using hdSz.trans hdSzOld
    srcNonAmt := spl_nonAmt_pres b nd hESz hSz3 hSz5 hFrMid hPost.memory (by decide) (Or.inl rfl)
      hdOld hdNew hdSzOld (fun k hk => hdByte k (by omega))
  }

end Percolator.Verify.TypedGovFreshLockCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFreshLockCommit."
