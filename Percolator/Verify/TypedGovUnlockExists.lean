import Percolator.Verify.TypedGovUnlockCpiInputs

/-!
# Constructive `UnlockVoteCoins` and `GovernanceModule.dispatch` Liveness

Composes `unlockPrefix_succeeds` with the authentic SPL Token v1 PDA-signed `TransferChecked`
execution (`ConstructiveAuto.tokenTransferCheckedSigned_exec_ok` under `defaultCpiHandler`) to
prove that compiled `handleUnlockVoteCoins` and `GovernanceModule.dispatch` succeed and commit
exact escrow debit `amount` and exact SPL token vault-to-owner transfer `amount`.
-/

namespace Percolator.Verify.TypedGovUnlockExists

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovUnlockPrefix Percolator.Verify.TypedGovUnlockMidReads
open Percolator.Verify.TypedGovUnlockCpiInputs

private theorem dirty_inDataSpan {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (b.acct i).data.size)
    {x : Ptr} (hx : inSpan (b.dataPtr i.val + off) w x) :
    inSpanNat (b.dataPtr i.val) ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) x := by
  have hSp := (b.slot_spanValid nd).1
  have hSize : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hLen : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    Nat.mod_eq_of_lt (by omega)
  have hEnd : (b.dataPtr i.val).toNat + (b.acct i).data.size < 2 ^ 64 := by
    have hInfo := b.slot_info nd
    have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by
      have := hInfo.2.1
      omega)
    change (AccountView.dataPtr (b.slotPtr i.val)).toNat + (b.acct i).data.size < 2 ^ 64
    rw [hD]
    have := hInfo.2.1
    omega
  have hAdd : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpanNat
  unfold inSpan at hx
  omega

private abbrev i0 : Fin 8 := ⟨0, by decide⟩
private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i3 : Fin 8 := ⟨3, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩

private theorem pubkeyToBytes_len32 (k : Pubkey) : (pubkeyToBytes k).length = 32 := by
  simp [pubkeyToBytes, u64ToLeBytes]

private theorem unlock_of_bundle {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) cfg.govProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64)
    {mid : SvmState}
    (hPre : unlockPrefix ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
        amount, cfg.decimals, AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid)
    (hMeta : UnlockMidMeta b.sPre mid)
    (hFrMid : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8))
    (hEscMid : VoteEscrow.read mid (b.dataPtr 1) =
      { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount })
    (hInp : TransferInputs mid (b.slotPtr 7) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 6)
      amount cfg.decimals) :
    let metas := unlockMetas cfg escrowKey ownerKey ownerTokKey
    let ix := unlockIx amount
    ∃ sPost,
      handleUnlockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix = c' ∧
      escrowRecord c' escrowKey =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } ∧
      (escrowAmount c' escrowKey).toNat = (escrowAmount c escrowKey).toNat - amount.toNat ∧
      (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - amount.toNat ∧
      (splTokenAmount c' ownerTokKey).toNat = (splTokenAmount c ownerTokKey).toNat + amount.toNat := by
  intro metas ix
  have hRoom : StackRoom mid 449 := by
    rw [StackRoom, hMeta.stackSp]
    exact ⟨by decide, by decide⟩
  have hSeedSpan : WireAuto.CpiBufAuto.inAccMem (AccountView.keyPtr (b.slotPtr 0)) 32 := by
    have h0 : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 0) 88 :=
      bundle_inAccMem b (i := i0) (nd i0) (sz := 0) (Nat.zero_le _)
    have hAdd : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
        have := h0.2
        omega), h8]
    exact ⟨by
      have := h0.1
      omega, by
      have := h0.2
      omega⟩
  have hCallerLen : mid.callerProgramId.length = 32 := by
    rw [hMeta.callerProgramId]
    exact pubkeyToBytes_len32 cfg.govProg
  have hFit1 : VoteEscrow.amountOff.toNat + (8 : UInt64).toNat ≤ (b.acct i1).data.size := by
    change 72 + 8 ≤ (c.acctOrEmpty escrowKey).data.size
    rw [hE.size]
    decide
  have hSeedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey :=
    mid_accKey_eq (b := b) (i := i0) (j := i1) (nd i0) (nd i1) (by decide) hFit1 hFrMid
  have hAuthKey : accKey mid (b.slotPtr 6) = cfg.escAuthKey :=
    mid_accKey_eq (b := b) (i := i6) (j := i1) (nd i6) (nd i1) (by decide) hFit1 hFrMid
  have hPda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (readPubkey mid (AccountView.keyPtr (b.slotPtr 0)))
      cfg.bump) mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr 6)) := by
    rw [hSeedKey, hMeta.callerProgramId, hAuthKey]
    exact hWf.pdaMatch
  have hOff : ConcreteIsOffCurvePda (accKey mid (b.slotPtr 6)) := by
    rw [hAuthKey]
    exact hWf.offCurve
  obtain ⟨sPost, hCpi, hPost⟩ :=
    tokenTransferCheckedSigned_exec_ok hInp hRoom hSeedSpan hCallerLen hPda hOff
  have hHandle : handleUnlockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost :=
    bind_step hPre hCpi
  have hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 2 := by
      simpa [unlockIx, u64_add_0] using readIxByte b (off := 0) (by
        rw [unlockIx_size]
        decide)
    unfold GovernanceModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, unlockIx_size])
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 2 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hHandle
  have hExec : executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix =
      commitTx c metas [ownerKey] sPost := by
    unfold executeChainTxn
    change (match GovernanceModule.dispatch ACC_MEM_LO b.sPre with
      | .ok () sPost' => commitTx c metas [ownerKey] sPost'
      | .err _ _ => c) = _
    rw [hDisp]
  have hSz1 : (b.acct i1).data.size = VoteEscrow.size.toNat := hE.size
  have hSz3 : (b.acct i3).data.size = 165 := hD.size
  have hSz5 : (b.acct i5).data.size = 165 := hR.vaultSize
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 3, 5]) := by
    have hComp : MemStackOr b.sPre sPost
        (fun x => inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8 x ∨
          transferBalanceWrites (b.slotPtr 5) (b.slotPtr 3) x) :=
      hFrMid.trans_union hPost.memory
    refine hComp.weaken fun x hx => ?_
    rcases hx with h1 | h5 | h3
    · exact ⟨i1, by decide, nd i1, dirty_inDataSpan b (i := i1) (nd i1) hFit1 h1⟩
    · exact ⟨i5, by decide, nd i5, dirty_inDataSpan b (i := i5) (nd i5) (by omega) h5⟩
    · exact ⟨i3, by decide, nd i3, dirty_inDataSpan b (i := i3) (nd i3) (by omega) h3⟩
  obtain ⟨eOld, heOld⟩ := Option.isSome_iff_exists.mp hE.exists_
  obtain ⟨vOld, hvOld⟩ := Option.isSome_iff_exists.mp hR.vaultExists
  obtain ⟨dOld, hdOld⟩ := Option.isSome_iff_exists.mp hD.exists_
  obtain ⟨eNew, heNew, _, _, _, heByte, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i1) (nd i1) heOld (by
      change metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) escrowKey = true
      unfold metaIsWritable unlockMetas mkMetas
      simp)
  obtain ⟨vNew, hvNew, _, _, _, _, _, _, hvU64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i5) (nd i5) hvOld (by
      change metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) cfg.vaultKey = true
      unfold metaIsWritable unlockMetas mkMetas
      simp)
  obtain ⟨dNew, hdNew, _, _, _, _, _, _, hdU64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i3) (nd i3) hdOld (by
      change metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) ownerTokKey = true
      unfold metaIsWritable unlockMetas mkMetas
      simp)
  have hSp1 : SpanValid (b.dataPtr 1) VoteEscrow.size := by
    have hv : SpanValid (b.dataPtr 1) (UInt64.ofNat (b.acct i1).data.size) :=
      (b.slot_spanValid (i := i1) (nd i1)).1
    rw [hSz1] at hv
    exact hv
  have hD15 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 5) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by omega)) (by decide) (nd i1) (nd i5)
  have hD13 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.dataPtr (b.slotPtr 3) + 64) 8 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_data_subspan (b := b) (i := i3) (nd i3) (off := 64) (w := 8) (by omega)) (by decide) (nd i1) (nd i3)
  have hEscPostMem : VoteEscrow.read sPost (b.dataPtr 1) = VoteEscrow.read mid (b.dataPtr 1) := by
    refine (VoteEscrow.read_eq_of_mem_agree hSp1 fun x hx => ?_).symm
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
      have := hSp1.1
      unfold inSpan at hx
      omega
    exact hPost.memory x fun hOr => hOr.elim hNotSt fun hTr => hTr.elim
      (fun h5 => by
        unfold spansDisjoint at hD15
        unfold inSpan at hx h5
        omega)
      (fun h3 => by
        unfold spansDisjoint at hD13
        unfold inSpan at hx h3
        omega)
  have hEscCommit : escrowRecord (commitTx c metas [ownerKey] sPost) escrowKey =
      { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } := by
    have hSzOld : eOld.data.size = VoteEscrow.size.toNat := by
      simpa [Chain.acctOrEmpty, heOld] using hE.size
    change (commitTx c metas [ownerKey] sPost).accts escrowKey = some eNew at heNew
    change VoteEscrow.readBytes ((commitTx c metas [ownerKey] sPost).acctOrEmpty escrowKey).data = _
    unfold Chain.acctOrEmpty
    rw [heNew]
    let codec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
    have hCodecSz : codec.size.toNat = VoteEscrow.size.toNat := rfl
    exact (codec.readBytes_eq hSp1 fun k hk =>
      heByte k (by omega)).trans (hEscPostMem.trans hEscMid)
  have hAmtCommit : (escrowAmount (commitTx c metas [ownerKey] sPost) escrowKey).toNat =
      (escrowAmount c escrowKey).toNat - amount.toNat := by
    unfold escrowAmount
    rw [hEscCommit]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)
  have hBal5 := mid_splBalance_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 (by omega) hFrMid
  have hBal3 := mid_splBalance_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 (by omega) hFrMid
  have hVaultCommit : (splTokenAmount (commitTx c metas [ownerKey] sPost) cfg.vaultKey).toNat =
      (splTokenAmount c cfg.vaultKey).toNat - amount.toNat := by
    have hSzOld : vOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hvOld] using hR.vaultSize
    change (commitTx c metas [ownerKey] sPost).accts cfg.vaultKey = some vNew at hvNew
    change splBalance mid (b.slotPtr 5) = splTokenAmount c cfg.vaultKey at hBal5
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hvNew, hvU64 64 (by omega)]
    have hEq : sPost.readU64 (b.dataPtr i5.val + UInt64.ofNat 64) = splBalance mid (b.slotPtr 5) - amount :=
      hPost.sourceBalance
    rw [hEq, hBal5]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hVaultBal)
  have hDestCommit : (splTokenAmount (commitTx c metas [ownerKey] sPost) ownerTokKey).toNat =
      (splTokenAmount c ownerTokKey).toNat + amount.toNat := by
    have hSzOld : dOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hdOld] using hD.size
    change (commitTx c metas [ownerKey] sPost).accts ownerTokKey = some dNew at hdNew
    change splBalance mid (b.slotPtr 3) = splTokenAmount c ownerTokKey at hBal3
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hdNew, hdU64 64 (by omega)]
    have hEq : sPost.readU64 (b.dataPtr i3.val + UInt64.ofNat 64) = splBalance mid (b.slotPtr 3) + amount :=
      hPost.destBalance
    rw [hEq, hBal3]
    exact u64_add_toNat_noWrap hDestFit
  exact ⟨sPost, hHandle, hDisp, hExec, hEscCommit, hAmtCommit, hVaultCommit, hDestCommit⟩

/-- **Constructive `UnlockVoteCoins` and `GovernanceModule.dispatch` Liveness**:
    For any live governance realm, live voter escrow, and distinct initialized destination SPL
    token account with `0 < amount ≤ escrow.amount`, `escrow.unlockSlot ≤ c.slot`, and SPL vault
    backing `amount ≤ splTokenAmount c cfg.vaultKey` (with non-overflowing destination balance),
    the canonical owner-signed 8-account transaction executes compiled `handleUnlockVoteCoins` AND
    compiled `GovernanceModule.dispatch` to `.ok () sPost` under authentic `defaultCpiHandler`
    SPL Token `TransferChecked`, debiting `escrow.amount` by exact `amount` and transferring
    exact `amount` tokens from `cfg.vaultKey` to `ownerTokKey` in the committed chain state. -/
theorem gov_dispatch_unlockVoteCoins_exists {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hSlot : (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := unlockMetas cfg escrowKey ownerKey ownerTokKey
    let ix := unlockIx amount
    let s0 := serializeTx c metas [ownerKey] ix cfg.govProg
    ∃ sPost,
      handleUnlockVoteCoins ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix = c' ∧
      escrowRecord c' escrowKey =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } ∧
      (escrowAmount c' escrowKey).toNat = (escrowAmount c escrowKey).toNat - amount.toNat ∧
      (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - amount.toNat ∧
      (splTokenAmount c' ownerTokKey).toNat = (splTokenAmount c ownerTokKey).toNat + amount.toNat := by
  obtain ⟨mid, hPre, hMeta, hFrMid, hEscMid⟩ :=
    unlockPrefix_succeeds hR hE hD hDist hSz hPos hLe hSlot
  have hInp := unlockTransferInputs hR hE hD hDist hSz hVaultBal hDestFit hMeta hFrMid
  exact unlock_of_bundle (unlockBundle hR hE hD hDist hSz amount)
    (unlockBundle_nonDup hR hE hD hDist hSz amount) hWf hR hE hD hLe hVaultBal hDestFit
    hPre hMeta hFrMid hEscMid hInp

end Percolator.Verify.TypedGovUnlockExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockExists."
