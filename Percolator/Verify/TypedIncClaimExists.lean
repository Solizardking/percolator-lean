import Percolator.Verify.TypedIncClaimCpiInputs

/-!
# Constructive `ClaimEpoch` and `IncentivesModule.dispatch` Liveness

Composes `claimPrefix_succeeds`, `claimMintInputs`, and authentic `defaultCpiHandler` SPL Token v1
PDA-signed `MintTo` (`tokenMintToSigned_exec_ok`) to prove `inc_dispatch_claimEpoch_exists`:
compiled `handleClaimEpoch` and `IncentivesModule.dispatch` succeed, never revert `capExceeded`,
update `chk.hasClaimed := 1`, `pool.totalMinted += payout`, `mint.supply += payout`, and
`destTok.amount += payout`, while preserving `IncMintLive` and all untouched chain accounts.
-/

namespace Percolator.Verify.TypedIncClaimExists

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimMintStage Percolator.Verify.TypedIncClaimMintCpi
open Percolator.Verify.TypedIncClaimPrefixAux Percolator.Verify.TypedIncClaimPrefix
open Percolator.Verify.TypedIncClaimMidReads Percolator.Verify.TypedIncClaimCpiInputs

private abbrev i0 : Fin 8 := ⟨0, by decide⟩
private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩

private theorem dirty_inDataSpan {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (b.acct i).data.size)
    {x : Ptr} (hx : inSpan (b.dataPtr i.val + off) w x) :
    inSpanNat (b.dataPtr i.val) ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) x := by
  have hInfo := b.slot_info nd
  have hSize := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by have := hInfo.2.1
                                                            omega)
  have hAdd : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by have := hInfo.2.1
                             change (AccountView.dataPtr (b.slotPtr i.val)).toNat + off.toNat < 2 ^ 64
                             omega)
  unfold inSpanNat
  unfold inSpan at hx
  omega

private theorem pubkeyToBytes_len32 (k : Pubkey) : (pubkeyToBytes k).length = 32 := by
  simp [pubkeyToBytes, u64ToLeBytes]

private theorem claim_metaRO {cfg : IncPoolCfg} {chkKey ownerKey destTokKey k : Pubkey}
    (h1 : k ≠ cfg.poolKey) (h2 : k ≠ chkKey) (h4 : k ≠ cfg.mintKey) (h5 : k ≠ destTokKey) :
    metaIsWritable (claimMetas cfg chkKey ownerKey destTokKey) k = false := by
  unfold metaIsWritable claimMetas mkMetas
  simp [Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm h5]

private theorem claim_of_bundle {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey}
    {c : Chain} {payout : UInt64}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hWf : cfg.WellFormed) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat + payout.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat + payout.toNat < 2 ^ 64)
    {mid : SvmState}
    (hPre : claimPrefix ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 7, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, payout,
        AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid)
    (hMeta : ClaimMidMeta b.sPre mid)
    (hFrMid : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)))
    (hChkMid : ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 })
    (hPoolMid : EpochPool.read mid (b.dataPtr 1) =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout })
    (hInp : MintToInputs mid (b.slotPtr 7) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) payout) :
    let metas := claimMetas cfg chkKey ownerKey destTokKey
    ∃ sPost,
      handleClaimEpoch ACC_MEM_LO b.sPre = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = c' ∧
      chkRecord c' chkKey = { chkRecord c chkKey with hasClaimed := 1 } ∧
      poolRecord c' cfg.poolKey =
        { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } ∧
      (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount c' destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat ∧
      IncMintLive cfg c' ∧
      (∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey → c'.accts k = c.accts k) := by
  intro metas
  have hSeedSpan : WireAuto.CpiBufAuto.inAccMem (AccountView.keyPtr (b.slotPtr 0)) 32 := by
    have h0 : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 0) 88 :=
      bundle_inAccMem b (i := i0) (nd i0) (sz := 0) (Nat.zero_le _)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by have := h0.2
                                                       omega), h8]
    exact ⟨by have := h0.1
              omega, by have := h0.2
                        omega⟩
  have hCallerLen : mid.callerProgramId.length = 32 := hMeta.callerProgramId ▸ pubkeyToBytes_len32 cfg.incProg
  have hSz1 : (b.acct i1).data.size = 104 := hP.size
  have hSz2 : (b.acct i2).data.size = 160 := hK.size
  have hSz4 : (b.acct i4).data.size = 82 := hM.size
  have hSz5 : (b.acct i5).data.size = 165 := hD.size
  have hSeedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    mid2_accKey_eq (b := b) (i := i0) (nd i0) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFrMid
  have hAuthKey : accKey mid (b.slotPtr 6) = cfg.incAuthKey :=
    mid2_accKey_eq (b := b) (i := i6) (nd i6) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFrMid
  have hPda : pdaDerive (pda3SeedsBytes TAG_INC_MINT (readPubkey mid (AccountView.keyPtr (b.slotPtr 0)))
      cfg.bump) mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr 6)) := by
    rw [hSeedKey, hMeta.callerProgramId, hAuthKey]
    exact hWf.pdaMatch
  obtain ⟨sPost, hCpi, hPost⟩ :=
    tokenMintToSigned_exec_ok hInp hMeta.stackRoom hSeedSpan hCallerLen hPda (hAuthKey ▸ hWf.offCurve)
  have hHandle : handleClaimEpoch ACC_MEM_LO b.sPre = .ok () sPost := bind_step hPre hCpi
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 3 :=
      (readIxByte b (off := 0) (by decide)).trans (by decide)
    unfold IncentivesModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, claimIx_size])
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 3 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
      show ((3 : UInt8) == 2) = false from rfl, show ((3 : UInt8) == 3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    exact hHandle
  have hExec : executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx =
      commitTx c metas [ownerKey] sPost := by
    unfold executeChainTxn
    dsimp only
    rw [show serializeTx c metas [ownerKey] claimIx cfg.incProg = b.sPre from rfl, hDisp]
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 2, 4, 5]) := by
    refine (hFrMid.trans_union hPost.memory).weaken fun x hx => ?_
    rcases hx with (h2 | h1) | (h4 | h5)
    · exact ⟨i2, by decide, nd i2, dirty_inDataSpan b (i := i2) (nd i2) (by rw [hSz2]
                                                                            decide) h2⟩
    · exact ⟨i1, by decide, nd i1, dirty_inDataSpan b (i := i1) (nd i1) (by rw [hSz1]
                                                                            decide) h1⟩
    · exact ⟨i4, by decide, nd i4, dirty_inDataSpan b (i := i4) (nd i4) (by rw [hSz4]
                                                                            decide) h4⟩
    · exact ⟨i5, by decide, nd i5, dirty_inDataSpan b (i := i5) (nd i5) (by rw [hSz5]
                                                                            decide) h5⟩
  obtain ⟨pOld, hpOld⟩ := Option.isSome_iff_exists.mp hP.exists_
  obtain ⟨kOld, hkOld⟩ := Option.isSome_iff_exists.mp hK.exists_
  obtain ⟨mOld, hmOld⟩ := Option.isSome_iff_exists.mp hM.exists_
  obtain ⟨dOld, hdOld⟩ := Option.isSome_iff_exists.mp hD.exists_
  have hWr (k : Pubkey) (hk : k = cfg.poolKey ∨ k = chkKey ∨ k = cfg.mintKey ∨ k = destTokKey) :
      metaIsWritable metas k = true := by
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [metas, metaIsWritable, claimMetas, mkMetas]
  obtain ⟨pNew, hpNew, _, _, _, hpByte, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i1) (nd i1) hpOld (hWr _ (Or.inl rfl))
  obtain ⟨kNew, hkNew, _, _, _, hkByte, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i2) (nd i2) hkOld (hWr _ (Or.inr (Or.inl rfl)))
  obtain ⟨mNew, hmNew, hmOwn, hmSz, _, hmByte, _, hmU32, hmU64, hmPk⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i4) (nd i4) hmOld (hWr _ (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨dNew, hdNew, _, _, _, _, _, _, hdU64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := i5) (nd i5) hdOld (hWr _ (Or.inr (Or.inr (Or.inr rfl))))
  have hSp1 : SpanValid (b.dataPtr 1) EpochPool.size := by
    have hv : SpanValid (b.dataPtr 1) (UInt64.ofNat (b.acct i1).data.size) := (b.slot_spanValid (i := i1) (nd i1)).1
    rw [hSz1] at hv
    exact hv
  have hSp2 : SpanValid (b.dataPtr 2) ReceiptCheckpoint.size := by
    have hv : SpanValid (b.dataPtr 2) (UInt64.ofNat (b.acct i2).data.size) := (b.slot_spanValid (i := i2) (nd i2)).1
    rw [hSz2] at hv
    exact hv
  have hPostAgree (i : Fin 8) (ndi : b.nonDup i = true) (h4 : i ≠ i4) (h5 : i ≠ i5)
      (w : UInt64) (hw : w.toNat ≤ (b.acct i).data.size) (hSp : SpanValid (b.dataPtr i.val) w) :
      ∀ x, inSpan (b.dataPtr i.val) w x → sPost.mem x = mid.mem x := fun x hx => by
    have hD4 := slots_disjoint (slot_data_span (b := b) (i := i) ndi (w := w) (by omega))
      (slot_data_subspan (b := b) (i := i4) (nd i4) (off := 36) (w := 8) (by rw [hSz4]
                                                                             decide)) h4 ndi (nd i4)
    have hD5 := slots_disjoint (slot_data_span (b := b) (i := i) ndi (w := w) (by omega))
      (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by rw [hSz5]
                                                                             decide)) h5 ndi (nd i5)
    exact hPost.memory x fun hOr => hOr.elim (by have := hSp.1
                                                 unfold inSpan at hx
                                                 omega) fun hM => hM.elim
      (fun hA => by dsimp only [TxSlotBundle.dataPtr] at hx hD4
                    unfold spansDisjoint at hD4
                    unfold inSpan at hx hA
                    omega)
      (fun hB => by dsimp only [TxSlotBundle.dataPtr] at hx hD5
                    unfold spansDisjoint at hD5
                    unfold inSpan at hx hB
                    omega)
  have hChkCommit : chkRecord (commitTx c metas [ownerKey] sPost) chkKey =
      { chkRecord c chkKey with hasClaimed := 1 } := by
    have hSzOld : kOld.data.size = ReceiptCheckpoint.size.toNat := by simpa [Chain.acctOrEmpty, hkOld] using hK.size
    change (commitTx c metas [ownerKey] sPost).accts chkKey = some kNew at hkNew
    unfold chkRecord Chain.acctOrEmpty
    rw [hkNew]
    let ck : TypedStructCodec ReceiptCheckpoint := svm_codec ReceiptCheckpoint
    have hCkSz : ck.size.toNat = ReceiptCheckpoint.size.toNat := rfl
    refine (ck.readBytes_eq hSp2 fun k hk => hkByte k (by omega)).trans ?_
    exact (ReceiptCheckpoint.read_eq_of_mem_agree (s1 := sPost) (s2 := mid) hSp2 fun x hx =>
      hPostAgree i2 (nd i2) (by decide) (by decide) ReceiptCheckpoint.size (by rw [hSz2]
                                                                               decide) hSp2 x hx).symm.trans hChkMid
  have hPoolCommit : poolRecord (commitTx c metas [ownerKey] sPost) cfg.poolKey =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } := by
    have hSzOld : pOld.data.size = EpochPool.size.toNat := by simpa [Chain.acctOrEmpty, hpOld] using hP.size
    change (commitTx c metas [ownerKey] sPost).accts cfg.poolKey = some pNew at hpNew
    unfold poolRecord Chain.acctOrEmpty
    rw [hpNew]
    let cp : TypedStructCodec EpochPool := svm_codec EpochPool
    have hCpSz : cp.size.toNat = EpochPool.size.toNat := rfl
    refine (cp.readBytes_eq hSp1 fun k hk => hpByte k (by omega)).trans ?_
    exact (EpochPool.read_eq_of_mem_agree (s1 := sPost) (s2 := mid) hSp1 fun x hx =>
      hPostAgree i1 (nd i1) (by decide) (by decide) EpochPool.size (by rw [hSz1]
                                                                       decide) hSp1 x hx).symm.trans hPoolMid
  have hSupMid : mid.readU64 (b.dataPtr 4 + UInt64.ofNat 36) = splMintSupply c cfg.mintKey :=
    mid2_dataU64_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2
      (wi := 170) (by rw [hSz4]
                      decide) 36 (by decide) hFrMid
  have hBalMid : mid.readU64 (b.dataPtr 5 + UInt64.ofNat 64) = splTokenAmount c destTokKey :=
    mid2_dataU64_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2
      (wi := 253) (by rw [hSz5]
                      decide) 64 (by decide) hFrMid
  have hMOldSz : mOld.data.size = 82 := by simpa [Chain.acctOrEmpty, hmOld] using hM.size
  have hSupCommit : (splMintSupply (commitTx c metas [ownerKey] sPost) cfg.mintKey).toNat =
      (splMintSupply c cfg.mintKey).toNat + payout.toNat := by
    change (commitTx c metas [ownerKey] sPost).accts cfg.mintKey = some mNew at hmNew
    unfold splMintSupply Chain.acctOrEmpty
    rw [hmNew, hmU64 36 (by omega), show sPost.readU64 (b.dataPtr 4 + UInt64.ofNat 36) =
      mid.readU64 (b.dataPtr 4 + UInt64.ofNat 36) + payout from hPost.mintSupply, hSupMid]
    exact u64_add_toNat_noWrap hSupFit
  have hDstCommit : (splTokenAmount (commitTx c metas [ownerKey] sPost) destTokKey).toNat =
      (splTokenAmount c destTokKey).toNat + payout.toNat := by
    have hDOldSz : dOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hdOld] using hD.size
    change (commitTx c metas [ownerKey] sPost).accts destTokKey = some dNew at hdNew
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hdNew, hdU64 64 (by omega), show sPost.readU64 (b.dataPtr 5 + UInt64.ofNat 64) =
      mid.readU64 (b.dataPtr 5 + UInt64.ofNat 64) + payout from hPost.destBalance, hBalMid]
    exact u64_add_toNat_noWrap hDstFit
  have hMintLive' : IncMintLive cfg (commitTx c metas [ownerKey] sPost) :=
    incMintLive_after_mintTo b (nd i4) (nd i5) hM hD hPost.memory hInp.mintAuthOpt
      (hInp.mintAuth.trans hAuthKey) hInp.mintInitialized hmOld hmNew hmOwn hmSz hmByte hmU32 hmPk
  have hUntouched : ∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey →
      (commitTx c metas [ownerKey] sPost).accts k = c.accts k := fun k h1 h2 h4 h5 =>
    commitTx_not_writable_eq c metas [ownerKey] sPost (claim_metaRO h1 h2 h4 h5)
  exact ⟨sPost, hHandle, hDisp, hExec, hChkCommit, hPoolCommit, hSupCommit, hDstCommit,
    hMintLive', hUntouched⟩

/-- **Constructive `ClaimEpoch` and `IncentivesModule.dispatch` Liveness**. -/
theorem inc_dispatch_claimEpoch_exists {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c)
    (hK : IncChkLive cfg chkKey ownerKey c) (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey) (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat) (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hPayoutFit : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hCapOk : (poolRecord c cfg.poolKey).totalMinted.toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64) :
    let metas := claimMetas cfg chkKey ownerKey destTokKey
    let s0 := serializeTx c metas [ownerKey] claimIx cfg.incProg
    let payout : UInt64 := UInt64.ofNat
      ((chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    ∃ sPost,
      handleClaimEpoch ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = c' ∧
      payout.toNat = (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ∧
      chkRecord c' chkKey = { chkRecord c chkKey with hasClaimed := 1 } ∧
      poolRecord c' cfg.poolKey =
        { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } ∧
      (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount c' destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat ∧
      IncMintLive cfg c' ∧
      (∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey → c'.accts k = c.accts k) := by
  obtain ⟨mid, hPre, hPayNat, hMeta, hFrMid, hChkMid, hPoolMid⟩ :=
    claimPrefix_succeeds hC hP hK hM hD hDist hSz hSlot hUncl hScPos hTotPos hCapPos hPayoutFit hCapOk
  have hInp := claimMintInputs hC hP hK hM hD hDist hSz (hPayNat.symm ▸ hSupFit)
    (hPayNat.symm ▸ hDstFit) hMeta hFrMid
  obtain ⟨sPost, hH, hDsp, hEx, hChk, hPl, hSup, hDst, hML, hUn⟩ :=
    claim_of_bundle (claimBundle hC hP hK hM hD hDist hSz)
      (claimBundle_nonDup hC hP hK hM hD hDist hSz) hWf hP hK hM hD (hPayNat.symm ▸ hSupFit)
      (hPayNat.symm ▸ hDstFit) hPre hMeta hFrMid hChkMid hPoolMid hInp
  exact ⟨sPost, hH, hDsp, hEx, hPayNat, hChk, hPl, hSup, hDst, hML, hUn⟩

end Percolator.Verify.TypedIncClaimExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimExists."
