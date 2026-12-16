import Percolator.Verify.AbstractIncClaimCpiInputs

/-!
# Constructive `ClaimEpoch` and `IncentivesModule.dispatch` Liveness

Composes `claimPrefix_succeeds`, `claimMintInputs`, and authentic `defaultCpiHandler` SPL Token v1
PDA-signed `MintTo` (`tokenMintToSigned_exec_ok`) to prove `inc_dispatch_claimEpoch_exists`:
compiled `handleClaimEpoch` and `IncentivesModule.dispatch` succeed, never revert `capExceeded`,
update `chk.hasClaimed := 1`, `pool.totalMinted += payout`, `mint.supply += payout`, and
`destTok.amount += payout`, while preserving `IncMintLive` and all untouched chain accounts.
-/

namespace Percolator.Verify.AbstractIncClaimExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.ByteArrayReadbackTactic
open Percolator.IncentivesModule Percolator.Verify.AbstractGovUnlockLayout
open Percolator.Verify.AbstractGovUnlockPrims Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimMintCpi Percolator.Verify.AbstractIncClaimPrefix
open Percolator.Verify.AbstractIncClaimMidReads Percolator.Verify.AbstractIncClaimCpiInputs

private abbrev i0 : Fin 8 := ⟨0, by decide⟩
private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩

private theorem pubkeyToBytes_len32 (k : Pubkey) : (pubkeyToBytes k).length = 32 := by
  simp [pubkeyToBytes, u64ToLeBytes]

private theorem claim_metaRO {cfg : IncPoolCfg} {chkKey ownerKey destTokKey k : Pubkey}
    (h1 : k ≠ cfg.poolKey) (h2 : k ≠ chkKey) (h4 : k ≠ cfg.mintKey) (h5 : k ≠ destTokKey) :
    metaIsWritable (claimMetas cfg chkKey ownerKey destTokKey) k = false := by
  unfold metaIsWritable claimMetas mkMetas
  simp [Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm h5]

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
  intro metas s0 payout
  obtain ⟨mid, hPre, hPayNat, hMeta, hFrMid, hChkMid, hPoolMid⟩ :=
    claimPrefix_succeeds hC hP hK hM hD hDist hSz hSlot hUncl hScPos hTotPos hCapPos hPayoutFit hCapOk
  have hSupFit' : (splMintSupply c cfg.mintKey).toNat + payout.toNat < 2 ^ 64 := hPayNat.symm ▸ hSupFit
  have hDstFit' : (splTokenAmount c destTokKey).toNat + payout.toNat < 2 ^ 64 := hPayNat.symm ▸ hDstFit
  have hInp := claimMintInputs hC hP hK hM hD hDist hSz hSupFit' hDstFit' hMeta hFrMid
  have nd := claimBundle_nonDup hC hP hK hM hD hDist hSz
  generalize claimBundle hC hP hK hM hD hDist hSz = b at nd hPre hMeta hFrMid hChkMid hPoolMid hInp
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
  have hFrD := claimPrefix_dirty (dirty := [1, 2]) (by decide) (by decide) (nd i1) (nd i2) hSz1 hSz2 hFrMid
  have hSeedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    (mid2_reads hFrD (nd i0) (by decide) (by decide)).1
  have hAuthKey : accKey mid (b.slotPtr 6) = cfg.incAuthKey := (mid2_reads hFrD (nd i6) (by decide) (by decide)).1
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
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, claimIx_size])
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 3 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hHandle
  have hExec : executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx =
      commitTx c metas [ownerKey] sPost := by
    unfold executeChainTxn
    dsimp only
    rw [show serializeTx c metas [ownerKey] claimIx cfg.incProg = b.sPre from rfl, hDisp]
  have hPostD {dirty : List Nat} (h4 : 4 ∈ dirty) (h5 : 5 ∈ dirty) :
      MemStackOr mid sPost (b.inDirtyDataSlots dirty) :=
    mintTo_dirty h4 h5 (nd i4) (nd i5) hSz4 hSz5 hPost.memory
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 2, 4, 5]) :=
    (claimPrefix_dirty (by decide) (by decide) (nd i1) (nd i2) hSz1 hSz2 hFrMid).trans_same
      (hPostD (by decide) (by decide))
  have hRB (i : Fin 8) (hk : b.key i = cfg.poolKey ∨ b.key i = chkKey ∨ b.key i = cfg.mintKey ∨
      b.key i = destTokKey) : TxCommitFrame.SlotReadback b sPost i := by
    refine (TxCommitFrame.readback_of_header ⟨nd i, ?_⟩ (b.hdr_unchanged_of_inDirtyDataSlots hFrameAll (nd i))).1
    rcases hk with h | h | h | h
    all_goals
      rw [h]
      simp [metaIsWritable, claimMetas, mkMetas]
  have hClean (i : Fin 8) (hi : i.val ∉ [4, 5]) := And.intro (b.slot_spanValid (nd i)).1
    (b.slot_unchanged_of_memStackOr ((hPostD (dirty := [4, 5]) (by decide) (by decide)).weaken
      fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (nd i) hi).2
  have hChkCommit : chkRecord (commitTx c metas [ownerKey] sPost) chkKey =
      { chkRecord c chkKey with hasClaimed := 1 } := by
    have h2 := hClean i2 (by decide)
    rw [hSz2] at h2
    exact ((hRB i2 (Or.inr (Or.inl rfl))).readStruct (svm_codec ReceiptCheckpoint) (Nat.le_of_eq hSz2.symm)).trans
      ((ReceiptCheckpoint.read_eq_of_mem_agree h2.1 h2.2).trans hChkMid)
  have hPoolCommit : poolRecord (commitTx c metas [ownerKey] sPost) cfg.poolKey =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } := by
    have h1 := hClean i1 (by decide)
    rw [hSz1] at h1
    exact ((hRB i1 (Or.inl rfl)).readStruct (svm_codec EpochPool) (Nat.le_of_eq hSz1.symm)).trans
      ((EpochPool.read_eq_of_mem_agree h1.1 h1.2).trans hPoolMid)
  have hR4 := hRB i4 (Or.inr (Or.inr (Or.inl rfl)))
  have hSupMid := (mid2_reads hFrD (nd i4) (by decide) (by decide)).2.2.2.2.2.2.1 36 (by omega)
  have hBalMid := (mid2_reads hFrD (nd i5) (by decide) (by decide)).2.2.2.2.2.2.1 64 (by omega)
  have hSupCommit : (splMintSupply (commitTx c metas [ownerKey] sPost) cfg.mintKey).toNat =
      (splMintSupply c cfg.mintKey).toNat + payout.toNat :=
    (congrArg UInt64.toNat ((slotReadback_readU64 hR4 (off := 36) (by omega)).trans
      (hPost.mintSupply.trans (congrArg (· + payout) hSupMid)))).trans (u64_add_toNat_noWrap hSupFit')
  have hDstCommit : (splTokenAmount (commitTx c metas [ownerKey] sPost) destTokKey).toNat =
      (splTokenAmount c destTokKey).toNat + payout.toNat :=
    (congrArg UInt64.toNat ((slotReadback_readU64 (hRB i5 (Or.inr (Or.inr (Or.inr rfl)))) (off := 64)
      (by omega)).trans (hPost.destBalance.trans (congrArg (· + payout) hBalMid)))).trans
      (u64_add_toNat_noWrap hDstFit')
  have hMintLive' : IncMintLive cfg (commitTx c metas [ownerKey] sPost) :=
    incMintLive_commit b (nd i4) (nd i5) hM hD hPost.memory hInp.mintAuthOpt
      (hInp.mintAuth.trans hAuthKey) hInp.mintInitialized hR4
  have hUntouched : ∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey →
      (commitTx c metas [ownerKey] sPost).accts k = c.accts k := fun k h1 h2 h4 h5 =>
    commitTx_not_writable_eq c metas [ownerKey] sPost (claim_metaRO h1 h2 h4 h5)
  exact ⟨sPost, hHandle, hDisp, hExec, hPayNat, hChkCommit, hPoolCommit, hSupCommit, hDstCommit,
    hMintLive', hUntouched⟩

end Percolator.Verify.AbstractIncClaimExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimExists."
