import Percolator.Verify.TypedIncClaimPrefixAux

/-!
# Constructive `IncentivesModule.claimPrefix` Execution

Proves `claimPrefix_succeeds`: on the canonical 8-account `ClaimEpoch` bundle (`claimBundle`),
compiled `IncentivesModule.claimPrefix` succeeds with exact `payout = score * cap / totalScore`,
updates `chk.hasClaimed := 1` and `pool.totalMinted := minted + payout`, preserves all runtime
CPI fields (`ClaimMidMeta`), and leaves all other account memory untouched (`claimPrefixWrites`).
-/

namespace Percolator.Verify.TypedIncClaimPrefix

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimPrefixAux

private theorem claimPrefix_eval {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey}
    {c : Chain}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hCfgRec : IncentiveConfig.read b.sPre (b.dataPtr 0) = cfgRecord c cfg.cfgKey)
    (hPoolRec : EpochPool.read b.sPre (b.dataPtr 1) = poolRecord c cfg.poolKey)
    (hChkRec : ReceiptCheckpoint.read b.sPre (b.dataPtr 2) = chkRecord c chkKey)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    {sClk sMd : SvmState} {es ee co payout : UInt64}
    (hClk : getClockSlot b.sPre = .ok b.sPre.slot sClk)
    (hCoOk : claimOpenSlot (cfgRecord c cfg.cfgKey).genesisSlot
      (cfgRecord c cfg.cfgKey).epochLenSlots cfg.epoch sClk = .ok (es, ee, co) sClk)
    (hCoNat : co.toNat = claimOpenSlotNat (cfgRecord c cfg.cfgKey).genesisSlot.toNat
      (cfgRecord c cfg.cfgKey).epochLenSlots.toNat cfg.epoch.toNat)
    (hMd : Math.mulDiv64 (chkRecord c chkKey).epochScore (poolRecord c cfg.poolKey).epochMintCap
      (poolRecord c cfg.poolKey).totalScore sClk = .ok payout sMd)
    (hAddOk : checkedAdd64 (poolRecord c cfg.poolKey).totalMinted payout sMd =
      .ok ((poolRecord c cfg.poolKey).totalMinted + payout) sMd)
    (hNewLeCap : (poolRecord c cfg.poolKey).totalMinted + payout ≤ (poolRecord c cfg.poolKey).epochMintCap) :
    let s1 := sMd.writeU8 (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1
    let mid := s1.writeU64 (b.dataPtr 1 + EpochPool.totalMintedOff)
      ((poolRecord c cfg.poolKey).totalMinted + payout)
    claimPrefix ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 7, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, payout,
        AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid := by
  intro s1 mid
  have hNext := (nextCursor_chain_ok b).1
  have hBump : b.sPre.readU8 (b.dataPtr 0 + IncentiveConfig.pdaBumpOff) = cfg.bump := by
    simpa [IncentiveConfig.read, SvmState.readU8] using
      (congrArg IncentiveConfig.pdaBump hCfgRec).trans hC.bump
  have hSig3 : AccountView.isSigner (b.slotPtr 3) b.sPre = .ok true b.sPre := by
    have h : AccountView.isSigner (b.slotPtr 3) b.sPre = .ok (decide (b.key 3 ∈ [ownerKey])) b.sPre :=
      (slotHeader b (i := (3 : Fin 8)) (nd 3)).isSigner
    rw [show b.key 3 = ownerKey from rfl] at h
    simpa using h
  have hWrt1 : AccountView.isWritable (b.slotPtr 1) b.sPre = .ok true b.sPre := by
    have h := (slotHeader b (i := 1) (nd 1)).isWritable
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable, claimMetas, mkMetas] using h
  have hWrt2 : AccountView.isWritable (b.slotPtr 2) b.sPre = .ok true b.sPre := by
    have h := (slotHeader b (i := 2) (nd 2)).isWritable
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable, claimMetas, mkMetas] using h
  unfold claimPrefix
  apply bind_step (parseIxOnly_ok b)
  apply req_step (by simp [claimMetas_length])
  apply bind_step (hNext 0 (by decide))
  apply bind_step (hNext 1 (by decide))
  apply bind_step (hNext 2 (by decide))
  apply bind_step (hNext 3 (by decide))
  apply bind_step (hNext 4 (by decide))
  apply bind_step (hNext 5 (by decide))
  apply bind_step (hNext 6 (by decide))
  apply bind_step (checkRec_bundle b (i := 0) (nd 0) hC.ownerProg hC.size (by decide) hC.magic)
  apply bind_step (checkRec_bundle b (i := 1) (nd 1) hP.ownerProg hP.size (by decide) hP.magic)
  apply bind_step (checkRec_bundle b (i := 2) (nd 2) hK.ownerProg hK.size (by decide) hK.magic)
  apply bind_step (requireNonDup_bundle b (i := 3) (nd 3) IErr.badParams)
  apply bind_step (requireNonDup_bundle b (i := 4) (nd 4) IErr.badParams)
  apply bind_step (requireNonDup_bundle b (i := 5) (nd 5) IErr.badParams)
  apply bind_step (requireNonDup_bundle b (i := 6) (nd 6) IErr.badParams)
  apply bind_step (requireNonDup_bundle b (i := 7) (nd 7) IErr.badParams)
  apply bind_step hSig3
  apply req_step rfl
  apply bind_step hWrt1
  apply req_step rfl
  apply bind_step hWrt2
  apply req_step rfl
  apply bind_step (checkTokenProg_bundle b (i := 7) (nd 7) rfl)
  apply bind_step (requirePubkey_ok (by
    have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
      (slotHeader b (i := 0) (nd 0)).key
    simpa [EpochPool.read, TxSlotBundle.dataPtr] using
      (congrArg EpochPool.cfg hPoolRec).trans (hP.cfgMatch.trans hk.symm)))
  apply bind_step (requirePubkey_ok (by
    have hT1 := (congrArg EpochPool.target hPoolRec).trans hP.targetMatch
    have hT2 := (congrArg ReceiptCheckpoint.target hChkRec).trans hK.targetMatch
    simpa [EpochPool.read, ReceiptCheckpoint.read, TxSlotBundle.dataPtr] using hT1.trans hT2.symm))
  apply bind_step (requirePubkey_ok (by
    have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
      (slotHeader b (i := 0) (nd 0)).key
    simpa [ReceiptCheckpoint.read, TxSlotBundle.dataPtr] using
      (congrArg ReceiptCheckpoint.cfg hChkRec).trans (hK.cfgMatch.trans hk.symm)))
  apply bind_step (requirePubkey_ok (by
    have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = ownerKey :=
      (slotHeader b (i := 3) (nd 3)).key
    simpa [ReceiptCheckpoint.read, TxSlotBundle.dataPtr] using
      (congrArg ReceiptCheckpoint.owner hChkRec).trans (hK.ownerMatch.trans hk.symm)))
  apply bind_step (requirePubkey_ok (by
    have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = cfg.mintKey :=
      (slotHeader b (i := 4) (nd 4)).key
    simpa [IncentiveConfig.read, TxSlotBundle.dataPtr] using
      (congrArg IncentiveConfig.mint hCfgRec).trans (hC.mint.trans hk.symm)))
  apply bind_step (show EpochPool.get_epoch (b.dataPtr 1) b.sPre = .ok (poolRecord c cfg.poolKey).epoch b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epoch hPoolRec))
  apply bind_step (show EpochPool.get_epochMintCap (b.dataPtr 1) b.sPre =
    .ok (poolRecord c cfg.poolKey).epochMintCap b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epochMintCap hPoolRec))
  apply bind_step (show EpochPool.get_totalScore (b.dataPtr 1) b.sPre =
    .ok (poolRecord c cfg.poolKey).totalScore b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.totalScore hPoolRec))
  apply bind_step (show EpochPool.get_totalMinted (b.dataPtr 1) b.sPre =
    .ok (poolRecord c cfg.poolKey).totalMinted b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.totalMinted hPoolRec))
  apply bind_step (show ReceiptCheckpoint.get_lastEpoch (b.dataPtr 2) b.sPre =
    .ok (chkRecord c chkKey).lastEpoch b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.lastEpoch hChkRec))
  apply bind_step (show ReceiptCheckpoint.get_hasClaimed (b.dataPtr 2) b.sPre =
    .ok (chkRecord c chkKey).hasClaimed b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.hasClaimed hChkRec))
  apply bind_step (show ReceiptCheckpoint.get_epochScore (b.dataPtr 2) b.sPre =
    .ok (chkRecord c chkKey).epochScore b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.epochScore hChkRec))
  apply bind_step (show IncentiveConfig.get_epochLenSlots (b.dataPtr 0) b.sPre =
    .ok (cfgRecord c cfg.cfgKey).epochLenSlots b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.epochLenSlots hCfgRec))
  apply bind_step (show IncentiveConfig.get_genesisSlot (b.dataPtr 0) b.sPre =
    .ok (cfgRecord c cfg.cfgKey).genesisSlot b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.genesisSlot hCfgRec))
  apply bind_step (show IncentiveConfig.get_terminalEpochMint (b.dataPtr 0) b.sPre =
    .ok (cfgRecord c cfg.cfgKey).terminalEpochMint b.sPre
    from congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.terminalEpochMint hCfgRec))
  apply bind_step (show IncentiveConfig.get_pdaBump (b.dataPtr 0) b.sPre = .ok cfg.bump b.sPre from
    congrArg (SvmStep.ok · b.sPre) hBump)
  apply bind_step hClk
  apply bind_step (by
    rw [hP.epochMatch]
    exact hCoOk)
  apply req_step (by
    have hGe : co ≤ b.sPre.slot := UInt64.le_iff_toNat_le.mpr (by
      rw [hCoNat]
      exact hSlot)
    exact decide_eq_true hGe)
  apply req_step (by simp [hK.epochMatch, hP.epochMatch, hUncl])
  apply req_step (by
    have h1 : decide ((chkRecord c chkKey).epochScore > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hScPos)
    have h2 : decide ((poolRecord c cfg.poolKey).totalScore > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hTotPos)
    have h3 : decide ((poolRecord c cfg.poolKey).epochMintCap > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hCapPos)
    simp only [h1, h2, h3, Bool.and_self])
  apply req_step (decide_eq_true (UInt64.le_iff_toNat_le.mpr hP.capLeTerminal))
  apply bind_step hMd
  apply bind_step hAddOk
  apply req_step (decide_eq_true hNewLeCap)
  apply bind_step (rfl : ReceiptCheckpoint.set_hasClaimed (b.dataPtr 2) 1 sMd = .ok () s1)
  apply bind_step (rfl : EpochPool.set_totalMinted (b.dataPtr 1)
    ((poolRecord c cfg.poolKey).totalMinted + payout) s1 = .ok () mid)
  rfl

private theorem claimPrefix_of_bundle {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey}
    {c : Chain}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hPayoutFit : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hCapOk : (poolRecord c cfg.poolKey).totalMinted.toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat) :
    let score := (chkRecord c chkKey).epochScore
    let cap := (poolRecord c cfg.poolKey).epochMintCap
    let tot := (poolRecord c cfg.poolKey).totalScore
    let payout : UInt64 := UInt64.ofNat (score.toNat * cap.toNat / tot.toNat)
    ∃ mid,
      claimPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 7, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, payout,
          AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid ∧
      payout.toNat = score.toNat * cap.toNat / tot.toNat ∧
      ClaimMidMeta b.sPre mid ∧
      MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)) ∧
      ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } ∧
      EpochPool.read mid (b.dataPtr 1) =
        { poolRecord c cfg.poolKey with
          totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } := by
  intro score cap tot payout
  have hCfgRec : IncentiveConfig.read b.sPre (b.dataPtr 0) = cfgRecord c cfg.cfgKey :=
    readStruct b (i := 0) (nd 0) (svm_codec IncentiveConfig) (Nat.le_of_eq hC.size.symm)
  have hPoolRec : EpochPool.read b.sPre (b.dataPtr 1) = poolRecord c cfg.poolKey :=
    readStruct b (i := 1) (nd 1) (svm_codec EpochPool) (Nat.le_of_eq hP.size.symm)
  have hChkRec : ReceiptCheckpoint.read b.sPre (b.dataPtr 2) = chkRecord c chkKey :=
    readStruct b (i := 2) (nd 2) (svm_codec ReceiptCheckpoint) (Nat.le_of_eq hK.size.symm)
  obtain ⟨sClk, hClk, hClkSp, hClkH, hClkTx, hClkCp, hClkPr, hClkBs, hClkLk, hClkFr⟩ :=
    getClockSlot_meta b.sPre rfl
  obtain ⟨es, ee, co, hCoOk, hCoNat⟩ := claimOpenSlot_ok (s := sClk) (by
    simpa [cfgClaimOpenSlot, hP.epochMatch] using hC.claimOpenFit)
  have hPayNat : payout.toNat = score.toNat * cap.toNat / tot.toNat := UInt64.toNat_ofNat_of_lt' hPayoutFit
  have hTotNe : tot ≠ 0 := fun h0 => Nat.ne_of_gt hTotPos (congrArg UInt64.toNat h0)
  have hClkRoom : StackRoom sClk 8 := by
    rw [StackRoom, hClkSp]
    exact ⟨by decide, by decide⟩
  obtain ⟨q, sMd, hMd, hQNat, _, hMdSt, hMdOut, _⟩ :=
    mulDiv64_succeeds_full score cap tot sClk hTotNe hPayoutFit hClkRoom
  have hQEq : q = payout := UInt64.toNat_inj.mp (hQNat.trans hPayNat.symm)
  subst hQEq
  have hAddFit : (poolRecord c cfg.poolKey).totalMinted.toNat + payout.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (hPayNat ▸ hCapOk) cap.toNat_lt
  have hAddOk : checkedAdd64 (poolRecord c cfg.poolKey).totalMinted payout sMd =
      .ok ((poolRecord c cfg.poolKey).totalMinted + payout) sMd :=
    (checkedAdd64_ok_iff ..).mpr ⟨hAddFit, rfl, u64_add_toNat_noWrap hAddFit, rfl⟩
  have hNewLeCap : (poolRecord c cfg.poolKey).totalMinted + payout ≤ cap := by
    rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap hAddFit, hPayNat]
    exact hCapOk
  have hRun := claimPrefix_eval b nd hC hP hK hCfgRec hPoolRec hChkRec hSlot hUncl hScPos hTotPos
    hCapPos hClk hCoOk hCoNat hMd hAddOk hNewLeCap
  have hFrMd : MemStackOr b.sPre sMd (fun _ => False) :=
    hClkFr.trans_same fun x hx => hMdOut x fun hLt => hx (Or.inl hLt)
  let mid := (sMd.writeU8 (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1).writeU64
    (b.dataPtr 1 + EpochPool.totalMintedOff) ((poolRecord c cfg.poolKey).totalMinted + payout)
  obtain ⟨hFrAll, hChkMid, hPoolMid⟩ :=
    claimPrefix_frame_and_reads b nd hP hK hPoolRec hChkRec (payout := payout) hFrMd
  have hMidRoom : StackRoom mid 369 := by
    have ⟨h1, h2⟩ := hMdSt
    rw [hClkSp] at h1 h2
    have hStN : (STACK_MEM_HI - 40 : UInt64).toNat = STACK_MEM_HI.toNat - 40 := by decide
    have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
    exact ⟨by change 369 ≤ sMd.stackSp.toNat
              omega, by change sMd.stackSp.toNat ≤ STACK_MEM_HI.toNat
                        omega⟩
  have hMeta : ClaimMidMeta b.sPre mid := by
    rcases mulDiv64_state_eq score cap tot payout sClk sMd hMd with rfl | rfl
    all_goals exact ⟨hMidRoom, hClkH, hClkTx, hClkCp, hClkPr, hClkBs, hClkLk⟩
  exact ⟨mid, hRun, hPayNat, hMeta, hFrAll, hChkMid, hPoolMid⟩

/-- Constructive execution of compiled `IncentivesModule.claimPrefix` on `claimBundle`. -/
theorem claimPrefix_succeeds {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hPayoutFit : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hCapOk : (poolRecord c cfg.poolKey).totalMinted.toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat) :
    let b := claimBundle hC hP hK hM hD hDist hSz
    let score := (chkRecord c chkKey).epochScore
    let cap := (poolRecord c cfg.poolKey).epochMintCap
    let tot := (poolRecord c cfg.poolKey).totalScore
    let payout : UInt64 := UInt64.ofNat (score.toNat * cap.toNat / tot.toNat)
    ∃ mid,
      claimPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 7, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, payout,
          AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid ∧
      payout.toNat = score.toNat * cap.toNat / tot.toNat ∧
      ClaimMidMeta b.sPre mid ∧
      MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)) ∧
      ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } ∧
      EpochPool.read mid (b.dataPtr 1) =
        { poolRecord c cfg.poolKey with
          totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } :=
  claimPrefix_of_bundle (claimBundle hC hP hK hM hD hDist hSz)
    (claimBundle_nonDup hC hP hK hM hD hDist hSz) hC hP hK hSlot hUncl hScPos hTotPos hCapPos
    hPayoutFit hCapOk

end Percolator.Verify.TypedIncClaimPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimPrefix."
