import Percolator.Verify.TypedIncClaimTrace
import Percolator.Verify.TypedIncClaimExists

/-!
# End-to-End Reachable Claim Liveness & Two-LP Story Theorem (Issue #156)

Composes the compiled-trace master invariant (`inc_pool_trace_inv`, covering all 9 opcodes of
`IncentivesModule.dispatch` from pool birth) with constructive `ClaimEpoch` liveness
(`inc_dispatch_claimEpoch_exists`, with authentic SPL Token `MintTo` CPI under `defaultCpiHandler`):

1. `inc_reachable_claim_liveness`: in ANY reachable chain state from pool birth, any live unclaimed
   checkpoint with positive score at `slot ≥ claimOpenSlot` is GUARANTEED to succeed under real
   compiled `handleClaimEpoch` and `IncentivesModule.dispatch` — with ZERO circular
   `totalMinted + payout ≤ cap` premise.
2. `inc_two_lp_claim_liveness_story`: starting from pool birth and an arbitrary compiled trace where
   LP A and LP B both hold positive unclaimed scores in epoch `cfg.epoch`, LP A claims via real
   compiled `IncentivesModule.dispatch` (`c → cA`) and THEN LP B's claim (`cA → cB`) is GUARANTEED
   to succeed with exact `payoutB = scoreB * cap / totalScore`, never hitting `capExceeded`.
-/

namespace Percolator.Verify.TypedIncClaimStory

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedIncClaimExists
open Percolator.Verify.TypedIncClaimTrace

private theorem nodup_claimMetas_ne {cfg : IncPoolCfg} {chk owner dest : Pubkey}
    (hDist : ClaimKeysDistinct cfg chk owner dest) :
    (chk ≠ cfg.poolKey ∧ chk ≠ cfg.mintKey) ∧
    (dest ≠ cfg.poolKey ∧ dest ≠ cfg.mintKey) ∧
    (owner ≠ cfg.poolKey ∧ owner ≠ cfg.mintKey) ∧
    (cfg.incAuthKey ≠ cfg.poolKey ∧ cfg.incAuthKey ≠ chk ∧
      cfg.incAuthKey ≠ cfg.mintKey ∧ cfg.incAuthKey ≠ dest) ∧
    (splTokenProgId ≠ cfg.poolKey ∧ splTokenProgId ≠ chk ∧
      splTokenProgId ≠ cfg.mintKey ∧ splTokenProgId ≠ dest) := by
  unfold ClaimKeysDistinct claimMetas mkMetas at hDist
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hDist
  obtain ⟨⟨_, _, _, _, _, _, _⟩,
    ⟨hPC, hPO, hPM, hPD, hPA, hPT⟩,
    ⟨_, hCM, hCD, hCA, hCT⟩,
    ⟨hOM, _, hOA, hOT⟩,
    ⟨hMD, hMA, hMT⟩,
    ⟨hDA, hDT⟩, _, _⟩ := hDist
  exact ⟨⟨Ne.symm hPC, hCM⟩, ⟨Ne.symm hPD, Ne.symm hMD⟩, ⟨Ne.symm hPO, hOM⟩,
    ⟨Ne.symm hPA, Ne.symm hCA, Ne.symm hMA, Ne.symm hDA⟩,
    ⟨Ne.symm hPT, Ne.symm hCT, Ne.symm hMT, Ne.symm hDT⟩⟩

/-- **Non-Circular Reachable Claim Liveness**:
    From pool birth `IncPoolBirth cfg c0` and ANY compiled trace `IncPoolTrace cfg c0 c` across
    all 9 opcodes of `IncentivesModule.dispatch`, monotonic slot ticks, and external transactions,
    any live unclaimed checkpoint `chkKey` with positive score at `slot ≥ claimOpenSlot` succeeds
    under real compiled `handleClaimEpoch` and `IncentivesModule.dispatch` (with authentic SPL Token
    `MintTo` CPI and canonical `tryFindPda` authority), crediting exact `score * cap / totalScore`
    and extending the compiled trace. No `totalMinted + payout ≤ cap` premise is assumed. -/
theorem inc_reachable_claim_liveness {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey}
    {c0 c : Chain} (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c)
    (hK : IncChkLive cfg chkKey ownerKey c) (hM : IncMintLive cfg c)
    (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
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
      IncPoolTrace cfg c0 c' ∧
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
  obtain ⟨keys, cs, inv⟩ := inc_pool_trace_inv hBirth hTrace
  obtain ⟨hScLeTot, hCapOk⟩ := inv.unclaimed_fits_cap hK.to_isLiveChkFor hUncl
  have hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat := Nat.lt_of_lt_of_le hScPos hScLeTot
  have hPayLeCap : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hScLeTot)
  have hPayoutFit : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hPayLeCap (poolRecord c cfg.poolKey).epochMintCap.toNat_lt
  obtain ⟨sPost, hH, hDisp, hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩ :=
    inc_dispatch_claimEpoch_exists hBirth.wf inv.cfgLive inv.poolLive hK hM hD hDist hSz
      hSlot hUncl hScPos hTotPos hCapPos hPayoutFit hCapOk hSupFit hDstFit
  have hTrace' : IncPoolTrace cfg c0 (commitTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost) :=
    IncPoolTrace.step hTrace (IncPoolStep.incDispatch _ _ _ _
      (claimBounds inv.cfgLive inv.poolLive hK hM hD hSz) hDisp)
  exact ⟨sPost, hH, hDisp, hTrace', hExec, hPayNat, hChk, hPool, hSup, hDst, hML, hUn⟩

/-- **Headline Two-LP Claim Liveness Story (Issue #156)**:
    Starting from pool birth `IncPoolBirth cfg c0` and ANY compiled trace `IncPoolTrace cfg c0 c`
    over all 9 opcodes of `IncentivesModule.dispatch` where two distinct LPs (`chkA ≠ chkB`,
    distinct owners `ownerA ≠ ownerB`, with destination accounts owned by `ownerA` and `ownerB`)
    hold positive unclaimed scores in epoch `cfg.epoch` and claims are open (`slot ≥ claimOpenSlot`):
    1. `scoreA + scoreB ≤ totalScore` and `totalMinted + payoutA + payoutB ≤ epochMintCap` are
       derived from the compiled-trace invariant (zero circularity).
    2. LP A claims via real compiled `IncentivesModule.dispatch` (`c → cA`), receiving exact
       `payoutA = scoreA * cap / totalScore`.
    3. LP B THEN claims via real compiled `IncentivesModule.dispatch` (`cA → cB`), GUARANTEED to
       succeed without hitting `capExceeded`, receiving exact `payoutB = scoreB * cap / totalScore`,
       with `totalMinted = minted + payoutA + payoutB ≤ epochMintCap`. -/
theorem inc_two_lp_claim_liveness_story {cfg : IncPoolCfg}
    {chkA ownerA destA chkB ownerB destB : Pubkey} {c0 c : Chain}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c)
    (hChkNe : chkA ≠ chkB)
    (hOwnerNe : ownerA ≠ ownerB)
    (hKA : IncChkLive cfg chkA ownerA c) (hKB : IncChkLive cfg chkB ownerB c)
    (hM : IncMintLive cfg c)
    (hDA : IncDestTokenLive cfg destA c) (hDB : IncDestTokenLive cfg destB c)
    (hDestOwnA : splTokenOwner c destA = ownerA) (hDestOwnB : splTokenOwner c destB = ownerB)
    (hDistA : ClaimKeysDistinct cfg chkA ownerA destA)
    (hDistB : ClaimKeysDistinct cfg chkB ownerB destB)
    (hCross : chkB ≠ destA ∧ destB ≠ chkA ∧ destB ≠ destA ∧ ownerB ≠ chkA ∧ ownerB ≠ destA)
    (hSzA : ClaimSizeBounds cfg ownerA c) (hSzB : ClaimSizeBounds cfg ownerB c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat)
    (hUA : (chkRecord c chkA).hasClaimed = 0) (hUB : (chkRecord c chkB).hasClaimed = 0)
    (hScA : 0 < (chkRecord c chkA).epochScore.toNat) (hScB : 0 < (chkRecord c chkB).epochScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat +
      (chkRecord c chkA).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat +
      (chkRecord c chkB).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFitA : (splTokenAmount c destA).toNat +
      (chkRecord c chkA).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFitB : (splTokenAmount c destB).toNat +
      (chkRecord c chkB).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64) :
    let sA := (chkRecord c chkA).epochScore.toNat
    let sB := (chkRecord c chkB).epochScore.toNat
    let cap := (poolRecord c cfg.poolKey).epochMintCap.toNat
    let tot := (poolRecord c cfg.poolKey).totalScore.toNat
    let payA := UInt64.ofNat (sA * cap / tot)
    let payB := UInt64.ofNat (sB * cap / tot)
    let metasA := claimMetas cfg chkA ownerA destA
    let metasB := claimMetas cfg chkB ownerB destB
    ownerA ≠ ownerB ∧
    splTokenOwner c destA = ownerA ∧
    splTokenOwner c destB = ownerB ∧
    sA + sB ≤ tot ∧
    (poolRecord c cfg.poolKey).totalMinted.toNat + sA * cap / tot + sB * cap / tot ≤ cap ∧
    ∃ sPostA,
      handleClaimEpoch ACC_MEM_LO (serializeTx c metasA [ownerA] claimIx cfg.incProg) = .ok () sPostA ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metasA [ownerA] claimIx cfg.incProg) = .ok () sPostA ∧
      let cA := commitTx c metasA [ownerA] sPostA
      IncPoolTrace cfg c0 cA ∧
      payA.toNat = sA * cap / tot ∧
      chkRecord cA chkA = { chkRecord c chkA with hasClaimed := 1 } ∧
      (splTokenAmount cA destA).toNat = (splTokenAmount c destA).toNat + payA.toNat ∧
      ∃ sPostB,
        handleClaimEpoch ACC_MEM_LO (serializeTx cA metasB [ownerB] claimIx cfg.incProg) = .ok () sPostB ∧
        IncentivesModule.dispatch ACC_MEM_LO (serializeTx cA metasB [ownerB] claimIx cfg.incProg) = .ok () sPostB ∧
        let cB := commitTx cA metasB [ownerB] sPostB
        IncPoolTrace cfg c0 cB ∧
        payB.toNat = sB * cap / tot ∧
        chkRecord cB chkB = { chkRecord c chkB with hasClaimed := 1 } ∧
        (poolRecord cB cfg.poolKey).totalMinted.toNat =
          (poolRecord c cfg.poolKey).totalMinted.toNat + payA.toNat + payB.toNat ∧
        (poolRecord cB cfg.poolKey).totalMinted.toNat ≤ cap ∧
        (splMintSupply cB cfg.mintKey).toNat =
          (splMintSupply c cfg.mintKey).toNat + payA.toNat + payB.toNat ∧
        (splTokenAmount cB destB).toNat = (splTokenAmount c destB).toNat + payB.toNat := by
  obtain ⟨hTwoSc, hTwoCap⟩ := inc_pool_trace_two_unclaimed_fit_cap hBirth hTrace hChkNe
    hKA.to_isLiveChkFor hKB.to_isLiveChkFor hUA hUB
  obtain ⟨sPostA, hHA, hDispA, hTraceA, _, hPayANat, hChkA, hPoolA, hSupA, hDstA, hMLA, hUnA⟩ :=
    inc_reachable_claim_liveness hBirth hTrace hKA hM hDA hDistA hSzA hSlot hUA hScA hCapPos
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSupFit) hDstFitA
  let cA := commitTx c (claimMetas cfg chkA ownerA destA) [ownerA] sPostA
  obtain ⟨_, _, _, ⟨hAP, hAC, hAM, hAD⟩, ⟨hTP, hTC, hTM, hTD⟩⟩ := nodup_claimMetas_ne hDistA
  obtain ⟨⟨hCBP, hCBM⟩, ⟨hDBP, hDBM⟩, ⟨hOBP, hOBM⟩, _, _⟩ := nodup_claimMetas_ne hDistB
  have hEqChkB : cA.accts chkB = c.accts chkB := hUnA chkB hCBP (Ne.symm hChkNe) hCBM hCross.1
  have hEqDestB : cA.accts destB = c.accts destB := hUnA destB hDBP hCross.2.1 hDBM hCross.2.2.1
  have hEqOwnB : cA.accts ownerB = c.accts ownerB := hUnA ownerB hOBP hCross.2.2.2.1 hOBM hCross.2.2.2.2
  have hEqAuth : cA.accts cfg.incAuthKey = c.accts cfg.incAuthKey := hUnA cfg.incAuthKey hAP hAC hAM hAD
  have hEqTok : cA.accts splTokenProgId = c.accts splTokenProgId := hUnA splTokenProgId hTP hTC hTM hTD
  have hEqCfg : cA.accts cfg.cfgKey = c.accts cfg.cfgKey := by
    have hD := hDistA
    unfold ClaimKeysDistinct claimMetas mkMetas at hD
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hD
    exact hUnA cfg.cfgKey hD.1.1 hD.1.2.1 hD.1.2.2.2.1 hD.1.2.2.2.2.1
  have hKBA : IncChkLive cfg chkB ownerB cA := by
    have hAo : cA.acctOrEmpty chkB = c.acctOrEmpty chkB := by simp [Chain.acctOrEmpty, hEqChkB]
    have hRec : chkRecord cA chkB = chkRecord c chkB := by simp [chkRecord, hAo]
    exact ⟨hEqChkB ▸ hKB.exists_, hAo ▸ hKB.ownerProg, hAo ▸ hKB.size,
      hRec ▸ hKB.magic, hRec ▸ hKB.cfgMatch, hRec ▸ hKB.targetMatch, hRec ▸ hKB.ownerMatch, hRec ▸ hKB.epochMatch⟩
  have hDBA : IncDestTokenLive cfg destB cA := by
    have hAo : cA.acctOrEmpty destB = c.acctOrEmpty destB := by simp [Chain.acctOrEmpty, hEqDestB]
    exact ⟨hEqDestB ▸ hDB.exists_, hAo ▸ hDB.ownerProg, hAo ▸ hDB.size, hAo ▸ hDB.mint, hAo ▸ hDB.initialized⟩
  have hSzBA : ClaimSizeBounds cfg ownerB cA :=
    ⟨by simpa [Chain.acctOrEmpty, hEqOwnB] using hSzB.ownerSize,
      by simpa [Chain.acctOrEmpty, hEqAuth] using hSzB.incAuthSize,
      by simpa [Chain.acctOrEmpty, hEqTok] using hSzB.tokProgSize⟩
  have hChkBRec : chkRecord cA chkB = chkRecord c chkB := by simp [chkRecord, Chain.acctOrEmpty, hEqChkB]
  have hSlotA : cfgClaimOpenSlot cfg cA ≤ cA.slot.toNat := by
    have hCfgRec : cfgRecord cA cfg.cfgKey = cfgRecord c cfg.cfgKey := by simp [cfgRecord, Chain.acctOrEmpty, hEqCfg]
    unfold cfgClaimOpenSlot
    rw [hCfgRec]
    exact hSlot
  have hCapA : (poolRecord cA cfg.poolKey).epochMintCap = (poolRecord c cfg.poolKey).epochMintCap := by
    rw [hPoolA]
  have hTotA : (poolRecord cA cfg.poolKey).totalScore = (poolRecord c cfg.poolKey).totalScore := by
    rw [hPoolA]
  have hDestBAmt : splTokenAmount cA destB = splTokenAmount c destB := by
    simp [splTokenAmount, Chain.acctOrEmpty, hEqDestB]
  obtain ⟨sPostB, hHB, hDispB, hTraceB, _, hPayBNat, hChkB, hPoolB, hSupB, hDstB, _, _⟩ :=
    inc_reachable_claim_liveness hBirth hTraceA hKBA hMLA hDBA hDistB hSzBA hSlotA
      (hChkBRec ▸ hUB) (hChkBRec ▸ hScB) (hCapA ▸ hCapPos)
      (by rw [hSupA, hPayANat, hChkBRec, hCapA, hTotA]
          omega)
      (by rw [hDestBAmt, hChkBRec, hCapA, hTotA]
          exact hDstFitB)
  have hPayBNat' : (UInt64.ofNat ((chkRecord c chkB).epochScore.toNat *
      (poolRecord c cfg.poolKey).epochMintCap.toNat / (poolRecord c cfg.poolKey).totalScore.toNat)).toNat =
      (chkRecord c chkB).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat := by
    rw [hChkBRec, hCapA, hTotA] at hPayBNat
    exact hPayBNat
  have hMintedA : (poolRecord cA cfg.poolKey).totalMinted.toNat =
      (poolRecord c cfg.poolKey).totalMinted.toNat +
      (UInt64.ofNat ((chkRecord c chkA).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)).toNat := by
    rw [hPoolA]
    dsimp only
    exact u64_add_toNat_noWrap (by
      have := (poolRecord c cfg.poolKey).epochMintCap.toNat_lt
      omega)
  have hMintedB : (poolRecord (commitTx cA (claimMetas cfg chkB ownerB destB) [ownerB] sPostB)
        cfg.poolKey).totalMinted.toNat =
      (poolRecord c cfg.poolKey).totalMinted.toNat +
      (UInt64.ofNat ((chkRecord c chkA).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)).toNat +
      (UInt64.ofNat ((chkRecord c chkB).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)).toNat := by
    rw [hPoolB]
    dsimp only
    rw [hChkBRec, hCapA, hTotA]
    have hFitB : (poolRecord cA cfg.poolKey).totalMinted.toNat +
        (UInt64.ofNat ((chkRecord c chkB).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
          (poolRecord c cfg.poolKey).totalScore.toNat)).toNat < 2 ^ 64 := by
      rw [hMintedA, hPayANat, hPayBNat']
      have := (poolRecord c cfg.poolKey).epochMintCap.toNat_lt
      omega
    rw [u64_add_toNat_noWrap hFitB, hMintedA]
  refine ⟨hOwnerNe, hDestOwnA, hDestOwnB, hTwoSc, hTwoCap, sPostA, hHA, hDispA, hTraceA, hPayANat, hChkA, hDstA,
    sPostB, hHB, hDispB, hTraceB, hPayBNat', hChkBRec ▸ hChkB, hMintedB,
    by rw [hMintedB, hPayANat, hPayBNat']
       omega,
    ?_, ?_⟩
  · rw [hSupB, hSupA, hChkBRec, hCapA, hTotA]
  · rw [hDstB, hDestBAmt, hChkBRec, hCapA, hTotA]

end Percolator.Verify.TypedIncClaimStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimStory."
