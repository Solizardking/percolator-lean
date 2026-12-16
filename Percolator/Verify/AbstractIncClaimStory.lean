import Percolator.Verify.AbstractIncClaimTrace
import Percolator.Verify.AbstractIncClaimExists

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

namespace Percolator.Verify.AbstractIncClaimStory

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractGovUnlockLayout
open Percolator.Verify.AbstractIncClaimMath Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame Percolator.Verify.AbstractIncClaimExists
open Percolator.Verify.AbstractIncClaimTrace

private theorem claim_keys_ne {cfg : IncPoolCfg} {chk owner dest : Pubkey}
    (hDist : ClaimKeysDistinct cfg chk owner dest) :
    (∀ k, k = cfg.cfgKey ∨ k = cfg.incAuthKey ∨ k = splTokenProgId →
      k ≠ cfg.poolKey ∧ k ≠ chk ∧ k ≠ cfg.mintKey ∧ k ≠ dest) ∧
    (∀ k, k = chk ∨ k = owner ∨ k = dest → k ≠ cfg.poolKey ∧ k ≠ cfg.mintKey) := by
  unfold ClaimKeysDistinct claimMetas mkMetas at hDist
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hDist
  grind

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
  obtain ⟨sPost, hH, hDisp, hExec, hRest⟩ :=
    inc_dispatch_claimEpoch_exists hBirth.wf inv.cfgLive inv.poolLive hK hM hD hDist hSz
      hSlot hUncl hScPos (Nat.lt_of_lt_of_le hScPos hScLeTot) hCapPos
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hScLeTot)) (UInt64.toNat_lt _))
      hCapOk hSupFit hDstFit
  exact ⟨sPost, hH, hDisp, IncPoolTrace.step hTrace (IncPoolStep.incDispatch _ _ _ _
    (claimBounds inv.cfgLive inv.poolLive hK hM hD hSz) hDisp), hExec, hRest⟩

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
  have hAo : ∀ {k}, cA.accts k = c.accts k → cA.acctOrEmpty k = c.acctOrEmpty k := fun h => by
    simp [Chain.acctOrEmpty, h]
  have hFA : ∀ k, k = cfg.cfgKey ∨ k = cfg.incAuthKey ∨ k = splTokenProgId →
      cA.acctOrEmpty k = c.acctOrEmpty k := fun k hk =>
    have h := (claim_keys_ne hDistA).1 k hk
    hAo (hUnA k h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hFB := (claim_keys_ne hDistB).2
  have hEqChkB : cA.accts chkB = c.accts chkB :=
    hUnA chkB (hFB _ (.inl rfl)).1 (Ne.symm hChkNe) (hFB _ (.inl rfl)).2 hCross.1
  have hEqDestB : cA.accts destB = c.accts destB :=
    hUnA destB (hFB _ (.inr (.inr rfl))).1 hCross.2.1 (hFB _ (.inr (.inr rfl))).2 hCross.2.2.1
  have hEqOwnB : cA.accts ownerB = c.accts ownerB :=
    hUnA ownerB (hFB _ (.inr (.inl rfl))).1 hCross.2.2.2.1 (hFB _ (.inr (.inl rfl))).2 hCross.2.2.2.2
  have hChkBRec : chkRecord cA chkB = chkRecord c chkB := by rw [chkRecord, hAo hEqChkB, chkRecord]
  have hKBA : IncChkLive cfg chkB ownerB cA :=
    ⟨hEqChkB ▸ hKB.exists_, hAo hEqChkB ▸ hKB.ownerProg, hAo hEqChkB ▸ hKB.size, hChkBRec ▸ hKB.magic,
      hChkBRec ▸ hKB.cfgMatch, hChkBRec ▸ hKB.targetMatch, hChkBRec ▸ hKB.ownerMatch, hChkBRec ▸ hKB.epochMatch⟩
  have hDBA : IncDestTokenLive cfg destB cA :=
    ⟨hEqDestB ▸ hDB.exists_, hAo hEqDestB ▸ hDB.ownerProg, hAo hEqDestB ▸ hDB.size, hAo hEqDestB ▸ hDB.mint,
      hAo hEqDestB ▸ hDB.initialized⟩
  have hSzBA : ClaimSizeBounds cfg ownerB cA :=
    ⟨hAo hEqOwnB ▸ hSzB.ownerSize, hFA _ (.inr (.inl rfl)) ▸ hSzB.incAuthSize,
      hFA _ (.inr (.inr rfl)) ▸ hSzB.tokProgSize⟩
  have hSlotA : cfgClaimOpenSlot cfg cA ≤ cA.slot.toNat := by
    rw [cfgClaimOpenSlot, cfgRecord, hFA _ (.inl rfl)]
    exact hSlot
  have hCapA : (poolRecord cA cfg.poolKey).epochMintCap = (poolRecord c cfg.poolKey).epochMintCap := by
    rw [hPoolA]
  have hTotA : (poolRecord cA cfg.poolKey).totalScore = (poolRecord c cfg.poolKey).totalScore := by
    rw [hPoolA]
  have hDestBAmt : splTokenAmount cA destB = splTokenAmount c destB := by
    rw [splTokenAmount, hAo hEqDestB, splTokenAmount]
  obtain ⟨sPostB, hHB, hDispB, hTraceB, _, hPayBNat, hChkB, hPoolB, hSupB, hDstB, _, _⟩ :=
    inc_reachable_claim_liveness hBirth hTraceA hKBA hMLA hDBA hDistB hSzBA hSlotA
      (hChkBRec ▸ hUB) (hChkBRec ▸ hScB) (hCapA ▸ hCapPos)
      (by rw [hSupA, hPayANat, hChkBRec, hCapA, hTotA]
          omega)
      (by rw [hDestBAmt, hChkBRec, hCapA, hTotA]
          exact hDstFitB)
  rw [hChkBRec, hCapA, hTotA] at hPayBNat hPoolB hSupB hDstB
  have hCapLt := (poolRecord c cfg.poolKey).epochMintCap.toNat_lt
  have hMA : (poolRecord cA cfg.poolKey).totalMinted.toNat = _ :=
    (congrArg (·.totalMinted.toNat) hPoolA).trans (u64_add_toNat_noWrap (by omega))
  have hMB : (poolRecord (commitTx cA (claimMetas cfg chkB ownerB destB) [ownerB] sPostB)
      cfg.poolKey).totalMinted.toNat = _ :=
    (congrArg (·.totalMinted.toNat) hPoolB).trans (u64_add_toNat_noWrap (by
      rw [hMA]
      omega))
  refine ⟨hOwnerNe, hDestOwnA, hDestOwnB, hTwoSc, hTwoCap, sPostA, hHA, hDispA, hTraceA, hPayANat, hChkA, hDstA,
    sPostB, hHB, hDispB, hTraceB, hPayBNat, hChkBRec ▸ hChkB, ?_, ?_, ?_, ?_⟩
  · rw [hMB, hMA]
  · rw [hMB, hMA]
    omega
  · rw [hSupB, hSupA]
  · rw [hDstB, hDestBAmt]

end Percolator.Verify.AbstractIncClaimStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimStory."
