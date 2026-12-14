import Percolator.Verify.TypedRewardOpenWitnessData
import Percolator.Verify.TypedTradeOpenChain
import Percolator.Verify.TypedChainComposition

/-!
Executes a REAL compiled Percolator Core Op 11 (`Trade`, `mode = 0`, `tradeFeeBps = 500`,
`qty = POS_SCALE`, `markPrice = 5000`) on `wDb0` via `op11_trade_open_constructive`, producing
`wDb1 := commitTx wDb0 wTradeMetas wTradeSigners wTradeState`:
- `DexBucketsConserved` holds on both `wDb0` (`totalCapital 1000 = vaultBalance 1000`) and
  `wDb1` (`totalCapital 500 + totalRewards 500 = vaultBalance 1000`, `wDexVault` unchanged).
- `wMktKey.rewardAccrued` accrues `2 * 250 = 500` real trading fees from trader capital.
- `wForeignKey` (`= wPflL`) mutates (`capital: 500 → 150`, `totalLockedMm: 0 → 100`).
- Proves `RewardDbForeignStep wLayout0 wDb0 wDb1`, yielding a genuine `OpenRewardDbStep.foreign`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessTrade

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.RewardModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeOpenChain Percolator.Verify.TypedWinnerPayoutBytes
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessData

def wDexRec0 : Dex :=
  { magic := MAGIC_DEX, version := 2, vaultBump := 2, decimals := 6, allowFreeze := 0
    quoteMint := wQuoteMint, vaultPda := wDexVault, nextMarketId := 0
    nextPortfolioId := 0, vaultBalance := 1000, totalCapital := 1000, totalInsurance := 0
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

def wMktRec0 : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := 1
    dex := wDexKey, oracleAuth := wOracle, markPrice := 5000
    lastOracleSlot := 10, windDownSlot := 0, exitWindow := 0, maxStaleness := 10
    imBps := 400, mmBps := 200, liqFeeBps := 0, tradeFeeBps := 500, maxMoveBps := 5000
    maxOi := 10000000, realizedPool := 0, insurance := 0, totalPosPnl := 0
    totalInsShares := 0, oiLong := 0, oiShort := 0, rawBasisLong := 0, rawBasisShort := 0
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO, kShort := K_ZERO
    resolvedNum := 0, resolvedDen := 0, activeLegs := 0, minMm := 1, rewardAccrued := 0
    rewardRecipient := wRewAuth, fundingCfg := 0, premiumEwma := 0, insFronted := 0
    insuranceAuth := Pubkey.zero, buffer := 0, bufferAuth := Pubkey.zero, cumFronted := 0
    cumRepaid := 0, cumBadDebtPaid := 0 }

def wPflRec0 (owner : Pubkey) (cap : UInt64) : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 0, totalLockedMm := 0
    dex := wDexKey, owner := owner, capital := cap, totalMm := 0
    totalIm := 0, matcherCtx := Pubkey.zero }

theorem wDex0_read : Dex.readBytes wDexData0 = wDexRec0 := by decide +kernel
theorem wMkt0_read : Market.readBytes wMktData0 = wMktRec0 := by decide +kernel

theorem wPflL0_read :
    PortfolioHeader.readBytes (wPflData0 wOwnerL 500) = wPflRec0 wOwnerL 500 :=
  (wPfl_hdr_eq wDexKey wOwnerL 500).trans (by decide +kernel)
theorem wPflS0_read :
    PortfolioHeader.readBytes (wPflData0 wOwnerS 500) = wPflRec0 wOwnerS 500 :=
  (wPfl_hdr_eq wDexKey wOwnerS 500).trans (by decide +kernel)
theorem wDb0_dexBucketsConserved : DexBucketsConserved wDexRec0 := by
  unfold DexBucketsConserved
  decide

theorem wDb0_accts_dex : wDb0.accts wDexKey = some (mkAcct wDexKey wCoreProg wDexData0) := by
  unfold wDb0 wAccts0
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
theorem wDb0_accts_mkt : wDb0.accts wMktKey = some (mkAcct wMktKey wCoreProg wMktData0) := by
  unfold wDb0 wAccts0
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
theorem wDb0_accts_pflL :
    wDb0.accts wPflL = some (mkAcct wPflL wCoreProg (wPflData0 wOwnerL 500)) := by
  unfold wDb0 wAccts0
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
theorem wDb0_accts_pflS :
    wDb0.accts wPflS = some (mkAcct wPflS wCoreProg (wPflData0 wOwnerS 500)) := by
  unfold wDb0 wAccts0
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_cdb : ChainDataBounded wDb0 := by
  intro k a ha
  have h := wDb0_size_le k
  unfold Chain.acctOrEmpty at h
  rw [ha] at h
  exact Nat.le_trans h (by decide)

def wTradeMetas : List TxAccMeta := tradeMetas wDexKey wMktKey wPflL wOwnerL wPflS wOwnerS
def wTradeSigners : List Pubkey := [wOwnerL, wOwnerS]
def wTradeIx : ByteArray := tradeIx 0 POS_SCALE 5000

theorem wTrade_bounds : AgaveTxBounds wDb0 wTradeMetas wTradeSigners wTradeIx :=
  agaveTxBounds_of_chainDataBounded wDb0 wTradeMetas wTradeSigners wTradeIx wDb0_cdb
    (by simp [wTradeMetas, tradeMetas, MAX_TX_ACCOUNTS])
    (by simp [wTradeIx, tradeIx_size, PACKET_DATA_SIZE])

private theorem wTrade_openData :
    OpenMode0Data wDexRec0 wMktRec0 (wPflRec0 wOwnerL 500) (wPflRec0 wOwnerS 500) POS_SCALE 10 :=
  ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide, by decide,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem wTrade_exists :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx wDb0 wTradeMetas wTradeSigners wTradeIx wCoreProg) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners wOwnerL ∧ ¬ isOffCurve wOwnerL) →
        (allowedSigners wOwnerS ∧ ¬ isOffCurve wOwnerS) →
        ProgramAgaveStep wCoreProg Core.dispatch isOffCurve isProgPda allowedSigners
          allowedInboundPdas matcherIxGuard wDb0
          (commitTx wDb0 wTradeMetas wTradeSigners t) wTradeSigners) ∧
      let post := commitTx wDb0 wTradeMetas wTradeSigners t
      (∀ k, k ≠ wDexKey → k ≠ wMktKey → k ≠ wPflL → k ≠ wPflS → post.accts k = wDb0.accts k) ∧
      ∃ d' m' fL' fS', post.accts wDexKey = some d' ∧ post.accts wMktKey = some m' ∧
        post.accts wPflL = some fL' ∧ post.accts wPflS = some fS' ∧
        d'.owner = wCoreProg ∧ m'.owner = wCoreProg ∧
        fL'.owner = wCoreProg ∧ fS'.owner = wCoreProg ∧
        d'.data.size = 136 ∧ m'.data.size = 464 ∧
        fL'.data.size = 976 ∧ fS'.data.size = 976 ∧
        Dex.readBytes d'.data = openedDex wDexRec0 250 ∧
        Market.readBytes m'.data = openedMkt wMktRec0 POS_SCALE 250 ∧
        PortfolioHeader.readBytes fL'.data = openedHdr (wPflRec0 wOwnerL 500) 250 100 200 ∧
        PortfolioHeader.readBytes fS'.data = openedHdr (wPflRec0 wOwnerS 500) 250 100 200 := by
  have hMp : (Market.readBytes wMktData0).markPrice = 5000 := by
    rw [wMkt0_read]
    rfl
  have hB : AgaveTxBounds wDb0 wTradeMetas wTradeSigners
      (tradeIx 0 POS_SCALE (Market.readBytes wMktData0).markPrice) := by
    rw [hMp]
    exact wTrade_bounds
  obtain ⟨t, hDisp, hStep, hUnch, d', m', fL', fS', hd', hm', hfL', hfS',
      od', om', ofL', ofS', sd', sm', sfL', sfS', rD', rM', rHL', rHS', -⟩ :=
    op11_trade_open_constructive wDb0 wCoreProg wDexKey wMktKey wPflL wOwnerL wPflS wOwnerS
      (mkAcct wDexKey wCoreProg wDexData0) (mkAcct wMktKey wCoreProg wMktData0)
      (mkAcct wPflL wCoreProg (wPflData0 wOwnerL 500))
      (mkAcct wPflS wCoreProg (wPflData0 wOwnerS 500))
      POS_SCALE hB (by decide) wDb0_accts_dex wDb0_accts_mkt wDb0_accts_pflL wDb0_accts_pflS
      ⟨rfl, rfl, rfl, rfl⟩
      ⟨wSparse_size 136 _, wSparse_size 464 _, wSparse_size 976 _, wSparse_size 976 _⟩
      (by
        change (Dex.readBytes wDexData0).magic = _ ∧ (Market.readBytes wMktData0).magic = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerL 500)).magic = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerS 500)).magic = _
        rw [wDex0_read, wMkt0_read, wPflL0_read, wPflS0_read]
        exact ⟨rfl, rfl, rfl, rfl⟩)
      (by
        change (Market.readBytes wMktData0).dex = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerL 500)).dex = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerS 500)).dex = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerL 500)).owner = _ ∧
          (PortfolioHeader.readBytes (wPflData0 wOwnerS 500)).owner = _
        rw [wMkt0_read, wPflL0_read, wPflS0_read]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by
        change (Market.readBytes wMktData0).markPrice ≤ MAX_PRICE
        rw [hMp]
        decide)
      (wPfl_flat wDexKey wOwnerL 500) (wPfl_flat wDexKey wOwnerS 500)
      (by
        change OpenMode0Data (Dex.readBytes wDexData0) (Market.readBytes wMktData0)
          (PortfolioHeader.readBytes (wPflData0 wOwnerL 500))
          (PortfolioHeader.readBytes (wPflData0 wOwnerS 500)) POS_SCALE 10
        rw [wDex0_read, wMkt0_read, wPflL0_read, wPflS0_read]
        exact wTrade_openData)
  dsimp only [mkAcct] at hDisp rD' rM' rHL' rHS'
  rw [hMp] at hDisp
  rw [wDex0_read, wMkt0_read] at rD'
  rw [wMkt0_read] at rM'
  rw [wMkt0_read, wPflL0_read] at rHL'
  rw [wMkt0_read, wPflS0_read] at rHS'
  have hFee : UInt64.ofNat (tradeFeeNat POS_SCALE wMktRec0.markPrice wMktRec0.tradeFeeBps) = 250 := by
    decide
  have hMm : UInt64.ofNat (balMarginNat POS_SCALE wMktRec0.markPrice wMktRec0.mmBps wMktRec0.minMm) =
      100 := by decide
  have hIm : UInt64.ofNat (balMarginNat POS_SCALE wMktRec0.markPrice wMktRec0.imBps wMktRec0.minMm) =
      200 := by decide
  rw [hFee] at rD' rM'
  rw [hFee, hMm, hIm] at rHL' rHS'
  exact ⟨t, hDisp, hStep, hUnch, d', m', fL', fS', hd', hm', hfL', hfS', od', om', ofL', ofS',
    sd'.trans (wSparse_size 136 _), sm'.trans (wSparse_size 464 _),
    sfL'.trans (wSparse_size 976 _), sfS'.trans (wSparse_size 976 _), rD', rM', rHL', rHS'⟩

noncomputable def wTradeState : SvmState := Classical.choose wTrade_exists
noncomputable def wDb1 : Chain := commitTx wDb0 wTradeMetas wTradeSigners wTradeState
theorem wTrade_dispatch_ok :
    Core.dispatch ACC_MEM_LO
      (serializeTx wDb0 wTradeMetas wTradeSigners wTradeIx wCoreProg) = .ok () wTradeState :=
  (Classical.choose_spec wTrade_exists).1
theorem wTrade_agave_step :
    ∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop),
      (allowedSigners wOwnerL ∧ ¬ isOffCurve wOwnerL) →
      (allowedSigners wOwnerS ∧ ¬ isOffCurve wOwnerS) →
      ProgramAgaveStep wCoreProg Core.dispatch isOffCurve isProgPda allowedSigners
        allowedInboundPdas matcherIxGuard wDb0 wDb1 wTradeSigners :=
  (Classical.choose_spec wTrade_exists).2.1
theorem wDb1_unchanged {k : Pubkey} (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey)
    (h3 : k ≠ wPflL) (h4 : k ≠ wPflS) : wDb1.accts k = wDb0.accts k :=
  (Classical.choose_spec wTrade_exists).2.2.1 k h1 h2 h3 h4
theorem wDb1_acctOrEmpty_eq {k : Pubkey} (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey)
    (h3 : k ≠ wPflL) (h4 : k ≠ wPflS) : wDb1.acctOrEmpty k = wDb0.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [wDb1_unchanged h1 h2 h3 h4]
theorem wDb1_slot : wDb1.slot = 10 := rfl

theorem wDb1_dex_ex :
    ∃ d', wDb1.accts wDexKey = some d' ∧ d'.owner = wCoreProg ∧ d'.data.size = 136 ∧
      Dex.readBytes d'.data = openedDex wDexRec0 250 ∧ DexBucketsConserved (dexOf d') := by
  obtain ⟨d', -, -, -, hd', -, -, -, od', -, -, -, sd', -, -, -, rD', -⟩ :=
    (Classical.choose_spec wTrade_exists).2.2.2
  have hB : DexBucketsConserved (dexOf d') := by
    unfold DexBucketsConserved dexOf
    rw [rD']
    decide
  exact ⟨d', hd', od', sd', rD', hB⟩

theorem wDb1_mkt_ex :
    ∃ m', wDb1.accts wMktKey = some m' ∧ m'.owner = wCoreProg ∧ m'.data.size = 464 ∧
      Market.readBytes m'.data = openedMkt wMktRec0 POS_SCALE 250 := by
  obtain ⟨-, m', -, -, -, hm', -, -, -, om', -, -, -, sm', -, -, -, rM', -⟩ :=
    (Classical.choose_spec wTrade_exists).2.2.2
  exact ⟨m', hm', om', sm', rM'⟩

theorem wForeignMutated : dbData wDb1 wForeignKey ≠ dbData wDb0 wForeignKey := by
  obtain ⟨-, -, fL', -, -, -, hfL', -, -, -, -, -, -, -, -, -, -, -, rHL', -⟩ :=
    (Classical.choose_spec wTrade_exists).2.2.2
  intro h
  have hCap := congrArg (fun ba => (PortfolioHeader.readBytes ba).capital) h
  unfold dbData Chain.acctOrEmpty at hCap
  have hF : wForeignKey = wPflL := rfl
  unfold wDb1 wTradeState at hCap
  rw [hF, hfL', wDb0_accts_pflL] at hCap
  dsimp only [mkAcct] at hCap
  rw [rHL', wPflL0_read] at hCap
  exact absurd hCap (by decide)

theorem wForeignStep : RewardDbForeignStep wLayout0 wDb0 wDb1 := by
  have hEqOf (k : Pubkey) (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey) (h3 : k ≠ wPflL) (h4 : k ≠ wPflS) :
      dbOwner wDb1 k = dbOwner wDb0 k ∧ dbData wDb1 k = dbData wDb0 k := by
    unfold dbOwner dbData
    rw [wDb1_acctOrEmpty_eq h1 h2 h3 h4]
    exact ⟨rfl, rfl⟩
  have hCoreNotProg : ∀ k, (k = wDexKey ∨ k = wMktKey ∨ k = wPflL ∨ k = wPflS) →
      dbOwner wDb1 k ≠ wProgId := by
    obtain ⟨d', m', fL', fS', hd', hm', hfL', hfS', od', om', ofL', ofS', -⟩ :=
      (Classical.choose_spec wTrade_exists).2.2.2
    intro k hk
    unfold dbOwner Chain.acctOrEmpty
    rcases hk with rfl | rfl | rfl | rfl
    · exact hd'.symm ▸ od' ▸ by decide
    · exact hm'.symm ▸ om' ▸ by decide
    · exact hfL'.symm ▸ ofL' ▸ by decide
    · exact hfS'.symm ▸ ofS' ▸ by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hOwn
    rcases wDb0_owner_cases k hOwn with rfl | rfl | rfl
    · have hE := hEqOf wCfgKey (by decide) (by decide) (by decide) (by decide)
      exact ⟨hE.1.trans hOwn, hE.2⟩
    · have hE := hEqOf wEpKey (by decide) (by decide) (by decide) (by decide)
      exact ⟨hE.1.trans hOwn, hE.2⟩
    · have hE := hEqOf wBidRec (by decide) (by decide) (by decide) (by decide)
      exact ⟨hE.1.trans hOwn, hE.2⟩
  · intro k hNe hOwn
    by_cases hC : k = wDexKey ∨ k = wMktKey ∨ k = wPflL ∨ k = wPflS
    · exact False.elim (hCoreNotProg k hC hOwn)
    · simp only [not_or] at hC
      exact False.elim (hNe ((hEqOf k hC.1 hC.2.1 hC.2.2.1 hC.2.2.2).1.symm.trans hOwn))
  · intro k hk
    rcases hk with rfl | rfl
    · exact (hEqOf wQuoteVault (by decide) (by decide) (by decide) (by decide)).1
    · exact (hEqOf wTargetEscrow (by decide) (by decide) (by decide) (by decide)).1
  · intro k hk _ _
    rcases hk with rfl | rfl
    · dsimp only [wLayout0]
      rw [(hEqOf wQuoteVault (by decide) (by decide) (by decide) (by decide)).2]
    · dsimp only [wLayout0]
      rw [(hEqOf wTargetEscrow (by decide) (by decide) (by decide) (by decide)).2]
  · change (byteArrayReadU64 (dbData wDb0 wQuoteVault) _).toNat ≤
      (byteArrayReadU64 (dbData wDb1 wQuoteVault) _).toNat
    rw [(hEqOf wQuoteVault (by decide) (by decide) (by decide) (by decide)).2]
    exact Nat.le_refl _
  · change (byteArrayReadU64 (dbData wDb0 wTargetEscrow) _).toNat ≤
      (byteArrayReadU64 (dbData wDb1 wTargetEscrow) _).toNat
    rw [(hEqOf wTargetEscrow (by decide) (by decide) (by decide) (by decide)).2]
    exact Nat.le_refl _
  · rw [wDb1_slot]
    exact UInt64.le_refl _

end Percolator.Verify.TypedRewardOpenWitnessTrade

#print axioms Percolator.Verify.TypedRewardOpenWitnessTrade.wTrade_dispatch_ok
#print axioms Percolator.Verify.TypedRewardOpenWitnessTrade.wForeignStep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessTrade."
