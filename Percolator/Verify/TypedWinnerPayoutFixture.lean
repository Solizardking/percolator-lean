import Percolator.Verify.TypedWinnerPayoutChain
import Percolator.Verify.TypedWinnerPayoutBytes
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedMarketCreateRules
import LeanSVM.Verify.Hygiene

/-!
Creation-compatible concrete `concreteTypedWorld` fixture (real SHA-256 vault PDA at bump 255,
real Ed25519 off-curve vault PDA and on-curve signer keys, real SPL Token accounts) instantiating
`WinnerStoryPre` with `CreateMarket`-valid risk parameters (`maxMoveBps = 400`, `mmBps = 2200`,
`imBps = 2800`, `liqFeeBps = 0`, `tradeFeeBps = 100`, nonzero `rewardRecipient`),
`principal = 1000`, `qty = POS_SCALE = 1_000_000`, `p0 = 1000`, `p1 = 1020`
(`openFee = 10 > 0`, `realisedPnL = 20 > 0`, `payout = 1010 = 1000 + 20 - 10 > 1000`).
-/

namespace Percolator.Verify.TypedWinnerPayoutFixture

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutBytes
open Percolator.Verify.TypedMarketCreateRules Percolator.Verify.TypedCoreExactRules

def wOracle : Pubkey := ⟨1, 0, 0, 0⟩
def wMkt : Pubkey := ⟨2, 0, 0, 0⟩
def wOwnerW : Pubkey := ⟨3, 0, 0, 0⟩
def wOwnerS : Pubkey := ⟨4, 0, 0, 0⟩
def wOwnerC : Pubkey := ⟨5, 0, 0, 0⟩
def wPflW : Pubkey := ⟨6, 0, 0, 0⟩
def wPflS : Pubkey := ⟨7, 0, 0, 0⟩
def wPflC : Pubkey := ⟨8, 0, 0, 0⟩
def wTokW : Pubkey := ⟨9, 0, 0, 0⟩
def wMint : Pubkey := ⟨10, 0, 0, 0⟩
def wRewardRecip : Pubkey := ⟨11, 0, 0, 0⟩

def wKeys : WinnerStoryKeys where
  pid := concreteTypedWorld.progId
  dexKey := concreteTypedWorld.dexKey
  mktKey := wMkt
  oracleKey := wOracle
  pflWKey := wPflW
  ownerWKey := wOwnerW
  pflSKey := wPflS
  ownerSKey := wOwnerS
  pflCKey := wPflC
  ownerCKey := wOwnerC
  tokWKey := wTokW
  mintKey := wMint
  vaultKey := concreteTypedWorld.vaultKey
  tokProgKey := splTokenProgId

def wDexData : ByteArray :=
  wSparse 136 (wU32 Dex.magicOff.toNat MAGIC_DEX ++
    wPk Dex.quoteMintOff.toNat wMint ++ wPk Dex.vaultPdaOff.toNat concreteTypedWorld.vaultKey ++
    [(Dex.vaultBumpOff.toNat, 255)] ++ wU64 Dex.vaultBalanceOff.toNat 1000 ++
    wU64 Dex.totalCapitalOff.toNat 1000)

def wMktData : ByteArray :=
  wSparse 464 (wU32 Market.magicOff.toNat MAGIC_MARKET ++
    wPk Market.dexOff.toNat concreteTypedWorld.dexKey ++ wPk Market.oracleAuthOff.toNat wOracle ++
    wU64 Market.marketIdOff.toNat 1 ++ wU64 Market.markPriceOff.toNat 1000 ++
    wU64 Market.lastOracleSlotOff.toNat 1 ++ wU64 Market.maxStalenessOff.toNat 10 ++
    wU64 Market.imBpsOff.toNat 2800 ++ wU64 Market.mmBpsOff.toNat 2200 ++
    wU64 Market.tradeFeeBpsOff.toNat 100 ++ wU64 Market.maxMoveBpsOff.toNat 400 ++
    wU64 Market.maxOiOff.toNat 10000000 ++ wU64 Market.kLongOff.toNat K_ZERO ++
    wU64 Market.kShortOff.toNat K_ZERO ++ wU64 Market.adlLongOff.toNat ADL_ONE ++
    wU64 Market.adlShortOff.toNat ADL_ONE ++ wU64 Market.minMmOff.toNat 1 ++
    wPk Market.rewardRecipientOff.toNat wRewardRecip)

def wPflData (owner : Pubkey) (cap : UInt64) : ByteArray :=
  wSparse 976 (wPflCells concreteTypedWorld.dexKey owner cap)

def wTokData (auth : Pubkey) (amt : UInt64) : ByteArray :=
  wSparse 165 (wPk 0 wMint ++ wPk 32 auth ++ wU64 64 amt ++ [(108, 1)])

def wMintData : ByteArray := wSparse 82 [(45, 1)]

def wDexAcct : ChainAcct := ⟨wKeys.dexKey, wKeys.pid, 1, wDexData, false⟩
def wMktAcct : ChainAcct := ⟨wKeys.mktKey, wKeys.pid, 1, wMktData, false⟩
def wPflWAcct : ChainAcct := ⟨wKeys.pflWKey, wKeys.pid, 1, wPflData wOwnerW 0, false⟩
def wPflSAcct : ChainAcct := ⟨wKeys.pflSKey, wKeys.pid, 1, wPflData wOwnerS 500, false⟩
def wPflCAcct : ChainAcct := ⟨wKeys.pflCKey, wKeys.pid, 1, wPflData wOwnerC 500, false⟩
def wTokWAcct : ChainAcct := ⟨wKeys.tokWKey, splTokenProgId, 1, wTokData wOwnerW 2000, false⟩
def wMintAcct : ChainAcct := ⟨wKeys.mintKey, splTokenProgId, 1, wMintData, false⟩
def wVltAcct : ChainAcct := ⟨wKeys.vaultKey, splTokenProgId, 1, wTokData wKeys.vaultKey 1000, false⟩

private def wAcctLookup (k : Pubkey) : Option ChainAcct :=
  if k = wKeys.dexKey then some wDexAcct
  else if k = wKeys.mktKey then some wMktAcct
  else if k = wKeys.pflWKey then some wPflWAcct
  else if k = wKeys.pflSKey then some wPflSAcct
  else if k = wKeys.pflCKey then some wPflCAcct
  else if k = wKeys.tokWKey then some wTokWAcct
  else if k = wKeys.mintKey then some wMintAcct
  else if k = wKeys.vaultKey then some wVltAcct
  else none

def wChain : Chain where
  slot := 1
  accts := wAcctLookup
  keysConsistent := by
    intro k a h
    unfold wAcctLookup at h
    repeat' split at h
    all_goals cases h
    all_goals exact Eq.symm ‹_›

private def wZeroPk : Pubkey := ⟨0, 0, 0, 0⟩

private def wDexRec : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := wMint, vaultPda := concreteTypedWorld.vaultKey, nextMarketId := 0
    nextPortfolioId := 0, vaultBalance := 1000, totalCapital := 1000, totalInsurance := 0
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

private def wMktRec : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := 1
    dex := concreteTypedWorld.dexKey, oracleAuth := wOracle, markPrice := 1000
    lastOracleSlot := 1, windDownSlot := 0, exitWindow := 0, maxStaleness := 10
    imBps := 2800, mmBps := 2200, liqFeeBps := 0, tradeFeeBps := 100, maxMoveBps := 400
    maxOi := 10000000, realizedPool := 0, insurance := 0, totalPosPnl := 0
    totalInsShares := 0, oiLong := 0, oiShort := 0, rawBasisLong := 0, rawBasisShort := 0
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO, kShort := K_ZERO
    resolvedNum := 0, resolvedDen := 0, activeLegs := 0, minMm := 1, rewardAccrued := 0
    rewardRecipient := wRewardRecip, fundingCfg := 0, premiumEwma := 0, insFronted := 0
    insuranceAuth := wZeroPk, buffer := 0, bufferAuth := wZeroPk, cumFronted := 0
    cumRepaid := 0, cumBadDebtPaid := 0 }

private def wPflRec (owner : Pubkey) (cap : UInt64) : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 0, totalLockedMm := 0
    dex := concreteTypedWorld.dexKey, owner := owner, capital := cap, totalMm := 0
    totalIm := 0, matcherCtx := wZeroPk }

theorem wDex_read : Dex.readBytes wDexAcct.data = wDexRec := by decide +kernel
theorem wMkt_read : Market.readBytes wMktAcct.data = wMktRec := by decide +kernel
theorem wPflW_read : PortfolioHeader.readBytes wPflWAcct.data = wPflRec wOwnerW 0 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerW 0).trans (by decide +kernel)
theorem wPflS_read : PortfolioHeader.readBytes wPflSAcct.data = wPflRec wOwnerS 500 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerS 500).trans (by decide +kernel)
theorem wPflC_read : PortfolioHeader.readBytes wPflCAcct.data = wPflRec wOwnerC 500 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerC 500).trans (by decide +kernel)
theorem wTokW_spl : wTokWAcct.splAmount = 2000 := by decide +kernel
theorem wVlt_spl : wVltAcct.splAmount = 1000 := by decide +kernel

private theorem wSizeLe (n : Nat) (cells : List (Nat × UInt8)) (hn : n ≤ MAX_PERMITTED_DATA_LENGTH) :
    (wSparse n cells).size ≤ MAX_PERMITTED_DATA_LENGTH :=
  (wSparse_size n cells).symm ▸ hn

theorem wCdb0 : ChainDataBounded wChain := by
  intro k a ha
  change wAcctLookup k = some a at ha
  unfold wAcctLookup at ha
  repeat' split at ha
  all_goals cases ha
  all_goals exact wSizeLe _ _ (by decide)

/-- The fixture market satisfies `CreateMarketBounds` and every `SimpleOps.handleCreateMarket`
creation-time parameter check (`SimpleOps.lean:89-109`). -/
theorem wMkt_creation_valid :
    let M := Market.readBytes wMktAcct.data
    CreateMarketBounds M ∧
    0 < M.minMm.toNat ∧ M.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
    (0 < M.tradeFeeBps.toNat → M.rewardRecipient ≠ Pubkey.zero) ∧
    0 < M.markPrice.toNat ∧ M.markPrice.toNat ≤ MAX_PRICE.toNat ∧
    M.tradeFeeBps.toNat ≤ 1000 ∧ 0 < M.maxOi.toNat ∧ M.maxOi.toNat ≤ MAX_OI.toNat ∧
    M.fundingCfg = 0 ∧
    (M.maxOi.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
      MAX_MKT_NOTIONAL.toNat := by
  dsimp only [CreateMarketBounds, k5MoveBps, liqAtP5]
  rw [wMkt_read]
  decide

/-- Complete creation-compatible `WinnerStoryPre` witness on `concreteTypedWorld`
(`principal = 1000`, `qty = POS_SCALE`, `p0 = 1000`, `p1 = 1020`, `tradeFeeBps = 100`,
`openFee = 10`, `realisedPnL = 20`, `payout = 1010`). -/
theorem wStoryPre :
    WinnerStoryPre wKeys wChain wDexAcct wMktAcct wPflWAcct wPflSAcct wPflCAcct
      wTokWAcct wMintAcct wVltAcct 1000 POS_SCALE 1020 where
  distinct := by decide
  cdb0 := wCdb0
  slotLt := by decide
  hd := by simp [wChain, wAcctLookup]
  hm := by simp [wChain, wAcctLookup, show wKeys.mktKey ≠ wKeys.dexKey from by decide]
  hfW := by
    simp [wChain, wAcctLookup, show wKeys.pflWKey ≠ wKeys.dexKey from by decide,
      show wKeys.pflWKey ≠ wKeys.mktKey from by decide]
  hfS := by
    simp [wChain, wAcctLookup, show wKeys.pflSKey ≠ wKeys.dexKey from by decide,
      show wKeys.pflSKey ≠ wKeys.mktKey from by decide,
      show wKeys.pflSKey ≠ wKeys.pflWKey from by decide]
  hfC := by
    simp [wChain, wAcctLookup, show wKeys.pflCKey ≠ wKeys.dexKey from by decide,
      show wKeys.pflCKey ≠ wKeys.mktKey from by decide,
      show wKeys.pflCKey ≠ wKeys.pflWKey from by decide,
      show wKeys.pflCKey ≠ wKeys.pflSKey from by decide]
  htokW := by
    simp [wChain, wAcctLookup, show wKeys.tokWKey ≠ wKeys.dexKey from by decide,
      show wKeys.tokWKey ≠ wKeys.mktKey from by decide,
      show wKeys.tokWKey ≠ wKeys.pflWKey from by decide,
      show wKeys.tokWKey ≠ wKeys.pflSKey from by decide,
      show wKeys.tokWKey ≠ wKeys.pflCKey from by decide]
  hmnt := by
    simp [wChain, wAcctLookup, show wKeys.mintKey ≠ wKeys.dexKey from by decide,
      show wKeys.mintKey ≠ wKeys.mktKey from by decide,
      show wKeys.mintKey ≠ wKeys.pflWKey from by decide,
      show wKeys.mintKey ≠ wKeys.pflSKey from by decide,
      show wKeys.mintKey ≠ wKeys.pflCKey from by decide,
      show wKeys.mintKey ≠ wKeys.tokWKey from by decide]
  hvlt := by
    simp [wChain, wAcctLookup, show wKeys.vaultKey ≠ wKeys.dexKey from by decide,
      show wKeys.vaultKey ≠ wKeys.mktKey from by decide,
      show wKeys.vaultKey ≠ wKeys.pflWKey from by decide,
      show wKeys.vaultKey ≠ wKeys.pflSKey from by decide,
      show wKeys.vaultKey ≠ wKeys.pflCKey from by decide,
      show wKeys.vaultKey ≠ wKeys.tokWKey from by decide,
      show wKeys.vaultKey ≠ wKeys.mintKey from by decide]
  owner := ⟨rfl, rfl, rfl, rfl, rfl⟩
  size := ⟨wSparse_size 136 _, wSparse_size 464 _, wSparse_size 976 _, wSparse_size 976 _, wSparse_size 976 _⟩
  magic := by
    rw [wDex_read, wMkt_read, wPflW_read, wPflS_read, wPflC_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  linked := by
    rw [wMkt_read, wPflW_read, wPflS_read, wPflC_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  flatW := wPfl_flat concreteTypedWorld.dexKey wOwnerW 0
  flatS := wPfl_flat concreteTypedWorld.dexKey wOwnerS 500
  flatC := wPfl_flat concreteTypedWorld.dexKey wOwnerC 500
  winStartCap0 := by
    rw [wPflW_read]
    rfl
  mktUnfunded := by
    rw [wMkt_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  pxBounds := by
    rw [wMkt_read]
    decide
  depFits := by
    rw [wDex_read]
    decide
  depSpl :=
    ⟨by decide, rfl, wDex_read ▸ rfl, wDex_read ▸ rfl, ⟨rfl, rfl, rfl⟩,
      ⟨wSparse_size 165 _, wSparse_size 82 _, wSparse_size 165 _⟩,
      by decide +kernel, by rw [wDex_read]
                            decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
      by
        rw [wTokW_spl]
        decide,
      by
        rw [wVlt_spl]
        decide⟩
  vltPda := ⟨by
      rw [wDex_read]
      exact concreteTypedWorld.hVaultDerived,
    concreteTypedWorld.hVaultOff, by decide +kernel, fun h => absurd h (by decide +kernel)⟩
  openOk := by
    rw [wDex_read, wMkt_read, wPflW_read, wPflS_read]
    exact ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide,
      by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  oracleClamp := by
    rw [wMkt_read]
    decide
  oracleK := by
    rw [wMkt_read]
    decide
  exactPnl := by
    rw [wMkt_read]
    decide
  closeBuyer := by
    rw [wDex_read, wMkt_read, wPflC_read]
    decide
  loserSolvent := by
    rw [wDex_read, wMkt_read, wPflS_read]
    decide
  payoutFits := by
    rw [wDex_read, wMkt_read, wVlt_spl, wTokW_spl]
    decide

#print axioms wMkt_creation_valid
#print axioms wStoryPre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutFixture."

end Percolator.Verify.TypedWinnerPayoutFixture
