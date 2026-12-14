import Percolator.Verify.TypedWinnerPayoutChain
import Percolator.Verify.TypedWinnerPayoutBytes
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

/-!
Concrete `concreteTypedWorld` fixture (real SHA-256 vault PDA at bump 255, real Ed25519 off-curve
vault PDA and on-curve signer keys, real SPL Token accounts) instantiating `WinnerStoryPre` with
`principal = 1000`, `qty = POS_SCALE = 1_000_000`, `p0 = 1000`, `p1 = 1100`, `tradeFeeBps = 100`
(`openFee = 10 > 0`, `realisedPnL = 100 > 0`, `payout = 1090 = 1000 + 100 - 10 > 1000`).
-/

namespace Percolator.Verify.TypedWinnerPayoutFixture

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutBytes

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
    wU64 Market.imBpsOff.toNat 1000 ++ wU64 Market.mmBpsOff.toNat 500 ++
    wU64 Market.tradeFeeBpsOff.toNat 100 ++ wU64 Market.maxMoveBpsOff.toNat 5000 ++
    wU64 Market.maxOiOff.toNat 10000000 ++ wU64 Market.kLongOff.toNat K_ZERO ++
    wU64 Market.kShortOff.toNat K_ZERO ++ wU64 Market.adlLongOff.toNat ADL_ONE ++
    wU64 Market.adlShortOff.toNat ADL_ONE ++ wU64 Market.minMmOff.toNat 1)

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
    imBps := 1000, mmBps := 500, liqFeeBps := 0, tradeFeeBps := 100, maxMoveBps := 5000
    maxOi := 10000000, realizedPool := 0, insurance := 0, totalPosPnl := 0
    totalInsShares := 0, oiLong := 0, oiShort := 0, rawBasisLong := 0, rawBasisShort := 0
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO, kShort := K_ZERO
    resolvedNum := 0, resolvedDen := 0, activeLegs := 0, minMm := 1, rewardAccrued := 0
    rewardRecipient := wZeroPk, fundingCfg := 0, premiumEwma := 0, insFronted := 0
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

/-- Complete `WinnerStoryPre` witness on `concreteTypedWorld` (`principal = 1000`, `qty = POS_SCALE`,
`p0 = 1000`, `p1 = 1100`, `tradeFeeBps = 100`, `openFee = 10`, `realisedPnL = 100`, `payout = 1090`). -/
theorem wStoryPre :
    WinnerStoryPre wKeys wChain wDexAcct wMktAcct wPflWAcct wPflSAcct wPflCAcct
      wTokWAcct wMintAcct wVltAcct 1000 POS_SCALE 1100 where
  distinct := by decide
  cdb0 := wCdb0
  slotLt := by decide
  hd := by simp [wChain, wAcctLookup]
  hm := by
    change wAcctLookup wKeys.mktKey = some wMktAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_left rfl]
  hfW := by
    change wAcctLookup wKeys.pflWKey = some wPflWAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  hfS := by
    change wAcctLookup wKeys.pflSKey = some wPflSAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  hfC := by
    change wAcctLookup wKeys.pflCKey = some wPflCAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
  htokW := by
    change wAcctLookup wKeys.tokWKey = some wTokWAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  hmnt := by
    change wAcctLookup wKeys.mintKey = some wMintAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  hvlt := by
    change wAcctLookup wKeys.vaultKey = some wVltAcct
    unfold wAcctLookup
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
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
    { amtPos := by decide
      tokId := rfl
      dexMint := by
        rw [wDex_read]
        rfl
      dexVault := by
        rw [wDex_read]
        rfl
      splOwn := ⟨rfl, rfl, rfl⟩
      splSz := ⟨wSparse_size 165 _, wSparse_size 82 _, wSparse_size 165 _⟩
      mintInit := by decide +kernel
      mintDec := by
        rw [wDex_read]
        decide +kernel
      srcSt := by decide +kernel
      vaultSt := by decide +kernel
      srcMint := by decide +kernel
      vaultMint := by decide +kernel
      srcNN := by decide +kernel
      vaultNN := by decide +kernel
      srcAuth := by decide +kernel
      srcNoDel := Or.inl (by decide +kernel)
      srcBal := by
        rw [wTokW_spl]
        decide
      vaultNoOv := by
        rw [wVlt_spl]
        decide }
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

#print axioms wStoryPre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutFixture."

end Percolator.Verify.TypedWinnerPayoutFixture
