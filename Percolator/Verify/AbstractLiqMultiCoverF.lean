import Percolator.Verify.AbstractLiqMultiCoverE
namespace Percolator.Verify.AbstractLiqMultiCoverF
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiExistsJ AbstractLiqMultiMode1C AbstractLiqMultiMode1F
  LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMode1ChainA AbstractLiqMultiCoverA AbstractLiqMultiCoverC
  AbstractLiqMultiCoverE
open LeanSVM.Verify.FrameAuto (slotSize)
private def mwMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (witU32 Market.magicOff.toNat MAGIC_MARKET ++ witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat mwDexKey ++ witU64 Market.markPriceOff.toNat 0 ++
    witU64 Market.lastOracleSlotOff.toNat mwSlot ++ witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++ witU64 Market.mmBpsOff.toNat 100 ++ witU64 Market.liqFeeBpsOff.toNat 100 ++
    witU64 Market.realizedPoolOff.toNat 1000 ++ witU64 Market.totalPosPnlOff.toNat 50 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++ witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++ witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++ witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++ witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++ witU64 Market.minMmOff.toNat 100 ++ witU64 Market.bufferOff.toNat 10)
/-- Victim: leg 0 (market 1, long, losing vs entry K, `posPnl = 50`, `lockedMm = 10`) is the
target, leg 1 (market 2, short) is a sibling covered by its own `100` locked margin. Portfolio
free capital is `10`. Portfolio equity `10 + 110 + 50 = 170` is below `totalMm = 200`. -/
private def mwPflData : ByteArray :=
  witSparseBytes 976 (witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++ witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 110 ++ witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwOwnerKey ++ witU64 PortfolioHeader.capitalOff.toNat 10 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++ witU64 PortfolioHeader.totalImOff.toNat 200 ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_LONG), (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++ witPubkey (144 + Leg.marketOff.toNat) mwM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++ witU64 (144 + Leg.entryKOff.toNat) 20000 ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++ witU64 (144 + Leg.cachedImOff.toNat) 100 ++
    witU64 (144 + Leg.posPnlOff.toNat) 50 ++ witU64 (144 + Leg.lockedMmOff.toNat) 10 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    [(248 + Leg.activeOff.toNat, 1), (248 + Leg.sideOff.toNat, SIDE_SHORT), (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++ witPubkey (248 + Leg.marketOff.toNat) mwM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++ witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++ witU64 (248 + Leg.cachedImOff.toNat) 100 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) mwSlot ++ witU64 (248 + Leg.lockedMmOff.toNat) 100)
/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
private def mwKpData : ByteArray :=
  witSparseBytes 976 (witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 2 ++ witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwKoKey ++ witU64 PortfolioHeader.capitalOff.toNat 1000)
def mwDexAcct : ChainAcct := WitnessAuto.mkAcct mwDexKey mwPid 1 AbstractLiqMultiCoverE.mwDexData
def mwM0Acct : ChainAcct := WitnessAuto.mkAcct mwM0Key mwPid 1 (mwMktData 1)
def mwM1Acct : ChainAcct := WitnessAuto.mkAcct mwM1Key mwPid 1 (mwMktData 2)
def mwPflAcct : ChainAcct := WitnessAuto.mkAcct mwPflKey mwPid 1 mwPflData
def mwKpAcct : ChainAcct := WitnessAuto.mkAcct mwKpKey mwPid 1 mwKpData
def mwChain : Chain :=
  WitnessAuto.mkChain mwSlot
    [mwDexAcct, mwM0Acct, mwPflAcct, mwEmptyAcct mwLiqTokKey, mwEmptyAcct mwMintKey,
     mwEmptyAcct mwVaultKey, mwEmptyAcct splTokenProgId, mwKpAcct, mwEmptyAcct mwKoKey, mwM1Acct]
theorem mwDex_size : AbstractLiqMultiCoverE.mwDexData.size = Dex.size.toNat := by
  simp [AbstractLiqMultiCoverE.mwDexData, witSparseBytes_size, Dex.size]
theorem mwMkt_size (mid : UInt64) : (mwMktData mid).size = Market.size.toNat := by
  simp [mwMktData, witSparseBytes_size, Market.size]
theorem mwPfl_size : mwPflData.size = portfolioLayout.totalSize.toNat := (witSparseBytes_size 976 _).trans rfl
theorem mwKp_size : mwKpData.size = portfolioLayout.totalSize.toNat := (witSparseBytes_size 976 _).trans rfl
theorem mwSetup : LocalTxSetup mwChain mwMetas [mwKoKey] liqMode1Ix mwPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq mwDex_size) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 1)) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq mwPfl_size) (by decide)
    iterate 4 decide
    · exact Nat.le_trans (Nat.le_of_eq mwKp_size) (by decide)
    · decide
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 2)) (by decide))
    (by decide) (by decide) (by decide)
attribute [local irreducible] serializeTx
def mwDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := mwMintKey, vaultPda := mwVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 1120, totalCapital := 100, totalInsurance := 0, totalResidual := 1000,
    totalRewards := 0, totalBuffer := 20 }
def mwMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := mwDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 0, lastOracleSlot := mwSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 100, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 1000,
    insurance := 0, totalPosPnl := 50, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }
def mwHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 110,
    dex := mwDexKey, owner := mwOwnerKey, capital := 10, totalMm := 200, totalIm := 200,
    matcherCtx := ⟨0, 0, 0, 0⟩ }
def mwL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := mwM0Key, rawBasis := POS_SCALE, entryK := 20000, posPnl := 50,
    cachedMm := 100, cachedIm := 100, lastRefreshSlot := mwSlot, lockedMm := 10 }
def mwL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := mwM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 100, lastRefreshSlot := mwSlot, lockedMm := 100 }
theorem mwDex_read_eq : Dex.readBytes AbstractLiqMultiCoverE.mwDexData = mwDVal := by decide +kernel
theorem mwM0_read_eq : Market.readBytes (mwMktData 1) = mwMVal 1 := by decide +kernel
theorem mwM1_read_eq : Market.readBytes (mwMktData 2) = mwMVal 2 := by decide +kernel
theorem mwH_read_eq : PortfolioHeader.readBytes mwPflData = mwHVal := by decide +kernel
theorem mwHK_read_eq : PortfolioHeader.readBytes mwKpData = mwHKVal := by decide +kernel
theorem mwL0_read_eq : portfolioLayout.readSlotBytes mwPflData 0 = mwL0Val := by decide +kernel
theorem mwL1_read_eq : portfolioLayout.readSlotBytes mwPflData 1 = mwL1Val := by decide +kernel
theorem mwLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j → portfolioLayout.readSlotBytes mwPflData j = zeroLeg := by
  decide +kernel
theorem mwKZ_read_eq : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes mwKpData j = zeroLeg := by decide +kernel
theorem mwKp_magic : byteArrayReadU32 mwKpData 0 = MAGIC_PORTFOLIO := by decide +kernel
theorem mw_loss : legLossNat mwL0Val (mwMVal 1) = 1 := by decide
theorem mw_win : winGain mwL0Val (mwMVal 1) = 0 := by decide
theorem mw_mid0 : coverPosMid mwL0Val (mwMVal 1) = 49 := by decide
theorem mw_nM : newMarginNat mwL0Val (mwMVal 1) (mwMVal 1).mmBps = 100 := by decide
theorem mw_nI : newMarginNat mwL0Val (mwMVal 1) (mwMVal 1).imBps = 100 := by decide
theorem mw_fee0 : coverFeeNat mwHVal mwL0Val (mwMVal 1) = 0 := by decide
end Percolator.Verify.AbstractLiqMultiCoverF
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverF."
