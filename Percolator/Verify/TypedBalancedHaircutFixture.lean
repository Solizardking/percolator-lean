import Percolator.Verify.TypedBalancedHaircut
import Percolator.Verify.TypedPfl1Bytes
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedMarketCreateRules
import LeanSVM.Verify.Hygiene

/-!
Creation-compatible, balanced-market (`M0.oiLong = M0.oiShort = 2 * POS_SCALE > 0`, `M0.totalPosPnl = 0`,
`M0.realizedPool = 91`) concrete fixture on `concreteTypedWorld` with 1 bankrupt Short (`rawBasis = 2_000_000`)
and 2 surviving open Long winners (`rawBasis = 1_000_000` each, `winGain = 100` each), producing
strictly fractional floor pro-rata haircut `pay = floor(100 * 91 / 200) = 45` (`0 < 45 < 100`).
-/

namespace Percolator.Verify.TypedBalancedHaircutFixture

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.AbstractLiqForwardHelpers
open Percolator.Verify.TypedWinnerPayoutBytes Percolator.Verify.TypedPfl1Bytes
open Percolator.Verify.TypedBalancedHaircutClear
open Percolator.Verify.TypedMarketCreateRules Percolator.Verify.AbstractCoreExactRules

def bMkt : Pubkey := ⟨20, 0, 0, 0⟩
def bOracle : Pubkey := ⟨21, 0, 0, 0⟩
def bRewardRecip : Pubkey := ⟨22, 0, 0, 0⟩
def bLoser : Pubkey := ⟨23, 0, 0, 0⟩
def bWin1 : Pubkey := ⟨24, 0, 0, 0⟩
def bWin2 : Pubkey := ⟨25, 0, 0, 0⟩
def bLiqTok : Pubkey := ⟨26, 0, 0, 0⟩
def bMint : Pubkey := ⟨27, 0, 0, 0⟩
def bOwnerL : Pubkey := ⟨28, 0, 0, 0⟩
def bOwnerW1 : Pubkey := ⟨29, 0, 0, 0⟩
def bOwnerW2 : Pubkey := ⟨30, 0, 0, 0⟩

private def bZeroPk : Pubkey := ⟨0, 0, 0, 0⟩

def bDexData : ByteArray :=
  wSparse 136 (wU32 Dex.magicOff.toNat MAGIC_DEX ++
    wPk Dex.quoteMintOff.toNat bMint ++ wPk Dex.vaultPdaOff.toNat concreteTypedWorld.vaultKey ++
    [(Dex.vaultBumpOff.toNat, 255)] ++ wU64 Dex.vaultBalanceOff.toNat 391 ++
    wU64 Dex.totalCapitalOff.toNat 300 ++ wU64 Dex.totalResidualOff.toNat 91)

def bMktData : ByteArray :=
  wSparse 464 (wU32 Market.magicOff.toNat MAGIC_MARKET ++
    wPk Market.dexOff.toNat concreteTypedWorld.dexKey ++ wPk Market.oracleAuthOff.toNat bOracle ++
    wU64 Market.marketIdOff.toNat 1 ++ wU64 Market.markPriceOff.toNat 1000 ++
    wU64 Market.lastOracleSlotOff.toNat 1 ++ wU64 Market.maxStalenessOff.toNat 10 ++
    wU64 Market.imBpsOff.toNat 2800 ++ wU64 Market.mmBpsOff.toNat 2200 ++
    wU64 Market.tradeFeeBpsOff.toNat 100 ++ wU64 Market.maxMoveBpsOff.toNat 400 ++
    wU64 Market.maxOiOff.toNat 10000000 ++ wU64 Market.realizedPoolOff.toNat 91 ++
    wU64 Market.oiLongOff.toNat 2000000 ++ wU64 Market.oiShortOff.toNat 2000000 ++
    wU64 Market.rawBasisLongOff.toNat 2000000 ++ wU64 Market.rawBasisShortOff.toNat 2000000 ++
    wU64 Market.adlLongOff.toNat ADL_ONE ++ wU64 Market.adlShortOff.toNat ADL_ONE ++
    wU64 Market.kLongOff.toNat (K_ZERO + 100 * K_SCALE) ++ wU64 Market.kShortOff.toNat K_ZERO ++
    wU64 Market.activeLegsOff.toNat 3 ++ wU64 Market.minMmOff.toNat 1 ++
    wPk Market.rewardRecipientOff.toNat bRewardRecip)

def bDexAcct : ChainAcct := ⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1, bDexData, false⟩
def bMktAcct : ChainAcct := ⟨bMkt, concreteTypedWorld.progId, 1, bMktData, false⟩
def bLoserAcct : ChainAcct :=
  ⟨bLoser, concreteTypedWorld.progId, 1,
    bPfl1Data concreteTypedWorld.dexKey bMkt bOwnerL 0 0 0 0 SIDE_SHORT 2000000
      (K_ZERO + 100 * K_SCALE), false⟩
def bWin1Acct : ChainAcct :=
  ⟨bWin1, concreteTypedWorld.progId, 1,
    bPfl1Data concreteTypedWorld.dexKey bMkt bOwnerW1 100 50 50 50 SIDE_LONG 1000000 K_ZERO, false⟩
def bWin2Acct : ChainAcct :=
  ⟨bWin2, concreteTypedWorld.progId, 1,
    bPfl1Data concreteTypedWorld.dexKey bMkt bOwnerW2 100 50 50 50 SIDE_LONG 1000000 K_ZERO, false⟩
def bLiqTokAcct : ChainAcct := ⟨bLiqTok, splTokenProgId, 1, wSparse 165 [], false⟩
def bMintAcct : ChainAcct := ⟨bMint, splTokenProgId, 1, wSparse 82 [(45, 1)], false⟩
def bVltAcct : ChainAcct :=
  ⟨concreteTypedWorld.vaultKey, splTokenProgId, 1,
    wSparse 165 (wPk 0 bMint ++ wPk 32 concreteTypedWorld.vaultKey ++ wU64 64 391 ++ [(108, 1)]),
    false⟩
def bTokProgAcct : ChainAcct := ⟨splTokenProgId, splTokenProgId, 1, ByteArray.empty, true⟩

def bAcctLookup (k : Pubkey) : Option ChainAcct :=
  if k = concreteTypedWorld.dexKey then some bDexAcct
  else if k = bMkt then some bMktAcct
  else if k = bLoser then some bLoserAcct
  else if k = bWin1 then some bWin1Acct
  else if k = bWin2 then some bWin2Acct
  else if k = bLiqTok then some bLiqTokAcct
  else if k = bMint then some bMintAcct
  else if k = concreteTypedWorld.vaultKey then some bVltAcct
  else if k = splTokenProgId then some bTokProgAcct
  else none

def bChain : Chain where
  slot := 1
  accts := bAcctLookup
  keysConsistent := by
    intro k a h
    unfold bAcctLookup at h
    repeat' split at h
    all_goals cases h
    all_goals exact Eq.symm ‹_›

def bDexRec : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := bMint, vaultPda := concreteTypedWorld.vaultKey, nextMarketId := 0
    nextPortfolioId := 0, vaultBalance := 391, totalCapital := 300, totalInsurance := 0
    totalResidual := 91, totalRewards := 0, totalBuffer := 0 }

def bMktRec : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := 1
    dex := concreteTypedWorld.dexKey, oracleAuth := bOracle, markPrice := 1000
    lastOracleSlot := 1, windDownSlot := 0, exitWindow := 0, maxStaleness := 10
    imBps := 2800, mmBps := 2200, liqFeeBps := 0, tradeFeeBps := 100, maxMoveBps := 400
    maxOi := 10000000, realizedPool := 91, insurance := 0, totalPosPnl := 0
    totalInsShares := 0, oiLong := 2000000, oiShort := 2000000, rawBasisLong := 2000000
    rawBasisShort := 2000000, adlLong := ADL_ONE, adlShort := ADL_ONE
    kLong := K_ZERO + 100 * K_SCALE, kShort := K_ZERO, resolvedNum := 0, resolvedDen := 0
    activeLegs := 3, minMm := 1, rewardAccrued := 0, rewardRecipient := bRewardRecip
    fundingCfg := 0, premiumEwma := 0, insFronted := 0, insuranceAuth := bZeroPk
    buffer := 0, bufferAuth := bZeroPk, cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

def bPflRec (owner : Pubkey) (cap locked mm im : UInt64) : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 0, totalLockedMm := locked
    dex := concreteTypedWorld.dexKey, owner := owner, capital := cap, totalMm := mm
    totalIm := im, matcherCtx := bZeroPk }

def bLegRec (side : UInt8) (rawBasis entryK locked mm im : UInt64) : Leg :=
  { active := 1, side := side, bankruptMark := 0, postOracle := 0, marketId := 1, market := bMkt
    rawBasis := rawBasis, entryK := entryK, posPnl := 0, cachedMm := mm, cachedIm := im
    lastRefreshSlot := 1, lockedMm := locked }

theorem bDex_read : Dex.readBytes bDexAcct.data = bDexRec := by decide +kernel
theorem bMkt_read : Market.readBytes bMktAcct.data = bMktRec := by decide +kernel
theorem bLoser_hdr : PortfolioHeader.readBytes bLoserAcct.data = bPflRec bOwnerL 0 0 0 0 :=
  (bPfl1_read_hdr ..).trans (by decide +kernel)
theorem bWin1_hdr : PortfolioHeader.readBytes bWin1Acct.data = bPflRec bOwnerW1 100 50 50 50 :=
  (bPfl1_read_hdr ..).trans (by decide +kernel)
theorem bWin2_hdr : PortfolioHeader.readBytes bWin2Acct.data = bPflRec bOwnerW2 100 50 50 50 :=
  (bPfl1_read_hdr ..).trans (by decide +kernel)
theorem bLoser_slot0 : portfolioLayout.readSlotBytes bLoserAcct.data 0 =
    bLegRec SIDE_SHORT 2000000 (K_ZERO + 100 * K_SCALE) 0 0 0 :=
  (bPfl1_slot0_eq ..).trans (by decide +kernel)
theorem bWin1_slot0 : portfolioLayout.readSlotBytes bWin1Acct.data 0 =
    bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50 :=
  (bPfl1_slot0_eq ..).trans (by decide +kernel)
theorem bWin2_slot0 : portfolioLayout.readSlotBytes bWin2Acct.data 0 =
    bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50 :=
  (bPfl1_slot0_eq ..).trans (by decide +kernel)

/-- The balanced-market haircut fixture satisfies `CreateMarketBounds` and balanced positive OI. -/
theorem bMkt_creation_valid :
    CreateMarketBounds (Market.readBytes bMktAcct.data) ∧
    (Market.readBytes bMktAcct.data).oiLong = (Market.readBytes bMktAcct.data).oiShort ∧
    0 < (Market.readBytes bMktAcct.data).oiLong.toNat := by
  dsimp only [CreateMarketBounds, k5MoveBps, liqAtP5]
  rw [bMkt_read]
  decide

private theorem bPfl1_mm_exact (a : ChainAcct) (owner : Pubkey) (cap locked mm im : UInt64)
    (side : UInt8) (rawBasis entryK : UInt64)
    (hData : a.data = bPfl1Data concreteTypedWorld.dexKey bMkt owner cap locked mm im side
      rawBasis entryK)
    (hHdr : PortfolioHeader.readBytes a.data = bPflRec owner cap locked mm im)
    (hSlot0 : portfolioLayout.readSlotBytes a.data 0 =
      bLegRec side rawBasis entryK locked mm im) :
    PflMmExact a := by
  unfold PflMmExact pflOf TypedChainComposition.legSum legOf
  rw [hHdr]
  change locked.toNat =
    (([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).map fun j =>
      if (portfolioLayout.readSlotBytes a.data j).active = 0 then 0
      else (portfolioLayout.readSlotBytes a.data j).lockedMm.toNat).sum
  have hRest : ∀ j, j < 8 → j ≠ 0 →
      (if (portfolioLayout.readSlotBytes a.data j).active = 0 then 0
       else (portfolioLayout.readSlotBytes a.data j).lockedMm.toNat) = 0 := by
    intro j hj hne
    rw [hData, bPfl1_other_zero _ _ _ _ _ _ _ _ _ _ j hj hne]
    rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hSlot0, hRest 1 (by decide) (by decide), hRest 2 (by decide) (by decide),
    hRest 3 (by decide) (by decide), hRest 4 (by decide) (by decide),
    hRest 5 (by decide) (by decide), hRest 6 (by decide) (by decide),
    hRest 7 (by decide) (by decide)]
  simp only [bLegRec, show (1 : UInt8) ≠ 0 from by decide, ↓reduceIte, Nat.add_zero]

private theorem bChain_acct_cases {k : Pubkey} {a : ChainAcct} (h : bChain.accts k = some a) :
    a = bDexAcct ∨ a = bMktAcct ∨ a = bLoserAcct ∨ a = bWin1Acct ∨ a = bWin2Acct ∨
    a = bLiqTokAcct ∨ a = bMintAcct ∨ a = bVltAcct ∨ a = bTokProgAcct := by
  unfold bChain bAcctLookup at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals simp only [true_or, or_true]

/-- The initial balanced-market haircut chain satisfies the full global accounting & SPL backing
    invariant `concreteTypedWorld.Inv bChain` at the exact funded boundary
    `dex.vaultBalance = 391 = vault.splAmount` (`totalCapital = 300`, `totalResidual = 91`). -/
theorem bChain_inv : concreteTypedWorld.Inv bChain := by
  refine ⟨bDexAcct, bVltAcct, by simp [bChain, bAcctLookup],
    ⟨rfl, wSparse_size 136 _, by
      rw [dexOf, bDex_read]
      rfl⟩,
    by
      rw [dexOf, bDex_read]
      rfl,
    by
      unfold DexBucketsConserved dexOf
      rw [bDex_read]
      decide,
    by simp [bChain, bAcctLookup,
      show concreteTypedWorld.vaultKey ≠ concreteTypedWorld.dexKey from by decide,
      show concreteTypedWorld.vaultKey ≠ bMkt from by decide,
      show concreteTypedWorld.vaultKey ≠ bLoser from by decide,
      show concreteTypedWorld.vaultKey ≠ bWin1 from by decide,
      show concreteTypedWorld.vaultKey ≠ bWin2 from by decide,
      show concreteTypedWorld.vaultKey ≠ bLiqTok from by decide,
      show concreteTypedWorld.vaultKey ≠ bMint from by decide],
    by
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel,
    by
      rw [dexOf, bDex_read]
      decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by
      rw [dexOf, bDex_read]
      decide +kernel,
    ?_, ?_⟩
  · intro k a ha hMkt _
    rcases bChain_acct_cases ha with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 136 _)) (by decide)
    · unfold MktGlobalInv mktOf
      rw [bMkt_read]
      decide
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 976 _)) (by decide)
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 976 _)) (by decide)
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 976 _)) (by decide)
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 165 _)) (by decide)
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 82 _)) (by decide)
    · exact absurd (hMkt.2.1.symm.trans (wSparse_size 165 _)) (by decide)
    · exact absurd hMkt.2.1 (by decide)
  · intro k a ha hPfl _
    rcases bChain_acct_cases ha with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hPfl.2.1.symm.trans (wSparse_size 136 _)) (by decide)
    · exact absurd (hPfl.2.1.symm.trans (wSparse_size 464 _)) (by decide)
    · exact bPfl1_mm_exact bLoserAcct bOwnerL 0 0 0 0 SIDE_SHORT 2000000
        (K_ZERO + 100 * K_SCALE) rfl bLoser_hdr bLoser_slot0
    · exact bPfl1_mm_exact bWin1Acct bOwnerW1 100 50 50 50 SIDE_LONG 1000000
        K_ZERO rfl bWin1_hdr bWin1_slot0
    · exact bPfl1_mm_exact bWin2Acct bOwnerW2 100 50 50 50 SIDE_LONG 1000000
        K_ZERO rfl bWin2_hdr bWin2_slot0
    · exact absurd (hPfl.2.1.symm.trans (wSparse_size 165 _)) (by decide)
    · exact absurd (hPfl.2.1.symm.trans (wSparse_size 82 _)) (by decide)
    · exact absurd (hPfl.2.1.symm.trans (wSparse_size 165 _)) (by decide)
    · exact absurd hPfl.2.1 (by decide)

#print axioms bMkt_creation_valid
#print axioms bChain_inv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBalancedHaircutFixture."

end Percolator.Verify.TypedBalancedHaircutFixture
