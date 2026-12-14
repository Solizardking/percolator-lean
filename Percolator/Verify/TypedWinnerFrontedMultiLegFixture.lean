import Percolator.Verify.TypedWinnerFrontedFixture
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg cross-portfolio fixtures for Issue #168 on `concreteTypedWorld`:
  - **Fixture 1 (`mChain0`, `takerIsLong = 1`)**: Alice holds Long BTC (slot 0, market 1,
    `maxFrontBps = 5000`, `insFronted = 10_000`) + Short ETH (slot 1, market 2, `minMm = 1000`,
    `maxStaleness = 1000`, fresh-priced at `lastOracleSlot = 99`, `cachedIm = 100_000`,
    `lockedMm = 50_000`). BTC rallies, so she closes Long BTC against the AMM (`mode = 1`,
    `takerIsLong = 1`), realizes via Op 10 fronted branch, and withdraws partial `w` via Op 7
    while Short ETH stays open and margined!
  - **Fixture 2 (`sChain0`, `takerIsLong = 0`)**: Alice holds Short BTC (slot 0, market 1,
    BTC dropped so Short wins `+5_000`) + Long ETH (slot 1, market 2). She closes Short BTC
    against Long LP (`mode = 1`, `takerIsLong = 0`), where Long LP's loss replenishes fronting
    capacity and Op 23 directly realizes Short's `+5_000` via fronting, followed by partial Op 7
    withdrawal while Long ETH stays open and margined!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedWinnerFrontedOp23Helpers
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWinnerFrontedFixture

/-- Second active market key (ETH, `marketId = 2`) for the open sibling leg. -/
def mEthMktKey : Pubkey := ⟨213, 0, 0, 0⟩

/-- Dex (`136` bytes): `vaultBump = 255`, `decimals = 0`, `vaultBalance = 670_000`
    (`= totalCapital 650_000 + totalInsurance 20_000`, satisfying `DexBucketsConserved`). -/
def mDexPieces : List BufPiece :=
  [.word (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40)),
   .pub fMintKey, .pub fVaultKey,
   .word 3, .word 3, .word 670000, .word 650000, .word 20000, .word 0, .word 0, .word 0]

/-- Second active market (ETH, `464` bytes): `marketId = 2`, `status = STATUS_ACTIVE`,
    `maxFrontBps = 5000`, `insurance = 10_000`, `markPrice = 1_000_000`, `lastOracleSlot = 99`,
    `maxStaleness = 1000`, `imBps = 1000`, `mmBps = 500`, `minMm = 1000`, `kLong = kShort = K_ZERO`. -/
def mEthMktPieces : List BufPiece :=
  [.word (MAGIC_MARKET.toUInt64 ||| ((5000 : UInt64) <<< 48)),
   .word 2, .pub fDexKey, .pub fOracleKey,
   .word 1000000, .word 99, .word 0, .word 100, .word 1000, .word 0,
   .word 1000, .word 500, .word 0, .word 0, .word 1000, .word 10000000,
   .word 0, .word 10000, .word 0, .word 0,
   .word 1000000, .word 1000000, .word 1000000, .word 1000000,
   .word ADL_ONE, .word ADL_ONE,
   .word K_ZERO, .word K_ZERO,
   .word 0, .word 0, .word 2, .word 1000, .word 0, .pub fRewardRecip,
   .word 0, .word 0, .word 0, .zeros 32, .word 0, .zeros 32,
   .word 0, .word 0, .word 0]

/-- ETH leg (slot 1, `104` bytes): `marketId = 2`, `market = mEthMktKey`, `rawBasis = 1_000_000`,
    `entryK = K_ZERO`, `cachedMm = 50_000`, `cachedIm = 100_000`, `lastRefreshSlot = 100`,
    `lockedMm = 50_000`. -/
def mEthLegPieces (side : UInt8) : List BufPiece :=
  [.word ((1 : UInt64) ||| (side.toUInt64 <<< 8)), .word 2, .pub mEthMktKey,
   .word 1000000, .word K_ZERO, .word 0, .word 50000, .word 100000, .word 100, .word 50000]

/-- 2-leg trader portfolio (`976` bytes): `legCount = 2`, `capital = 200_000`,
    `totalLockedMm = 100_000`, `totalMm = 100_000`, `totalIm = 200_000`.
    Slot 0: `side0` BTC (market 1). Slot 1: `side1` ETH (market 2). -/
def mTakerPieces (side0 side1 : UInt8) : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((2 : UInt64) <<< 32)),
   .word 1, .word 100000, .pub fDexKey, .pub fOwnerWKey,
   .word 200000, .word 100000, .word 200000, .zeros 32] ++
  fLegPieces side0 ++ mEthLegPieces side1 ++ [.zeros (6 * 104)]

/-- Short-winner BTC market (`464` bytes): BTC dropped so `kLong = K_ZERO - 50_000_000`,
    `kShort = K_ZERO + 50_000_000`, `maxFrontBps = 5000`, `insFronted = 10_000`, `minMm = 1000`,
    `maxStaleness = 1000`. -/
def sMktPieces : List BufPiece :=
  [.word (MAGIC_MARKET.toUInt64 ||| ((5000 : UInt64) <<< 48)),
   .word 1, .pub fDexKey, .pub fOracleKey,
   .word 1000000, .word 99, .word 0, .word 100, .word 1000, .word 0,
   .word 1000, .word 500, .word 0, .word 0, .word 1000, .word 10000000,
   .word 0, .word 10000, .word 0, .word 0,
   .word 1000000, .word 1000000, .word 1000000, .word 1000000,
   .word ADL_ONE, .word ADL_ONE,
   .word (K_ZERO - 50000000), .word (K_ZERO + 50000000),
   .word 0, .word 0, .word 2, .word 1000, .word 0, .pub fRewardRecip,
   .word 0, .word 0, .word 10000, .zeros 32, .word 0, .zeros 32,
   .word 10000, .word 0, .word 0]

/-- Long AMM LP portfolio (`976` bytes) for Fixture 2 (`takerIsLong = 0`). -/
def sLpPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)),
   .word 2, .word 50000, .pub fDexKey, .pub fLpOwnerKey,
   .word 300000, .word 50000, .word 100000, .pub fMatcherCtxKey] ++
  fLegPieces SIDE_LONG ++ [.zeros (7 * 104)]

/-- OracleAmmMatcher context (`1856` bytes) with `baseSpreadBps = 5`, `reduceSpreadBps = 5`,
    `maxSkewBps = 10` so a reducing fill at 50% LP inventory quotes exact mark `1_000_000`. -/
def mAmmCtxPieces : List BufPiece :=
  [.word MAGIC_MRET.toUInt64, .zeros 72,
   .pub fLpPflKey, .pub fDexKey,
   .word 5, .word 5, .word 10, .word ((1 : UInt64) <<< 8), .word 1,
   .zeros 56, .word 10, .word 0, .word 20000, .zeros 8,
   .pub fProgId, .zeros 64, .word 100, .word 10000000] ++
  fAmmSlot0Pieces ++ [.zeros (1856 - 568)]

def mMatcherCtxAcct : ChainAcct :=
  mkAcct fMatcherCtxKey fMatcherProgKey 1000000 (baOfPieces mAmmCtxPieces)

def mDexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces mDexPieces)
def mEthMktAcct : ChainAcct := mkAcct mEthMktKey fProgId 1000000 (baOfPieces mEthMktPieces)
def mPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces (mTakerPieces SIDE_LONG SIDE_SHORT))
def mVaultAcct : ChainAcct := mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 680000))

def sMktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces sMktPieces)
def sPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces (mTakerPieces SIDE_SHORT SIDE_LONG))
def sLpPflAcct : ChainAcct := mkAcct fLpPflKey fProgId 1000000 (baOfPieces sLpPieces)

def mAccts : List ChainAcct :=
  [mDexAcct, mPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct, mMatcherCtxAcct,
   fMktAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct]

def sAccts : List ChainAcct :=
  [mDexAcct, sPflWAcct, fOwnerWAcct, sLpPflAcct, fMatcherProgAcct, mMatcherCtxAcct,
   sMktAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct]

def mChain0 : Chain := mkChain 100 mAccts
def sChain0 : Chain := mkChain 100 sAccts

/-- Op 23 for Fixture 2 (`k = 1`, `mode = 1`, `takerIsLong = 0`, `maxQty = 1_000_000`, `limitPrice = 0`). -/
def sOp23Ix : ByteArray :=
  baOfPieces [.u8 23, .u8 1, .u8 1, .u8 0, .word 1000000, .word 0]

def mDpairs23 : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(mDexPieces, 136, fSpec0), (mTakerPieces SIDE_LONG SIDE_SHORT, 976, fSpec1), ([], 0, fSpec2),
   (fLpPieces, 976, fSpec3), ([], 0, fSpec4), (mAmmCtxPieces, 1856, fSpec5),
   (fMktPieces, 464, fSpec6), (fFeedPieces, 32, fSpec7)]

def sDpairs23 : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(mDexPieces, 136, fSpec0), (mTakerPieces SIDE_SHORT SIDE_LONG, 976, fSpec1), ([], 0, fSpec2),
   (sLpPieces, 976, fSpec3), ([], 0, fSpec4), (mAmmCtxPieces, 1856, fSpec5),
   (sMktPieces, 464, fSpec6), (fFeedPieces, 32, fSpec7)]

def mFastState0 : SvmState :=
  fastSerializeTxWithCpi mChain0 fSpecs23 mDpairs23 8 (totalAccsBytes fSpecs23) fOp23Ix fProgId
    fRealOracleAmmCpi

def sFastState0 : SvmState :=
  fastSerializeTxWithCpi sChain0 fSpecs23 sDpairs23 8 (totalAccsBytes fSpecs23) sOp23Ix fProgId
    fRealOracleAmmCpi

theorem mSerialize_eq_fast :
    serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi =
      mFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 mDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : mDpairs23.length = 8 := rfl
    omega

theorem sSerialize_eq_fast :
    serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi =
      sFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 sDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : sDpairs23.length = 8 := rfl
    omega

theorem mDistinct12 : [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey, fKeys.ownerWKey, fKeys.lpPflKey,
    fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey, fKeys.tokWKey, fKeys.mintKey,
    fKeys.vaultKey, fKeys.tokProgKey].Nodup := by
  decide +kernel

theorem mOwnerW_onCurve : ¬ ConcreteIsOffCurvePda fOwnerWKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem mChain0_inv : concreteTypedWorld.Inv mChain0 := by
  refine ⟨mDexAcct, mVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    (by
      unfold DexBucketsConserved
      decide +kernel), rfl,
    (by
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro k a ha hMkt _
    change mAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel),
        fun h => absurd h (by decide +kernel)⟩
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel),
        fun h => absurd h (by decide +kernel)⟩
  · intro k a ha hPfl _
    change mAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)

#print axioms mSerialize_eq_fast
#print axioms sSerialize_eq_fast
#print axioms mChain0_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegFixture."

end Percolator.Verify.TypedWinnerFrontedMultiLegFixture
