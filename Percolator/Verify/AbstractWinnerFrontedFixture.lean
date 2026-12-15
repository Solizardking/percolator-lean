import Percolator.Verify.AbstractWinnerFrontedSetup
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
Concrete fronting-enabled (`maxFrontBps = 5000`, `insFronted = 10_000 > 0`) fixtures on
`concreteTypedWorld` (real SHA-256 vault PDA at bump 255, real Ed25519 off-curve vault PDA,
on-curve RFC 8032 Ed25519 trader signer `fOwnerWKey`, real compiled `OracleAmmMatcher.entrypoint`):
  1. `fChain0` (Issue #162): 1-leg Long BTC (`execPrice = 999_500`, `payout = 254_500`).
  2. `mChain0` (Issue #168 Long): 2-leg Long BTC + Short ETH (`minMm = 1000`, `maxStaleness = 1000`).
  3. `sChain0` (Issue #168 Short): 2-leg Short BTC + Long ETH (direct Op 23 fronted realization).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup

def fProgId : Pubkey := concreteTypedWorld.progId
def fDexKey : Pubkey := concreteTypedWorld.dexKey
def fVaultKey : Pubkey := concreteTypedWorld.vaultKey

/-- On-curve RFC 8032 Ed25519 trader signer key. -/
def fOwnerWKey : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩

def fMktKey : Pubkey := ⟨201, 0, 0, 0⟩
def fPflWKey : Pubkey := ⟨202, 0, 0, 0⟩
def fLpPflKey : Pubkey := ⟨203, 0, 0, 0⟩
def fLpOwnerKey : Pubkey := ⟨204, 0, 0, 0⟩
def fMatcherProgKey : Pubkey := ⟨205, 0, 0, 0⟩
def fMatcherCtxKey : Pubkey := ⟨206, 0, 0, 0⟩
def fFeedKey : Pubkey := ⟨207, 0, 0, 0⟩
def fFeedOwnerKey : Pubkey := ⟨208, 0, 0, 0⟩
def fTokWKey : Pubkey := ⟨209, 0, 0, 0⟩
def fMintKey : Pubkey := ⟨210, 0, 0, 0⟩
def fOracleKey : Pubkey := ⟨211, 0, 0, 0⟩
def fRewardRecip : Pubkey := ⟨212, 0, 0, 0⟩
def mEthMktKey : Pubkey := ⟨213, 0, 0, 0⟩

def fKeys : WinnerFrontedKeys where
  pid := fProgId
  dexKey := fDexKey
  mktKey := fMktKey
  pflWKey := fPflWKey
  ownerWKey := fOwnerWKey
  lpPflKey := fLpPflKey
  matcherProgKey := fMatcherProgKey
  matcherCtxKey := fMatcherCtxKey
  feedKey := fFeedKey
  tokWKey := fTokWKey
  mintKey := fMintKey
  vaultKey := fVaultKey
  tokProgKey := splTokenProgId

def mkDexPieces (nextMkt vltBal totCap totIns : UInt64) : List BufPiece :=
  [.word (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40)),
   .pub fMintKey, .pub fVaultKey,
   .word nextMkt, .word 3, .word vltBal, .word totCap, .word totIns, .word 0, .word 0, .word 0]

def fDexPieces : List BufPiece := mkDexPieces 2 610000 600000 10000
def mDexPieces : List BufPiece := mkDexPieces 3 670000 650000 20000

def mkMktPieces (mktId kL kS insFr cumFr : UInt64) : List BufPiece :=
  [.word (MAGIC_MARKET.toUInt64 ||| ((5000 : UInt64) <<< 48)),
   .word mktId, .pub fDexKey, .pub fOracleKey,
   .word 1000000, .word 99, .word 0, .word 100, .word 1000, .word 0,
   .word 1000, .word 500, .word 0, .word 0, .word 1000, .word 10000000,
   .word 0, .word 10000, .word 0, .word 0,
   .word 1000000, .word 1000000, .word 1000000, .word 1000000,
   .word ADL_ONE, .word ADL_ONE, .word kL, .word kS,
   .word 0, .word 0, .word 2, .word 1000, .word 0, .pub fRewardRecip,
   .word 0, .word 0, .word insFr, .zeros 32, .word 0, .zeros 32,
   .word cumFr, .word 0, .word 0]

def fMktPieces : List BufPiece := mkMktPieces 1 (K_ZERO + 50000000) (K_ZERO - 50000000) 10000 10000
def sMktPieces : List BufPiece := mkMktPieces 1 (K_ZERO - 50000000) (K_ZERO + 50000000) 10000 10000
def mEthMktPieces : List BufPiece := mkMktPieces 2 K_ZERO K_ZERO 0 0

def mkLegPieces (mktId : UInt64) (mktKey : Pubkey) (side : UInt8) : List BufPiece :=
  [.word ((1 : UInt64) ||| (side.toUInt64 <<< 8)), .word mktId, .pub mktKey,
   .word 1000000, .word K_ZERO, .word 0, .word 50000, .word 100000, .word 100, .word 50000]

def fTakerPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)),
   .word 1, .word 50000, .pub fDexKey, .pub fOwnerWKey,
   .word 200000, .word 50000, .word 100000, .zeros 32] ++
  mkLegPieces 1 fMktKey SIDE_LONG ++ [.zeros (7 * 104)]

def mTakerPieces (side0 side1 : UInt8) : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((2 : UInt64) <<< 32)),
   .word 1, .word 100000, .pub fDexKey, .pub fOwnerWKey,
   .word 200000, .word 100000, .word 200000, .zeros 32] ++
  mkLegPieces 1 fMktKey side0 ++ mkLegPieces 2 mEthMktKey side1 ++ [.zeros (6 * 104)]

def mkLpPieces (side : UInt8) : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)),
   .word 2, .word 50000, .pub fDexKey, .pub fLpOwnerKey,
   .word 300000, .word 50000, .word 100000, .pub fMatcherCtxKey] ++
  mkLegPieces 1 fMktKey side ++ [.zeros (7 * 104)]

def fFeedPieces : List BufPiece := [.word MAGIC_FEED.toUInt64, .word 1000000, .word 0, .word 100]

def fAmmSlot0Pieces : List BufPiece :=
  [.word (((10 : UInt64) <<< 32) ||| ((1000 : UInt64) <<< 48)),
   .word 2000000, .word 1000000, .word 1000, .word 500,
   .pub fFeedKey, .pub fFeedOwnerKey, .zeros 32,
   .word 1000000, .word 100, .zeros 24, .word 500]

def mkAmmCtxPieces (baseSpr redSpr : UInt64) : List BufPiece :=
  [.word MAGIC_MRET.toUInt64, .zeros 72,
   .pub fLpPflKey, .pub fDexKey,
   .word baseSpr, .word redSpr, .word 10, .word ((1 : UInt64) <<< 8), .word 1,
   .zeros 56, .word 10, .word 0, .word 20000, .zeros 8,
   .pub fProgId, .zeros 64, .word 100, .word 10000000] ++
  fAmmSlot0Pieces ++ [.zeros (1856 - 568)]

def fTokPieces (auth : Pubkey) (amt : UInt64) : List BufPiece :=
  [.pub fMintKey, .pub auth, .word amt, .zeros 36, .u8 1, .zeros 56]

def fMintPieces : List BufPiece := [.zeros 45, .u8 1, .zeros 36]

def fDexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces fDexPieces)
def mDexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces mDexPieces)
def fMktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces fMktPieces)
def sMktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces sMktPieces)
def mEthMktAcct : ChainAcct := mkAcct mEthMktKey fProgId 1000000 (baOfPieces mEthMktPieces)
def fPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces fTakerPieces)
def mPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces (mTakerPieces SIDE_LONG SIDE_SHORT))
def sPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces (mTakerPieces SIDE_SHORT SIDE_LONG))
def fOwnerWAcct : ChainAcct := mkAcct fOwnerWKey systemProgId 1000000 .empty
def fLpPflAcct : ChainAcct := mkAcct fLpPflKey fProgId 1000000 (baOfPieces (mkLpPieces SIDE_SHORT))
def sLpPflAcct : ChainAcct := mkAcct fLpPflKey fProgId 1000000 (baOfPieces (mkLpPieces SIDE_LONG))
def fMatcherProgAcct : ChainAcct := mkAcct fMatcherProgKey systemProgId 1000000 .empty true
def fMatcherCtxAcct : ChainAcct := mkAcct fMatcherCtxKey fMatcherProgKey 1000000 (baOfPieces (mkAmmCtxPieces 10 10))
def mMatcherCtxAcct : ChainAcct := mkAcct fMatcherCtxKey fMatcherProgKey 1000000 (baOfPieces (mkAmmCtxPieces 5 5))
def fFeedAcct : ChainAcct := mkAcct fFeedKey fFeedOwnerKey 1000000 (baOfPieces fFeedPieces)
def fTokWAcct : ChainAcct := mkAcct fTokWKey splTokenProgId 1000000 (baOfPieces (fTokPieces fOwnerWKey 500000))
def fMintAcct : ChainAcct := mkAcct fMintKey splTokenProgId 1000000 (baOfPieces fMintPieces)
def fVaultAcct : ChainAcct := mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 620000))
def mVaultAcct : ChainAcct := mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 680000))

def fAccts : List ChainAcct :=
  [fDexAcct, fPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct, fMatcherCtxAcct,
   fMktAcct, fFeedAcct, fTokWAcct, fMintAcct, fVaultAcct]

def mAccts : List ChainAcct :=
  [mDexAcct, mPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct, mMatcherCtxAcct,
   fMktAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct]

def sAccts : List ChainAcct :=
  [mDexAcct, sPflWAcct, fOwnerWAcct, sLpPflAcct, fMatcherProgAcct, mMatcherCtxAcct,
   sMktAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct]

def fChain0 : Chain := mkChain 100 fAccts
def mChain0 : Chain := mkChain 100 mAccts
def sChain0 : Chain := mkChain 100 sAccts

def fMetas23 : List TxAccMeta :=
  op23AmmMetas fDexKey fPflWKey fOwnerWKey fLpPflKey fMatcherProgKey fMatcherCtxKey fMktKey fFeedKey

def fOp23Ix : ByteArray := baOfPieces [.u8 23, .u8 1, .u8 1, .u8 1, .word 1000000, .word 0]
def sOp23Ix : ByteArray := baOfPieces [.u8 23, .u8 1, .u8 1, .u8 0, .word 1000000, .word 0]

abbrev fRealOracleAmmCpi : VerifyCpiHandler := oracleAmmCpiHandler fMatcherProgKey 100

private def mkSpec (w sg ex : UInt8) (k o : Pubkey) (len : UInt64) : SerializedAccSpec :=
  { isWritable := w, isSigner := sg, isExecutable := ex, key := k, owner := o, lamports := 1000000, dataLen := len }

def fSpec0 : SerializedAccSpec := mkSpec 1 0 0 fDexKey fProgId 136
def fSpec1 : SerializedAccSpec := mkSpec 1 0 0 fPflWKey fProgId 976
def fSpec2 : SerializedAccSpec := mkSpec 0 1 0 fOwnerWKey systemProgId 0
def fSpec3 : SerializedAccSpec := mkSpec 1 0 0 fLpPflKey fProgId 976
def fSpec4 : SerializedAccSpec := mkSpec 0 0 1 fMatcherProgKey systemProgId 0
def fSpec5 : SerializedAccSpec := mkSpec 1 0 0 fMatcherCtxKey fMatcherProgKey 1856
def fSpec6 : SerializedAccSpec := mkSpec 1 0 0 fMktKey fProgId 464
def fSpec7 : SerializedAccSpec := mkSpec 0 0 0 fFeedKey fFeedOwnerKey 32

def fSpecs23 : List SerializedAccSpec := [fSpec0, fSpec1, fSpec2, fSpec3, fSpec4, fSpec5, fSpec6, fSpec7]

def mkDpairs23 (dexP takerP lpP ctxP mktP : List BufPiece) :
    List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexP, 136, fSpec0), (takerP, 976, fSpec1), ([], 0, fSpec2), (lpP, 976, fSpec3),
   ([], 0, fSpec4), (ctxP, 1856, fSpec5), (mktP, 464, fSpec6), (fFeedPieces, 32, fSpec7)]

def fDpairs23 := mkDpairs23 fDexPieces fTakerPieces (mkLpPieces SIDE_SHORT) (mkAmmCtxPieces 10 10) fMktPieces
def mDpairs23 :=
  mkDpairs23 mDexPieces (mTakerPieces SIDE_LONG SIDE_SHORT) (mkLpPieces SIDE_SHORT) (mkAmmCtxPieces 5 5) fMktPieces
def sDpairs23 :=
  mkDpairs23 mDexPieces (mTakerPieces SIDE_SHORT SIDE_LONG) (mkLpPieces SIDE_LONG) (mkAmmCtxPieces 5 5) sMktPieces

def fFastState0 : SvmState :=
  fastSerializeTxWithCpi fChain0 fSpecs23 fDpairs23 8 (totalAccsBytes fSpecs23) fOp23Ix fProgId fRealOracleAmmCpi
def mFastState0 : SvmState :=
  fastSerializeTxWithCpi mChain0 fSpecs23 mDpairs23 8 (totalAccsBytes fSpecs23) fOp23Ix fProgId fRealOracleAmmCpi
def sFastState0 : SvmState :=
  fastSerializeTxWithCpi sChain0 fSpecs23 sDpairs23 8 (totalAccsBytes fSpecs23) sOp23Ix fProgId fRealOracleAmmCpi

theorem fSerialize_eq_fast :
    serializeTxWithCpi fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi = fFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 fDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : fDpairs23.length = 8 := rfl
    omega

theorem mSerialize_eq_fast :
    serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi = mFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 mDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : mDpairs23.length = 8 := rfl
    omega

theorem sSerialize_eq_fast :
    serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi = sFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 sDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : sDpairs23.length = 8 := rfl
    omega

theorem fDistinct12 : [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey, fKeys.ownerWKey, fKeys.lpPflKey,
    fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey, fKeys.tokWKey, fKeys.mintKey,
    fKeys.vaultKey, fKeys.tokProgKey].Nodup := by decide +kernel

theorem fDistinct8 : [fDexKey, fPflWKey, fOwnerWKey, fLpPflKey, fMatcherProgKey,
    fMatcherCtxKey, fMktKey, fFeedKey].Nodup := by decide +kernel

theorem fOwnerW_onCurve : ¬ ConcreteIsOffCurvePda fOwnerWKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem fSplPre : WinnerFrontedSplPre fKeys fDexAcct fTokWAcct fMintAcct fVaultAcct :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    (by
      have hB : (Dex.readBytes fDexAcct.data).vaultBump = 255 := by decide +kernel
      rw [hB]
      exact concreteTypedWorld.hVaultDerived),
    concreteTypedWorld.hVaultOff, fun h => absurd h (by decide +kernel)⟩

theorem mSplPre : WinnerFrontedSplPre fKeys mDexAcct fTokWAcct fMintAcct mVaultAcct :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    (by
      have hB : (Dex.readBytes mDexAcct.data).vaultBump = 255 := by decide +kernel
      rw [hB]
      exact concreteTypedWorld.hVaultDerived),
    concreteTypedWorld.hVaultOff, fun h => absurd h (by decide +kernel)⟩

#print axioms fSerialize_eq_fast
#print axioms mSerialize_eq_fast
#print axioms sSerialize_eq_fast
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedFixture."

end Percolator.Verify.AbstractWinnerFrontedFixture
