import Percolator.Verify.TypedWinnerFrontedSetup
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedOp23LpGrowWitnessFixture
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
Concrete fronting-enabled (`maxFrontBps = 5000`, `insFronted = 10_000 > 0`) fixture for Issue #162
on `concreteTypedWorld` (real SHA-256 vault PDA at bump 255, real Ed25519 off-curve vault PDA,
on-curve RFC 8032 Ed25519 trader signer `⟨13189549630638545623, 4181421597044657109,
2676166062905680142, 1896305677284541103⟩`, real compiled `OracleAmmMatcher.entrypoint` CPI).
Uses `WitnessAuto.baOfPieces` and `WitnessAuto.fastSerializeTxWithCpi` (zero `#eval` on `serializeTx`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedWinnerFrontedOp23Helpers
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedOp23LpGrowWitnessFixture (gAcctByte gCopyRangeMem)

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

/-- Dex (`136` bytes): `vaultBump = 255`, `decimals = 0`, `vaultBalance = 620_000`,
    `totalCapital = 600_000`, `totalInsurance = 10_000`, `totalResidual = 0`. -/
def fDexPieces : List BufPiece :=
  [.word (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40)),
   .pub fMintKey, .pub fVaultKey,
   .word 2, .word 3, .word 620000, .word 600000, .word 10000, .word 0, .word 0, .word 0]

/-- Market (`464` bytes): `status = STATUS_ACTIVE`, `maxFrontBps = 5000`, `insurance = 10_000`,
    `insFronted = 10_000 > 0`, `cumFronted = 10_000`, `realizedPool = 0`, `totalPosPnl = 0`,
    `markPrice = 1_000_000`, `kLong = K_ZERO + 50_000_000`, `kShort = K_ZERO - 50_000_000`. -/
def fMktPieces : List BufPiece :=
  [.word (MAGIC_MARKET.toUInt64 ||| ((5000 : UInt64) <<< 48)),
   .word 1, .pub fDexKey, .pub fOracleKey,
   .word 1000000, .word 99, .word 0, .word 100, .word 1000, .word 0,
   .word 1000, .word 500, .word 0, .word 0, .word 1000, .word 10000000,
   .word 0, .word 10000, .word 0, .word 0,
   .word 1000000, .word 1000000, .word 1000000, .word 1000000,
   .word ADL_ONE, .word ADL_ONE,
   .word (K_ZERO + 50000000), .word (K_ZERO - 50000000),
   .word 0, .word 0, .word 2, .word 1000, .word 0, .pub fRewardRecip,
   .word 0, .word 0, .word 10000, .zeros 32, .word 0, .zeros 32,
   .word 10000, .word 0, .word 0]

def fLegPieces (side : UInt8) : List BufPiece :=
  [.word ((1 : UInt64) ||| (side.toUInt64 <<< 8)), .word 1, .pub fMktKey,
   .word 1000000, .word K_ZERO, .word 0, .word 50000, .word 100000, .word 100, .word 50000]

/-- Winning Long trader portfolio (`976` bytes): `capital = 200_000`, `lockedMm = 50_000`. -/
def fTakerPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)),
   .word 1, .word 50000, .pub fDexKey, .pub fOwnerWKey,
   .word 200000, .word 50000, .word 100000, .zeros 32] ++
  fLegPieces SIDE_LONG ++ [.zeros (7 * 104)]

/-- Short AMM LP portfolio (`976` bytes): `capital = 300_000`, `lockedMm = 50_000`. -/
def fLpPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)),
   .word 2, .word 50000, .pub fDexKey, .pub fLpOwnerKey,
   .word 300000, .word 50000, .word 100000, .pub fMatcherCtxKey] ++
  fLegPieces SIDE_SHORT ++ [.zeros (7 * 104)]

/-- Oracle feed (`32` bytes): `MAGIC_FEED`, `price = 1_000_000`, `conf = 0`, `slot = 100`. -/
def fFeedPieces : List BufPiece :=
  [.word MAGIC_FEED.toUInt64, .word 1000000, .word 0, .word 100]

/-- OracleAmmMatcher slot 0 (`184` bytes). -/
def fAmmSlot0Pieces : List BufPiece :=
  [.word (((10 : UInt64) <<< 32) ||| ((1000 : UInt64) <<< 48)),
   .word 2000000, .word 1000000, .word 1000, .word 500,
   .pub fFeedKey, .pub fFeedOwnerKey, .zeros 32,
   .word 1000000, .word 100, .zeros 24, .word 500]

/-- OracleAmmMatcher context (`1856` bytes). -/
def fAmmCtxPieces : List BufPiece :=
  [.word MAGIC_MRET.toUInt64, .zeros 72,
   .pub fLpPflKey, .pub fDexKey,
   .word 10, .word 10, .word 10, .word ((1 : UInt64) <<< 8), .word 1,
   .zeros 56, .word 10, .word 0, .word 20000, .zeros 8,
   .pub fProgId, .zeros 64, .word 100, .word 10000000] ++
  fAmmSlot0Pieces ++ [.zeros (1856 - 568)]

def fTokPieces (auth : Pubkey) (amt : UInt64) : List BufPiece :=
  [.pub fMintKey, .pub auth, .word amt, .zeros 36, .u8 1, .zeros 56]

def fMintPieces : List BufPiece :=
  [.zeros 45, .u8 1, .zeros 36]

def fDexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces fDexPieces)
def fMktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces fMktPieces)
def fPflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces fTakerPieces)
def fOwnerWAcct : ChainAcct := mkAcct fOwnerWKey systemProgId 1000000 .empty
def fLpPflAcct : ChainAcct := mkAcct fLpPflKey fProgId 1000000 (baOfPieces fLpPieces)
def fMatcherProgAcct : ChainAcct := mkAcct fMatcherProgKey systemProgId 1000000 .empty true
def fMatcherCtxAcct : ChainAcct := mkAcct fMatcherCtxKey fMatcherProgKey 1000000 (baOfPieces fAmmCtxPieces)
def fFeedAcct : ChainAcct := mkAcct fFeedKey fFeedOwnerKey 1000000 (baOfPieces fFeedPieces)
def fTokWAcct : ChainAcct := mkAcct fTokWKey splTokenProgId 1000000 (baOfPieces (fTokPieces fOwnerWKey 500000))
def fMintAcct : ChainAcct := mkAcct fMintKey splTokenProgId 1000000 (baOfPieces fMintPieces)
def fVaultAcct : ChainAcct := mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 620000))

def fAccts : List ChainAcct :=
  [fDexAcct, fPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct, fMatcherCtxAcct,
   fMktAcct, fFeedAcct, fTokWAcct, fMintAcct, fVaultAcct]

def fChain0 : Chain := mkChain 100 fAccts

def fMetas23 : List TxAccMeta :=
  op23AmmMetas fDexKey fPflWKey fOwnerWKey fLpPflKey fMatcherProgKey fMatcherCtxKey fMktKey fFeedKey

/-- Op 23 (`k = 1`, `mode = 1`, `takerIsLong = 1`, `maxQty = 1_000_000`, `limitPrice = 0`). -/
def fOp23Ix : ByteArray :=
  baOfPieces [.u8 23, .u8 1, .u8 1, .u8 1, .word 1000000, .word 0]

/-- Marshaled `OracleAmmMatcher` CPI input state built verbatim from live `mem`. -/
def fAmmState0 (mem : Ptr → UInt8) (ctxPtr lpPtr reqPtr reqLen : UInt64) : SvmState :=
  let reqByte (off : Nat) : UInt8 := mem (reqPtr + UInt64.ofNat off)
  let ctxByte (off : Nat) : UInt8 := mem (ctxPtr + UInt64.ofNat off)
  let lpByte (off : Nat) : UInt8 := mem (lpPtr + UInt64.ofNat off)
  let feedByte (off : Nat) : UInt8 := readPieces fFeedPieces off
  let ammMem : Ptr → UInt8 := fun a =>
    if a.toNat < ACC_MEM_LO.toNat then 0
    else
      let off := a.toNat - ACC_MEM_LO.toNat
      if off < 8 then u64Byte 3 off
      else if off < 12200 then gAcctByte fMatcherCtxKey fMatcherProgKey false true false 1856 ctxByte (off - 8)
      else if off < 22568 then gAcctByte fFeedKey fFeedOwnerKey false false false 32 feedByte (off - 12200)
      else if off < 33880 then gAcctByte fLpPflKey fProgId false false false 976 lpByte (off - 22568)
      else if off < 33888 then u64Byte reqLen (off - 33880)
      else if off < 33888 + reqLen.toNat then reqByte (off - 33888)
      else if off < 33888 + reqLen.toNat + 32 then pubkeyByte fMatcherProgKey (off - (33888 + reqLen.toNat))
      else 0
  { SvmState.empty with mem := ammMem, stackSp := STACK_MEM_HI, slot := 100 }

/-- Real compiled `OracleAmmMatcher.entrypoint` CPI handler writing back all `1856` bytes of `matcherCtx`. -/
def fRealOracleAmmCpi : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | ctxInfo :: _ :: lpInfo :: _ =>
    let sAmm0 := fAmmState0 mem ctxInfo.dataPtr lpInfo.dataPtr inv.dataPtr inv.dataLen
    let (rc, sAmm1) := OracleAmmMatcher.entrypoint ACC_MEM_LO sAmm0
    if rc == 0 then
      (0, gCopyRangeMem mem sAmm1.mem ctxInfo.dataPtr (ACC_MEM_LO + 96) AmmOff.size.toNat)
    else (rc, mem)
  | _ => (1, mem)

def fSpec0 : SerializedAccSpec :=
  { isWritable := 1, key := fDexKey, owner := fProgId, lamports := 1000000, dataLen := 136 }
def fSpec1 : SerializedAccSpec :=
  { isWritable := 1, key := fPflWKey, owner := fProgId, lamports := 1000000, dataLen := 976 }
def fSpec2 : SerializedAccSpec :=
  { isSigner := 1, key := fOwnerWKey, owner := systemProgId, lamports := 1000000, dataLen := 0 }
def fSpec3 : SerializedAccSpec :=
  { isWritable := 1, key := fLpPflKey, owner := fProgId, lamports := 1000000, dataLen := 976 }
def fSpec4 : SerializedAccSpec :=
  { isExecutable := 1, key := fMatcherProgKey, owner := systemProgId, lamports := 1000000, dataLen := 0 }
def fSpec5 : SerializedAccSpec :=
  { isWritable := 1, key := fMatcherCtxKey, owner := fMatcherProgKey, lamports := 1000000, dataLen := 1856 }
def fSpec6 : SerializedAccSpec :=
  { isWritable := 1, key := fMktKey, owner := fProgId, lamports := 1000000, dataLen := 464 }
def fSpec7 : SerializedAccSpec := { key := fFeedKey, owner := fFeedOwnerKey, lamports := 1000000, dataLen := 32 }

def fSpecs23 : List SerializedAccSpec :=
  [fSpec0, fSpec1, fSpec2, fSpec3, fSpec4, fSpec5, fSpec6, fSpec7]

def fDpairs23 : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(fDexPieces, 136, fSpec0), (fTakerPieces, 976, fSpec1), ([], 0, fSpec2),
   (fLpPieces, 976, fSpec3), ([], 0, fSpec4), (fAmmCtxPieces, 1856, fSpec5),
   (fMktPieces, 464, fSpec6), (fFeedPieces, 32, fSpec7)]

/-- O(1) fast-serialized Op 23 pre-state, proved equal to `serializeTxWithCpi fChain0 ...`. -/
def fFastState0 : SvmState :=
  fastSerializeTxWithCpi fChain0 fSpecs23 fDpairs23 8 (totalAccsBytes fSpecs23) fOp23Ix fProgId
    fRealOracleAmmCpi

theorem fSerialize_eq_fast :
    serializeTxWithCpi fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi =
      fFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 fDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel)
    rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : fDpairs23.length = 8 := rfl
    omega

#print axioms fSerialize_eq_fast
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedFixture."

end Percolator.Verify.TypedWinnerFrontedFixture
