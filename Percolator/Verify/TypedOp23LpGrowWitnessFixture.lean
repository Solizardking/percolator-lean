import Percolator.Verify.TypedOp23LpGrowFlipDispatch

/-!
Concrete O(1) Solana ABI-serialized SVM transaction fixtures for Issue #157 non-vacuity witnesses:
- **Fixture A (Case A — LP Open from Flat, Taker Closes Long)**: post-ADL (`oiLong = 800_000 < 1_000_000`),
  multi-leg taker (`posPnl = 500`, `kLong > entryK`), flat LP, REAL `OracleAmmMatcher.entrypoint` CPI.
- **Fixture B (Case B — LP Grow Same Side, Taker Closes Short)**: post-ADL (`oiShort = 800_000 < 1_000_000`),
  multi-leg taker (`posPnl = 400`, `kShort > entryK`), LP Short `200_000 → 700_000`, REAL AMM CPI.
- **Fixture C (Case C — Linked 2-Tx LP Flip Short → Long)**: post-ADL, multi-leg taker closing
  Long (`qtyTotal = 400_000 = 200_000 + 200_000`), Tx 1 (`mode = 1`) closes LP Short `250_000` to
  flat via REAL `OracleAmmMatcher.entrypoint`, Tx 2 (`mode = 4`) opens LP Long `250_000` from live
  `sMid` via REAL `OracleAmmMatcher.entrypoint`. -/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher Percolator.OracleAdapter

def gProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
def gDexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
def gTakerPflKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000003, 0, 3⟩
def gTakerOwnerKey : Pubkey := ⟨0x504552435f544b52, 0x4f574e0000000004, 0, 4⟩
def gLpPflKey : Pubkey := ⟨0x504552435f4c505f, 0x50464c0000000005, 0, 5⟩
def gLpOwnerKey : Pubkey := ⟨0x504552435f4c505f, 0x4f574e0000000006, 0, 6⟩
def gMatcherProgId : Pubkey := ⟨0x504552435f4d5443, 0x4850520000000007, 0, 7⟩
def gMatcherCtxKey : Pubkey := ⟨0x504552435f4d5443, 0x4843540000000008, 0, 8⟩
def gMktKey : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000009, 0, 9⟩
def gMkt2Key : Pubkey := ⟨0x504552435f4d4b54, 0x000000000000000d, 0, 13⟩
def gFeedKey : Pubkey := ⟨0x504552435f464545, 0x440000000000000e, 0, 14⟩
def gFeedOwnerKey : Pubkey := ⟨0x504552435f464f57, 0x4e0000000000000f, 0, 15⟩
def gMintKey : Pubkey := ⟨0x504552435f4d4e54, 0x000000000000000a, 0, 10⟩
def gVaultKey : Pubkey := ⟨0x504552435f564c54, 0x000000000000000b, 0, 11⟩
def gOracleKey : Pubkey := ⟨0x504552435f4f5243, 0x000000000000000c, 0, 12⟩

def gPubByte (k : Pubkey) (off : Nat) : UInt8 :=
  u64Byte (match off / 8 with | 0 => k.w0 | 1 => k.w1 | 2 => k.w2 | _ => k.w3) (off % 8)

def gAcctByte (key owner : Pubkey) (sg wr ex : Bool) (dLen : UInt64)
    (df : Nat → UInt8) (off : Nat) : UInt8 :=
  if off == 0 then 0xFF
  else if off == 1 then if sg then 1 else 0
  else if off == 2 then if wr then 1 else 0
  else if off == 3 then if ex then 1 else 0
  else if off < 8 then 0
  else if off < 40 then gPubByte key (off - 8)
  else if off < 72 then gPubByte owner (off - 40)
  else if off < 80 then u64Byte 1000000 (off - 72)
  else if off < 88 then u64Byte dLen (off - 80)
  else if off < 88 + dLen.toNat then df (off - 88)
  else 0

def gDexByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) r
  else if off < 40 then gPubByte gMintKey (off - 8)
  else if off < 72 then gPubByte gVaultKey (off - 40)
  else if q == 9 then u64Byte 2 r
  else if q == 10 then u64Byte 3 r
  else if q == 11 then u64Byte 20000000 r
  else if q == 12 then u64Byte 19000000 r
  else if q == 14 then u64Byte 50000 r
  else 0

def gMktByte (mid oi raw adl kL kS activeLegs : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_MARKET.toUInt64 r
  else if q == 1 then u64Byte mid r
  else if off < 48 then gPubByte gDexKey (off - 16)
  else if off < 80 then gPubByte gOracleKey (off - 48)
  else if q == 10 then u64Byte 1000000 r
  else if q == 11 || q == 13 then u64Byte 99 r
  else if q == 14 || q == 16 || q == 20 then u64Byte 1000 r
  else if q == 17 || q == 24 || q == 37 then u64Byte 500 r
  else if q == 18 then u64Byte 10 r
  else if q == 21 then u64Byte 10000000 r
  else if q == 22 then u64Byte 50000 r
  else if q == 26 || q == 27 then u64Byte oi r
  else if q == 28 || q == 29 then u64Byte raw r
  else if q == 30 || q == 31 then u64Byte adl r
  else if q == 32 then u64Byte kL r
  else if q == 33 then u64Byte kS r
  else if q == 36 then u64Byte activeLegs r
  else 0

def gLegByte (mid : UInt64) (mktKey : Pubkey) (side : UInt8)
    (rawBasis posPnl cachedMm cachedIm lockedMm : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte ((1 : UInt64) ||| (side.toUInt64 <<< 8)) r
  else if q == 1 then u64Byte mid r
  else if off < 48 then gPubByte mktKey (off - 16)
  else if q == 6 then u64Byte rawBasis r
  else if q == 7 then u64Byte K_ZERO r
  else if q == 8 then u64Byte posPnl r
  else if q == 9 then u64Byte cachedMm r
  else if q == 10 then u64Byte cachedIm r
  else if q == 11 then u64Byte 100 r
  else if q == 12 then u64Byte lockedMm r
  else 0

def gTakerByte (side0 : UInt8) (raw0 posPnl0 : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 1 r
  else if q == 2 then u64Byte 30000 r
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gTakerOwnerKey (off - 56)
  else if q == 11 then u64Byte 500000 r
  else if q == 12 then u64Byte 30000 r
  else if q == 13 then u64Byte 60000 r
  else if off < 144 then 0
  else if off < 248 then gLegByte 1 gMktKey side0 raw0 posPnl0 25000 50000 25000 (off - 144)
  else if off < 352 then gLegByte 2 gMkt2Key SIDE_LONG 100000 0 5000 10000 5000 (off - 248)
  else 0

def gLpByte (hasLeg : Bool) (raw0 cachedMm0 cachedIm0 : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 2 r
  else if q == 2 then u64Byte cachedMm0 r
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gLpOwnerKey (off - 56)
  else if q == 11 then u64Byte 10000000 r
  else if q == 12 then u64Byte cachedMm0 r
  else if q == 13 then u64Byte cachedIm0 r
  else if off < 144 then gPubByte gMatcherCtxKey (off - 112)
  else if hasLeg && off < 248 then
    gLegByte 1 gMktKey SIDE_SHORT raw0 0 cachedMm0 cachedIm0 cachedMm0 (off - 144)
  else 0

def gFeedByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_FEED.toUInt64 r
  else if q == 1 then u64Byte 1000000 r
  else if q == 2 then 0
  else u64Byte 100 r

def gAmmSlot0Byte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (((10 : UInt64) <<< 32) ||| ((1000 : UInt64) <<< 48)) r
  else if q == 1 then u64Byte 2000000 r
  else if q == 2 || q == 17 then u64Byte 1000000 r
  else if q == 3 then u64Byte 1000 r
  else if q == 4 || q == 22 then u64Byte 500 r
  else if off < 72 then gPubByte gFeedKey (off - 40)
  else if off < 104 then gPubByte gFeedOwnerKey (off - 72)
  else if q == 18 then u64Byte 100 r
  else 0

def gAmmCtxByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_MRET.toUInt64 r
  else if off < 80 then 0
  else if off < 112 then gPubByte gLpPflKey (off - 80)
  else if off < 144 then gPubByte gDexKey (off - 112)
  else if q == 18 then u64Byte 20 r
  else if q == 19 || q == 20 || q == 30 then u64Byte 10 r
  else if q == 21 then u64Byte ((1 : UInt64) <<< 8) r
  else if q == 22 then u64Byte 1 r
  else if q == 32 then u64Byte 20000 r
  else if off >= 272 && off < 304 then gPubByte gProgId (off - 272)
  else if q == 46 then u64Byte 100 r
  else if q == 47 then u64Byte 10000000 r
  else if off >= 384 && off < 568 then gAmmSlot0Byte (off - 384)
  else 0

def gReadU64Mem (mem : Ptr → UInt8) (p : Ptr) : UInt64 :=
  (mem p).toUInt64 ||| ((mem (p + 1)).toUInt64 <<< 8) ||| ((mem (p + 2)).toUInt64 <<< 16) |||
  ((mem (p + 3)).toUInt64 <<< 24) ||| ((mem (p + 4)).toUInt64 <<< 32) |||
  ((mem (p + 5)).toUInt64 <<< 40) ||| ((mem (p + 6)).toUInt64 <<< 48) ||| ((mem (p + 7)).toUInt64 <<< 56)

def gWriteU64Mem (mem : Ptr → UInt8) (p v : UInt64) : Ptr → UInt8 := fun a =>
  if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then u64Byte v (a.toNat - p.toNat) else mem a

/-- Marshaled `OracleAmmMatcher` CPI input state built from live `mem` LP & request words (O(1) reads). -/
def gAmmState0 (mem : Ptr → UInt8) (lpPtr reqPtr reqLen : UInt64) : SvmState :=
  let rd := fun k : UInt64 => gReadU64Mem mem (reqPtr + k)
  let (w0, w1, w2, w3, w4) := (rd 0, rd 8, rd 16, rd 24, rd 32)
  let (w5, w6, w7, w8, w9) := (rd 40, rd 48, rd 56, rd 64, rd 72)
  let reqByte (off : Nat) : UInt8 :=
    let w := match off / 8 with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
      | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8 | _ => w9
    u64Byte w (off % 8)
  let lpCap := gReadU64Mem mem (lpPtr + 88)
  let lpL0Hdr := gReadU64Mem mem (lpPtr + 144)
  let lpL0Mid := gReadU64Mem mem (lpPtr + 152)
  let lpL0Raw := gReadU64Mem mem (lpPtr + 192)
  let lpL0Slot := gReadU64Mem mem (lpPtr + 232)
  let lpLiveByte (off : Nat) : UInt8 :=
    let q := off / 8
    let r := off % 8
    if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
    else if q == 1 then u64Byte 2 r
    else if off < 56 then gPubByte gDexKey (off - 24)
    else if off < 88 then gPubByte gLpOwnerKey (off - 56)
    else if q == 11 then u64Byte lpCap r
    else if off >= 112 && off < 144 then gPubByte gMatcherCtxKey (off - 112)
    else if q == 18 then u64Byte lpL0Hdr r
    else if q == 19 then u64Byte lpL0Mid r
    else if q == 24 then u64Byte lpL0Raw r
    else if q == 29 then u64Byte lpL0Slot r
    else 0
  let ammMem : Ptr → UInt8 := fun a =>
    if a.toNat < ACC_MEM_LO.toNat then 0
    else
      let off := a.toNat - ACC_MEM_LO.toNat
      if off < 8 then u64Byte 3 off
      else if off < 12200 then gAcctByte gMatcherCtxKey gMatcherProgId false true false 1856 gAmmCtxByte (off - 8)
      else if off < 22568 then gAcctByte gFeedKey gFeedOwnerKey false false false 32 gFeedByte (off - 12200)
      else if off < 33880 then gAcctByte gLpPflKey gProgId false false false 976 lpLiveByte (off - 22568)
      else if off < 33888 then u64Byte reqLen (off - 33880)
      else if off < 33888 + reqLen.toNat then reqByte (off - 33888)
      else if off < 33888 + reqLen.toNat + 32 then gPubByte gMatcherProgId (off - (33888 + reqLen.toNat))
      else 0
  { SvmState.empty with mem := ammMem, stackSp := STACK_MEM_HI, slot := 100 }

/-- REAL O(1) CPI handler invoking compiled `OracleAmmMatcher.entrypoint` on live `mem` accounts. -/
def gRealOracleAmmCpi : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | ctxInfo :: _ :: lpInfo :: _ =>
    let sAmm0 := gAmmState0 mem lpInfo.dataPtr inv.dataPtr inv.dataLen
    let (rc, sAmm1) := OracleAmmMatcher.entrypoint ACC_MEM_LO sAmm0
    if rc == 0 then
      let b := ACC_MEM_LO + 96
      let m1 := gWriteU64Mem mem ctxInfo.dataPtr (gReadU64Mem sAmm1.mem b)
      let m2 := gWriteU64Mem m1 (ctxInfo.dataPtr + 8) (gReadU64Mem sAmm1.mem (b + 8))
      let m3 := gWriteU64Mem m2 (ctxInfo.dataPtr + 16) (gReadU64Mem sAmm1.mem (b + 16))
      (0, gWriteU64Mem m3 (ctxInfo.dataPtr + 24) (gReadU64Mem sAmm1.mem (b + 24)))
    else (rc, mem)
  | _ => (1, mem)

def gIxByte (mode takerIsLong : UInt8) (maxQty : UInt64) (off : Nat) : UInt8 :=
  if off == 0 then 23
  else if off == 1 then 1
  else if off == 2 then mode
  else if off == 3 then takerIsLong
  else if off < 12 then u64Byte maxQty (off - 4)
  else 0

-- Exact 9-account Solana ABI offsets (strides: Dex=10472, Pfl=11312, Empty=10336, AmmCtx=12192, Mkt=10800, Feed=10368):
-- 0:Dex[8..10480), 1:Taker[10480..21792), 2:TakerOwn[21792..32128), 3:Lp[32128..43440),
-- 4:MProg[43440..53776), 5:MCtx[53776..65968), 6:Mkt1[65968..76768), 7:Feed[76768..87136),
-- 8:Mkt2[87136..97936), ixLen[97936..97944), ix[97944..97964), progId[97964..97996)
def gBuildFastTx (mkt1Fn takerFn lpFn : Nat → UInt8) (mode takerIsLong : UInt8)
    (maxQty : UInt64) : SvmState :=
  let mem : Ptr → UInt8 := fun a =>
    if a.toNat < ACC_MEM_LO.toNat then 0
    else
      let off := a.toNat - ACC_MEM_LO.toNat
      if off < 8 then u64Byte 9 off
      else if off < 10480 then gAcctByte gDexKey gProgId false true false 136 gDexByte (off - 8)
      else if off < 21792 then gAcctByte gTakerPflKey gProgId false true false 976 takerFn (off - 10480)
      else if off < 32128 then gAcctByte gTakerOwnerKey systemProgId true false false 0 (fun _ => 0) (off - 21792)
      else if off < 43440 then gAcctByte gLpPflKey gProgId false true false 976 lpFn (off - 32128)
      else if off < 53776 then gAcctByte gMatcherProgId systemProgId false false true 0 (fun _ => 0) (off - 43440)
      else if off < 65968 then gAcctByte gMatcherCtxKey gMatcherProgId false true false 1856 gAmmCtxByte (off - 53776)
      else if off < 76768 then gAcctByte gMktKey gProgId false true false 464 mkt1Fn (off - 65968)
      else if off < 87136 then gAcctByte gFeedKey gFeedOwnerKey false false false 32 gFeedByte (off - 76768)
      else if off < 97936 then
        gAcctByte gMkt2Key gProgId false false false 464
          (gMktByte 2 100000 100000 ADL_ONE K_ZERO K_ZERO 2) (off - 87136)
      else if off < 97944 then u64Byte 20 (off - 97936)
      else if off < 97964 then gIxByte mode takerIsLong maxQty (off - 97944)
      else if off < 97996 then gPubByte gProgId (off - 97964)
      else 0
  { SvmState.empty with mem := mem, stackSp := STACK_MEM_HI, slot := 100, cpiHandler := gRealOracleAmmCpi }

def gStateCaseA : SvmState :=
  gBuildFastTx (gMktByte 1 800000 1000000 800000 (K_ZERO + 10000000) K_ZERO 1)
    (gTakerByte SIDE_LONG 500000 500) (gLpByte false 0 0 0) 4 0 400000

def gStateCaseB : SvmState :=
  gBuildFastTx (gMktByte 1 800000 1000000 800000 K_ZERO (K_ZERO + 10000000) 2)
    (gTakerByte SIDE_SHORT 500000 400) (gLpByte true 200000 10000 20000) 4 1 400000

/-- Case C Tx 1 (`mode = 1`, `takerIsLong = 1`, `maxQty = 200_000`): closes LP Short `250_000`
    to flat via REAL `OracleAmmMatcher.entrypoint`. -/
def gStateCaseC1 : SvmState :=
  gBuildFastTx (gMktByte 1 800000 1000000 800000 (K_ZERO + 10000000) K_ZERO 2)
    (gTakerByte SIDE_LONG 500000 500) (gLpByte true 250000 12500 25000) 1 1 200000

end Percolator.Verify.TypedOp23LpGrowWitnessFixture

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessFixture." (allowEmpty := true)
