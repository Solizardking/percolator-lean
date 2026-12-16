import Percolator.Verify.TypedOp23SettledBatch

/-!
Concrete O(1) Solana ABI-serialized `k = 2` multi-offer Op 23 fixture for Issue #145:
- Offer 0 (Market 1, `mid = 1`): off-mark `execPrice = 1_001_000 > markPrice = 1_000_000`,
  winning Long (`kLong > entryK`, `posPnl = 500`) vs losing Short LP (`kShort < entryK`),
  firing `multiGateS` while LP still holds an active sibling leg on Market 2!
- Offer 1 (Market 2, `mid = 2`): off-mark `execPrice = 999_000 < markPrice = 1_000_000`,
  firing `multiGateL` on Taker after Offer 0 closed slot 0.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessK2Fix

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlySeq

def k2ProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
def k2DexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
def k2TakerKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000003, 0, 3⟩
def k2TakerOwnKey : Pubkey := ⟨0x504552435f544b52, 0x4f574e0000000004, 0, 4⟩
def k2LpKey : Pubkey := ⟨0x504552435f4c505f, 0x50464c0000000005, 0, 5⟩
def k2LpOwnKey : Pubkey := ⟨0x504552435f4c505f, 0x4f574e0000000006, 0, 6⟩
def k2MProgKey : Pubkey := ⟨0x504552435f4d5443, 0x4850520000000007, 0, 7⟩
def k2MCtxKey : Pubkey := ⟨0x504552435f4d5443, 0x4843540000000008, 0, 8⟩
def k2Mkt1Key : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000009, 0, 9⟩
def k2Mkt2Key : Pubkey := ⟨0x504552435f4d4b54, 0x000000000000000d, 0, 13⟩
def k2MintKey : Pubkey := ⟨0x504552435f4d4e54, 0x000000000000000a, 0, 10⟩
def k2VaultKey : Pubkey := ⟨0x504552435f564c54, 0x000000000000000b, 0, 11⟩
def k2OracleKey : Pubkey := ⟨0x504552435f4f5243, 0x000000000000000c, 0, 12⟩

def k2PubByte (k : Pubkey) (off : Nat) : UInt8 :=
  u64Byte (match off / 8 with | 0 => k.w0 | 1 => k.w1 | 2 => k.w2 | _ => k.w3) (off % 8)

def k2AcctByte (key owner : Pubkey) (sg wr ex : Bool) (dLen : UInt64)
    (df : Nat → UInt8) (off : Nat) : UInt8 :=
  if off == 0 then 0xFF
  else if off == 1 then if sg then 1 else 0
  else if off == 2 then if wr then 1 else 0
  else if off == 3 then if ex then 1 else 0
  else if off < 8 then 0
  else if off < 40 then k2PubByte key (off - 8)
  else if off < 72 then k2PubByte owner (off - 40)
  else if off < 80 then u64Byte 1000000 (off - 72)
  else if off < 88 then u64Byte dLen (off - 80)
  else if off < 88 + dLen.toNat then df (off - 88)
  else 0

def k2DexByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) r
  else if off < 40 then k2PubByte k2MintKey (off - 8)
  else if off < 72 then k2PubByte k2VaultKey (off - 40)
  else if q == 9 then u64Byte 2 r
  else if q == 10 then u64Byte 3 r
  else if q == 11 then u64Byte 650000 r
  else if q == 12 then u64Byte 600000 r
  else if q == 14 then u64Byte 50000 r
  else 0

def k2MktByte (mid oi kL kS : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_MARKET.toUInt64 r
  else if q == 1 then u64Byte mid r
  else if off < 48 then k2PubByte k2DexKey (off - 16)
  else if off < 80 then k2PubByte k2OracleKey (off - 48)
  else if q == 10 then u64Byte 1000000 r
  else if q == 11 then u64Byte 99 r
  else if q == 13 then u64Byte 99 r
  else if q == 14 then u64Byte 1000 r
  else if q == 16 then u64Byte 1000 r
  else if q == 17 then u64Byte 500 r
  else if q == 20 then u64Byte 1000 r
  else if q == 21 then u64Byte 10000000 r
  else if q == 22 then u64Byte 50000 r
  else if q == 24 then u64Byte 500 r
  else if q == 26 || q == 27 || q == 28 || q == 29 then u64Byte oi r
  else if q == 30 || q == 31 then u64Byte ADL_ONE r
  else if q == 32 then u64Byte kL r
  else if q == 33 then u64Byte kS r
  else if q == 36 then u64Byte 2 r
  else if q == 37 then u64Byte 10000 r
  else 0

def k2LegByte (mid : UInt64) (mktKey : Pubkey) (side : UInt8)
    (raw posPnl mm im : UInt64) (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte ((1 : UInt64) ||| (side.toUInt64 <<< 8)) r
  else if q == 1 then u64Byte mid r
  else if off < 48 then k2PubByte mktKey (off - 16)
  else if q == 6 then u64Byte raw r
  else if q == 7 then u64Byte K_ZERO r
  else if q == 8 then u64Byte posPnl r
  else if q == 9 then u64Byte mm r
  else if q == 10 then u64Byte im r
  else if q == 11 then u64Byte 100 r
  else if q == 12 then u64Byte mm r
  else 0

def k2PflByte (pid cap : UInt64) (own mCtx : Pubkey) (side : UInt8) (posPnl0 : UInt64)
    (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte pid r
  else if q == 2 then u64Byte 75000 r
  else if off < 56 then k2PubByte k2DexKey (off - 24)
  else if off < 88 then k2PubByte own (off - 56)
  else if q == 11 then u64Byte cap r
  else if q == 12 then u64Byte 75000 r
  else if q == 13 then u64Byte 150000 r
  else if off < 144 then k2PubByte mCtx (off - 112)
  else if off < 248 then k2LegByte 1 k2Mkt1Key side 1000000 posPnl0 50000 100000 (off - 144)
  else if off < 352 then k2LegByte 2 k2Mkt2Key side 500000 0 25000 50000 (off - 248)
  else 0

def k2IxByte (off : Nat) : UInt8 :=
  if off == 0 then 23
  else if off == 1 then 2
  else if off == 2 then 1
  else if off == 3 then 1
  else if off < 12 then u64Byte 1000000 (off - 4)
  else if off < 20 then 0
  else if off == 20 then 1
  else if off == 21 then 1
  else if off < 30 then u64Byte 500000 (off - 22)
  else 0

def k2WriteU64Mem (mem : Ptr → UInt8) (p v : UInt64) : Ptr → UInt8 := fun a =>
  if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then u64Byte v (a.toNat - p.toNat) else mem a

def k2MatcherCpi : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | a :: _ =>
    let m1 := k2WriteU64Mem mem a.dataPtr MAGIC_MRET.toUInt64
    let m2 := k2WriteU64Mem m1 (a.dataPtr + 8) 1
    let m3 := k2WriteU64Mem m2 (a.dataPtr + 16) 1001000
    let m4 := k2WriteU64Mem m3 (a.dataPtr + 24) 1000000
    let m5 := k2WriteU64Mem m4 (a.dataPtr + 32) 999000
    (0, k2WriteU64Mem m5 (a.dataPtr + 40) 500000)
  | [] => (1, mem)

def k2State0 : SvmState :=
  let tkFn := k2PflByte 1 200000 k2TakerOwnKey ⟨0, 0, 0, 0⟩ SIDE_LONG 500
  let lpFn := k2PflByte 2 300000 k2LpOwnKey k2MCtxKey SIDE_SHORT 0
  let m1Fn := k2MktByte 1 1000000 (K_ZERO + 10000000) (K_ZERO - 10000000)
  let m2Fn := k2MktByte 2 500000 K_ZERO K_ZERO
  let mem : Ptr → UInt8 := fun a =>
    if a.toNat < ACC_MEM_LO.toNat then 0
    else
      let off := a.toNat - ACC_MEM_LO.toNat
      if off < 8 then u64Byte 8 off
      else if off < 10480 then k2AcctByte k2DexKey k2ProgId false true false 136 k2DexByte (off - 8)
      else if off < 21792 then k2AcctByte k2TakerKey k2ProgId false true false 976 tkFn (off - 10480)
      else if off < 32128 then k2AcctByte k2TakerOwnKey systemProgId true false false 0 (fun _ => 0) (off - 21792)
      else if off < 43440 then k2AcctByte k2LpKey k2ProgId false true false 976 lpFn (off - 32128)
      else if off < 53776 then k2AcctByte k2MProgKey systemProgId false false true 0 (fun _ => 0) (off - 43440)
      else if off < 64240 then k2AcctByte k2MCtxKey k2MProgKey false true false 128 (fun _ => 0) (off - 53776)
      else if off < 75040 then k2AcctByte k2Mkt1Key k2ProgId false true false 464 m1Fn (off - 64240)
      else if off < 85840 then k2AcctByte k2Mkt2Key k2ProgId false true false 464 m2Fn (off - 75040)
      else if off < 85848 then u64Byte 38 (off - 85840)
      else if off < 85886 then k2IxByte (off - 85848)
      else if off < 85918 then k2PubByte k2ProgId (off - 85886)
      else 0
  { SvmState.empty with mem := mem, stackSp := STACK_MEM_HI, slot := 100, cpiHandler := k2MatcherCpi }

def k2FrontStep : SvmStep MatcherFront := matcherFront ACC_MEM_LO k2State0
def k2Front : MatcherFront :=
  match k2FrontStep with | .ok f _ => f | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩
def k2StateM : SvmState := match k2FrontStep with | .ok _ s => s | .err _ s => s
def k2CpiStep : SvmStep UInt64 :=
  sysInvokeSignedC k2Front.wire.1 k2Front.wire.2.1 k2Front.wire.2.2 0 0 k2StateM
def k2StateC : SvmState := match k2CpiStep with | .ok _ s => s | .err _ s => s
def k2SetupStep : SvmStep Unit := matcherBackSetup k2Front k2StateC
def k2StateLoop : SvmState := match k2SetupStep with | .ok _ s => s | .err _ s => s
def k2ParseStep : SvmStep (UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) :=
  parseIxOnly ACC_MEM_LO k2State0
def k2Parsed : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr :=
  match k2ParseStep with | .ok v _ => v | .err _ _ => (0, 0, ⟨0, 0⟩, 0)

def k2DDataV : Ptr := ACC_MEM_LO + 96
def k2TakerDataV : Ptr := ACC_MEM_LO + 10568
def k2LpDataV : Ptr := ACC_MEM_LO + 32216
def k2McDataV : Ptr := ACC_MEM_LO + 53864
def k2Mkt1AccV : AccountView := ACC_MEM_LO + 64240
def k2Mkt2AccV : AccountView := ACC_MEM_LO + 75040
def k2IxPtrV : Ptr := ACC_MEM_LO + 85848
def k2PidV : Ptr := ACC_MEM_LO + 85886

def k2D0 : Dex :=
  ⟨MAGIC_DEX, 0, 0, 6, 0, k2MintKey, k2VaultKey, 2, 3, 650000, 600000, 0, 50000, 0, 0⟩
def k2M1 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, k2DexKey, k2OracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 0, 0, 1000, 10000000, 50000, 0, 500, 0,
   1000000, 1000000, 1000000, 1000000, ADL_ONE, ADL_ONE, K_ZERO + 10000000, K_ZERO - 10000000,
   0, 0, 2, 10000, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩
def k2M2 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 2, k2DexKey, k2OracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 0, 0, 1000, 10000000, 50000, 0, 500, 0,
   500000, 500000, 500000, 500000, ADL_ONE, ADL_ONE, K_ZERO, K_ZERO,
   0, 0, 2, 10000, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩
def k2Ht0 : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 75000, k2DexKey, k2TakerOwnKey, 200000, 75000, 150000, ⟨0, 0, 0, 0⟩⟩
def k2Hlp0 : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 75000, k2DexKey, k2LpOwnKey, 300000, 75000, 150000, k2MCtxKey⟩
def k2LL0 : Leg := ⟨1, SIDE_LONG, 0, 0, 1, k2Mkt1Key, 1000000, K_ZERO, 500, 50000, 100000, 100, 50000⟩
def k2LS0 : Leg := ⟨1, SIDE_SHORT, 0, 0, 1, k2Mkt1Key, 1000000, K_ZERO, 0, 50000, 100000, 100, 50000⟩
def k2LL1 : Leg := ⟨1, SIDE_LONG, 0, 0, 2, k2Mkt2Key, 500000, K_ZERO, 0, 25000, 50000, 100, 25000⟩
def k2LS1 : Leg := ⟨1, SIDE_SHORT, 0, 0, 2, k2Mkt2Key, 500000, K_ZERO, 0, 25000, 50000, 100, 25000⟩

theorem k2Prefix_ok :
    (match k2ParseStep with
      | .ok (_, _, ix, _) _ => decide (1 ≤ ix.len.toNat) && (k2State0.readU8 ix.ptr == 23)
      | _ => false) = true ∧
    (match k2FrontStep with | .ok _ _ => true | _ => false) = true ∧
    (match k2CpiStep with | .ok rc _ => rc == 0 | _ => false) = true ∧
    (match k2SetupStep with | .ok _ _ => true | _ => false) = true ∧
    k2StateC.readU32 (k2Front.mcData + AmmOff.magic) = MAGIC_MRET ∧
    k2StateC.readU32 (k2Front.mcData + AmmOff.status) = 0 ∧
    k2StateC.readU64 (k2Front.mcData + AmmOff.seq) = k2Front.reqSeq ∧
    k2Front.dData = k2DDataV ∧ k2Front.takerData = k2TakerDataV ∧ k2Front.lpData = k2LpDataV ∧
    k2Front.mcData = k2McDataV ∧ k2Front.k = 2 ∧
    k2StateLoop.slot = 100 ∧
    k2StateLoop.readU64 (k2Front.ctxBuf + 0) = k2IxPtrV ∧
    k2StateLoop.readU64 (k2Front.ctxBuf + 8) = k2Front.mktArr ∧
    k2StateLoop.readU64 (k2Front.ctxBuf + 16) = k2McDataV ∧
    k2StateLoop.readU64 (k2Front.ctxBuf + 24) = 2 ∧
    k2StateLoop.readU64 (k2Front.mktArr + 0) = k2Mkt1AccV ∧
    k2StateLoop.readU64 (k2Front.mktArr + 8) = k2Mkt2AccV ∧
    Dex.read k2StateLoop k2DDataV = k2D0 ∧
    PortfolioHeader.read k2StateLoop k2TakerDataV = k2Ht0 ∧
    PortfolioHeader.read k2StateLoop k2LpDataV = k2Hlp0 ∧
    Market.read k2StateLoop (AccountView.dataPtr k2Mkt1AccV) = k2M1 ∧
    Market.read k2StateLoop (AccountView.dataPtr k2Mkt2AccV) = k2M2 ∧
    Leg.read k2StateLoop (legPtrAt k2TakerDataV 0) = k2LL0 ∧
    Leg.read k2StateLoop (legPtrAt k2LpDataV 0) = k2LS0 ∧
    Leg.read k2StateLoop (legPtrAt k2TakerDataV 1) = k2LL1 ∧
    Leg.read k2StateLoop (legPtrAt k2LpDataV 1) = k2LS1 := by
  decide +kernel

end Percolator.Verify.TypedOp23SettledWitnessK2Fix

#print axioms Percolator.Verify.TypedOp23SettledWitnessK2Fix.k2Prefix_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessK2Fix."
