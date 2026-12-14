/-
  Issue #161 (Concrete 3-Tx Same-Market Same-Slot Witness Data, `defaultCpiHandler`):
  Shared concrete accounts, chains, instruction payloads, and execution steps for
  `Percolator.Verify.TypedLiqSameMktWitness`.
-/
import Percolator.Verify.TypedLiqSameMktNoLoop
import Percolator.Core.Dispatch
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedLiqSameMktWitnessData

def wProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
def wDexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
def wMktKey : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000003, 0, 3⟩
def wAliceKey : Pubkey := ⟨0x504552435f414c49, 0x4345000000000004, 0, 4⟩
def wAliceOwn : Pubkey := ⟨0x504552435f414c4f, 0x574e000000000005, 0, 5⟩
def wTakerKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000006, 0, 6⟩
def wTakerOwn : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩

theorem wTakerOwn_onCurve : ed25519IsOffCurve wTakerOwn = false := by
  decide +kernel
def wBobKey : Pubkey := ⟨0x504552435f424f42, 0x50464c0000000008, 0, 8⟩
def wBobOwn : Pubkey := ⟨0x504552435f424f42, 0x4f574e0000000009, 0, 9⟩
def wMintKey : Pubkey := ⟨0x504552435f4d4e54, 0x000000000000000a, 0, 10⟩
def wVaultKey : Pubkey := ⟨0x504552435f564c54, 0x000000000000000b, 0, 11⟩
def wLiqTokKey : Pubkey := ⟨0x504552435f4c4951, 0x544f4b000000000c, 0, 12⟩
def wOracleKey : Pubkey := ⟨0x504552435f4f5243, 0x000000000000000d, 0, 13⟩

def wWordL (v : UInt64) : List UInt8 :=
  [u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wWord (v : UInt64) : ByteArray := ByteArray.mk (Array.mk (wWordL v))
def wZerosL (n : Nat) : List UInt8 := List.replicate n 0
def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.mk (wZerosL n))
def wPubL (k : Pubkey) : List UInt8 := wWordL k.w0 ++ wWordL k.w1 ++ wWordL k.w2 ++ wWordL k.w3

def wDexData : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) ++
      wPubL wMintKey ++ wPubL wVaultKey ++
      wWordL 1 ++ wWordL 3 ++ wWordL 6060 ++ wWordL 5060 ++
      wWordL 0 ++ wWordL 0 ++ wWordL 0 ++ wWordL 1000))

def wMktData : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32)) ++
      wWordL 1 ++ wPubL wDexKey ++ wPubL wOracleKey ++
      wWordL 1000 ++ wWordL 100 ++ wWordL 0 ++ wWordL 100 ++ wWordL 1000 ++ wWordL 0 ++
      wWordL 2000 ++ wWordL 1000 ++ wWordL 0 ++ wWordL 0 ++ wWordL 1000 ++ wWordL 10000000 ++
      wWordL 0 ++ wWordL 0 ++ wWordL 0 ++ wWordL 0 ++
      wWordL 800000 ++ wWordL 800000 ++ wWordL 1000000 ++ wWordL 800000 ++
      wWordL 800000000 ++ wWordL ADL_ONE ++
      wWordL K_ZERO ++ wWordL K_ZERO ++
      wWordL 0 ++ wWordL 0 ++ wWordL 3 ++ wWordL 10 ++
      wZerosL 96 ++ wWordL 1000 ++ wZerosL 56))

def wLegBytesL (side : UInt8) (rawB entryK cMm cIm lMm : UInt64) : List UInt8 :=
  wWordL ((1 : UInt64) ||| (side.toUInt64 <<< 8) ||| ((1 : UInt64) <<< 24)) ++
    wWordL 1 ++ wPubL wMktKey ++
    wWordL rawB ++ wWordL entryK ++ wWordL 0 ++
    wWordL cMm ++ wWordL cIm ++ wWordL 100 ++ wWordL lMm

def wAliceData : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
      wWordL 1 ++ wWordL 60 ++ wPubL wDexKey ++ wPubL wAliceOwn ++
      wWordL 0 ++ wWordL 81 ++ wWordL 161 ++ wZerosL 32 ++
      wLegBytesL SIDE_LONG 1000000 K_ZERO 81 161 60 ++ wZerosL (7 * 104)))

def wTakerData : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL MAGIC_PORTFOLIO.toUInt64 ++
      wWordL 2 ++ wWordL 0 ++ wPubL wDexKey ++ wPubL wTakerOwn ++
      wWordL 5000 ++ wWordL 0 ++ wWordL 0 ++ wZerosL 32 ++
      wZerosL (8 * 104)))

def wBobData : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
      wWordL 3 ++ wWordL 0 ++ wPubL wDexKey ++ wPubL wBobOwn ++
      wWordL 0 ++ wWordL 20 ++ wWordL 40 ++ wZerosL 32 ++
      wLegBytesL SIDE_SHORT 200000 (K_ZERO + 500 * K_SCALE) 20 40 0 ++ wZerosL (7 * 104)))

def wAccts0 : List ChainAcct :=
  [⟨wDexKey, wProgId, 1000000, wDexData, false⟩,
   ⟨wMktKey, wProgId, 1000000, wMktData, false⟩,
   ⟨wAliceKey, wProgId, 1000000, wAliceData, false⟩,
   ⟨wTakerKey, wProgId, 1000000, wTakerData, false⟩,
   ⟨wTakerOwn, systemProgId, 1000000, .empty, false⟩,
   ⟨wBobKey, wProgId, 1000000, wBobData, false⟩,
   ⟨wLiqTokKey, splTokenProgId, 1000000, wZeros 165, false⟩,
   ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩,
   ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩,
   ⟨splTokenProgId, systemProgId, 1000000, .empty, true⟩]

def wChain0 : Chain :=
  { slot := 100
    accts := fun k => wAccts0.find? (fun a => a.key == k)
    keysConsistent := fun k _ h =>
      beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h) }

def wMetas1 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wAliceKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨wTakerKey, true⟩, ⟨wTakerOwn, false⟩]

def wSg1 : List Pubkey := [wTakerOwn]
def wIx1 : ByteArray := ByteArray.mk #[12, 1] ++ wWord 400000

def wMetas2 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wBobKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩]

def wSg2 : List Pubkey := []
def wIx2 : ByteArray := ByteArray.mk #[12, 0] ++ wWord 0

def wMetas3 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wAliceKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨wTakerKey, true⟩, ⟨wTakerOwn, false⟩]

def wIx3 : ByteArray := ByteArray.mk #[12, 1] ++ wWord 100000

def stepState (r : SvmStep Unit) : SvmState :=
  match r with
  | .ok () s => s
  | .err _ s => s

theorem stepState_ok {r : SvmStep Unit} {s : SvmState} (h : r = .ok () s) : stepState r = s := by
  subst h
  rfl

theorem dispatch_eq_handleLiquidate {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 1 ≤ ix.size) (hOp : ix.get! 0 = IxOp.liquidate) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) := by
  let b : TxSlotBundle c metas signers ix progId metas.length := mkCanonBundle hB (Nat.le_refl _)
  have valid := b.validInputWithCpi hCpi
  have hLenU : UInt64.ofNat ix.size ≥ 1 := by
    have hSz := hB.2.2
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hLen
  have hByte0 : (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = IxOp.liquidate := by
    change (serializeTxWithCpi c metas signers ix progId hCpi).readU8 _ = _
    rw [serializeTxWithCpi_readU8]
    exact (TxBuilderAuto.readIxByte b 0 (by omega)).trans hOp
  unfold Core.dispatch
  have hP := valid.parseIxOnly_valid
  change Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = _ at hP
  simp (config := { decide := true }) only [bind, SolanaM.bind, hP, SolanaM.require, hLenU,
    ↓reduceIte, SolanaM.pure, loadU8, rawLoadU8, hByte0, IxOp.liquidate]
  rfl

def wStep1 : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO (serializeTxWithCpi wChain0 wMetas1 wSg1 wIx1 wProgId defaultCpiHandler)

def wPost1 : SvmState := stepState wStep1

def wChain1 : Chain := commitTx wChain0 wMetas1 wSg1 wPost1

def wStep2 : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO (serializeTxWithCpi wChain1 wMetas2 wSg2 wIx2 wProgId defaultCpiHandler)

def wPost2 : SvmState := stepState wStep2

def wChain2 : Chain := commitTx wChain1 wMetas2 wSg2 wPost2

def wStep3 : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO (serializeTxWithCpi wChain2 wMetas3 wSg1 wIx3 wProgId defaultCpiHandler)

def zeroAliceCap (a : ChainAcct) : ChainAcct :=
  let pre := a.data.extract 0 88
  let post := a.data.extract 96 a.data.size
  { a with data := pre ++ wWord 0 ++ post }

def zeroCapChain (c : Chain) : Chain :=
  { slot := c.slot
    accts := fun k =>
      if k == wAliceKey then (c.accts k).map zeroAliceCap else c.accts k
    keysConsistent := fun k a h => by
      by_cases hk : k = wAliceKey
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases hOld : c.accts wAliceKey with
        | none =>
          rw [hOld] at h
          cases h
        | some a0 =>
          rw [hOld, Option.map_some] at h
          cases h
          exact c.keysConsistent wAliceKey a0 hOld
      · simp only [beq_iff_eq, hk, ↓reduceIte] at h
        exact c.keysConsistent k a h }

def wChain2ZeroCap : Chain := zeroCapChain wChain2

def wStep3ZeroCap : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO
    (serializeTxWithCpi wChain2ZeroCap wMetas3 wSg1 wIx3 wProgId defaultCpiHandler)

def isOkUnit : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

def isOkU64 : SvmStep UInt64 → Bool
  | .ok _ _ => true
  | .err _ _ => false

def errCodeOf : SvmStep Unit → Option UInt64
  | .ok () _ => none
  | .err c _ => some c

theorem wBounds0 :
    AgaveTxBounds wChain0 wMetas1 wSg1 wIx1 ∧
    AgaveTxBounds wChain0 wMetas2 wSg2 wIx2 ∧
    AgaveTxBounds wChain0 wMetas3 wSg1 wIx3 := by
  unfold AgaveTxBounds
  decide +kernel

def wD1Val : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 6, allowFreeze := 0
    quoteMint := wMintKey, vaultPda := wVaultKey, nextMarketId := 1, nextPortfolioId := 3
    vaultBalance := 6060, totalCapital := 5060, totalInsurance := 0, totalResidual := 0
    totalRewards := 0, totalBuffer := 1000 }

def wM1Val : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := 1
    dex := wDexKey, oracleAuth := wOracleKey, markPrice := 1000, lastOracleSlot := 100
    windDownSlot := 0, exitWindow := 100, maxStaleness := 1000, imBps := 2000, mmBps := 1000
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 1000, maxOi := 10000000, realizedPool := 0
    insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := 800000, oiShort := 800000
    rawBasisLong := 1000000, rawBasisShort := 800000, adlLong := 800000000, adlShort := ADL_ONE
    kLong := K_ZERO, kShort := K_ZERO, resolvedNum := 0, resolvedDen := 0, activeLegs := 3
    minMm := 10, rewardAccrued := 0, rewardRecipient := default, fundingCfg := 0
    premiumEwma := 0, insFronted := 0, insuranceAuth := default, buffer := 1000
    bufferAuth := default, cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

def wA1Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 1, totalLockedMm := 60
    dex := wDexKey, owner := wAliceOwn, capital := 0, totalMm := 81, totalIm := 161
    matcherCtx := default }

def wAL1Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1
    market := wMktKey, rawBasis := 1000000, entryK := K_ZERO, posPnl := 0
    cachedMm := 81, cachedIm := 161, lastRefreshSlot := 100, lockedMm := 60 }

def wT1Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 2, totalLockedMm := 0
    dex := wDexKey, owner := wTakerOwn, capital := 5000, totalMm := 0, totalIm := 0
    matcherCtx := default }

def wB1Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 3, totalLockedMm := 0
    dex := wDexKey, owner := wBobOwn, capital := 0, totalMm := 20, totalIm := 40
    matcherCtx := default }

def wBL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 1
    market := wMktKey, rawBasis := 200000, entryK := K_ZERO + 500 * K_SCALE, posPnl := 0
    cachedMm := 20, cachedIm := 40, lastRefreshSlot := 100, lockedMm := 0 }

end Percolator.Verify.TypedLiqSameMktWitnessData

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessData."
