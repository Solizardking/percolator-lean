/-
  Issue #161 (Kernel-Verified 3-Transaction Compiled Same-Market Same-Slot No-Loop Witness):
  Exercises compiled `Core.TradeAndLiqOps.handleLiquidate` + `serializeTxWithCpi` + `commitTx`
  end-to-end across 3 transactions in the same slot (`slot = 100`) on the SAME market:
  1. Tx 1: Partial mode-1 liquidation of Alice (`LONG 1_000_000 -> 600_000`) on an ADL-reduced
     side (`oiLong = 800_000 < 1_000_000 = rawBasisLong`, `status = STATUS_ACTIVE`, `buffer = 1000`).
  2. Tx 2: Same-market opposite-side mode-0 bankruptcy liquidation of Bob (`SHORT 200_000`) on `c1`,
     triggering active proportional ADL (`oiLong: 800_000 -> 600_000`, `buffer: 1000 -> 900`,
     `status` stays `STATUS_ACTIVE`).
  3. Tx 3: Retry of compiled `handleLiquidate` on Alice on `c2` reverts with exact error code
     `PErr.positionHealthy` (`116`) — even if Alice's `freeCap` is drained to `0` in between!
-/
import Percolator.Verify.TypedLiqSameMktNoLoop
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqSameMktNoLoop

namespace Percolator.Verify.TypedLiqSameMktWitness

private def wProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
private def wDexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
private def wMktKey : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000003, 0, 3⟩
private def wAliceKey : Pubkey := ⟨0x504552435f414c49, 0x4345000000000004, 0, 4⟩
private def wAliceOwn : Pubkey := ⟨0x504552435f414c4f, 0x574e000000000005, 0, 5⟩
private def wTakerKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000006, 0, 6⟩
private def wTakerOwn : Pubkey := ⟨0x504552435f544b52, 0x4f574e0000000007, 0, 7⟩
private def wBobKey : Pubkey := ⟨0x504552435f424f42, 0x50464c0000000008, 0, 8⟩
private def wBobOwn : Pubkey := ⟨0x504552435f424f42, 0x4f574e0000000009, 0, 9⟩
private def wMintKey : Pubkey := ⟨0x504552435f4d4e54, 0x000000000000000a, 0, 10⟩
private def wVaultKey : Pubkey := ⟨0x504552435f564c54, 0x000000000000000b, 0, 11⟩
private def wLiqTokKey : Pubkey := ⟨0x504552435f4c4951, 0x544f4b000000000c, 0, 12⟩
private def wOracleKey : Pubkey := ⟨0x504552435f4f5243, 0x000000000000000d, 0, 13⟩

private def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

private def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3

private def wDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) ++
    wPub wMintKey ++ wPub wVaultKey ++
    wWord 1 ++ wWord 3 ++ wWord 6060 ++ wWord 5060 ++
    wWord 0 ++ wWord 0 ++ wWord 0 ++ wWord 1000

private def wMktData : ByteArray :=
  wWord (MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32)) ++
    wWord 1 ++ wPub wDexKey ++ wPub wOracleKey ++
    wWord 1000 ++ wWord 100 ++ wWord 0 ++ wWord 100 ++ wWord 1000 ++ wWord 0 ++
    wWord 2000 ++ wWord 1000 ++ wWord 0 ++ wWord 0 ++ wWord 1000 ++ wWord 10000000 ++
    wWord 0 ++ wWord 0 ++ wWord 0 ++ wWord 0 ++
    wWord 800000 ++ wWord 800000 ++ wWord 1000000 ++ wWord 800000 ++
    wWord 800000000 ++ wWord ADL_ONE ++
    wWord K_ZERO ++ wWord K_ZERO ++
    wWord 0 ++ wWord 0 ++ wWord 3 ++ wWord 10 ++
    wZeros 96 ++ wWord 1000 ++ wZeros 56

private def wLegBytes (side : UInt8) (rawB entryK cMm cIm lMm : UInt64) : ByteArray :=
  wWord ((1 : UInt64) ||| (side.toUInt64 <<< 8) ||| ((1 : UInt64) <<< 24)) ++
    wWord 1 ++ wPub wMktKey ++
    wWord rawB ++ wWord entryK ++ wWord 0 ++
    wWord cMm ++ wWord cIm ++ wWord 100 ++ wWord lMm

private def wAliceData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
    wWord 1 ++ wWord 60 ++ wPub wDexKey ++ wPub wAliceOwn ++
    wWord 0 ++ wWord 81 ++ wWord 161 ++ wZeros 32 ++
    wLegBytes SIDE_LONG 1000000 K_ZERO 81 161 60 ++ wZeros (7 * 104)

private def wTakerData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++
    wWord 2 ++ wWord 0 ++ wPub wDexKey ++ wPub wTakerOwn ++
    wWord 5000 ++ wWord 0 ++ wWord 0 ++ wZeros 32 ++
    wZeros (8 * 104)

private def wBobData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
    wWord 3 ++ wWord 0 ++ wPub wDexKey ++ wPub wBobOwn ++
    wWord 0 ++ wWord 20 ++ wWord 40 ++ wZeros 32 ++
    wLegBytes SIDE_SHORT 200000 (K_ZERO + 500 * K_SCALE) 20 40 0 ++ wZeros (7 * 104)

private def wAccts0 : List ChainAcct :=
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

private def wChain0 : Chain :=
  { slot := 100
    accts := fun k => wAccts0.find? (fun a => a.key == k)
    keysConsistent := fun k _ h =>
      beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h) }

private def wCpi : VerifyCpiHandler := fun mem _ => (0, mem)

private def wMetas1 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wAliceKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨wTakerKey, true⟩, ⟨wTakerOwn, false⟩]

private def wSg1 : List Pubkey := [wTakerOwn]
private def wIx1 : ByteArray := ByteArray.mk #[12, 1] ++ wWord 400000

private def wMetas2 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wBobKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩]

private def wSg2 : List Pubkey := []
private def wIx2 : ByteArray := ByteArray.mk #[12, 0] ++ wWord 0

private def wMetas3 : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wAliceKey, true⟩, ⟨wLiqTokKey, true⟩,
   ⟨wMintKey, false⟩, ⟨wVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨wTakerKey, true⟩, ⟨wTakerOwn, false⟩]

private def wIx3 : ByteArray := ByteArray.mk #[12, 1] ++ wWord 100000

private def wStep1 : SvmStep Unit :=
  handleLiquidate ACC_MEM_LO (serializeTxWithCpi wChain0 wMetas1 wSg1 wIx1 wProgId wCpi)

private def wPost1 : SvmState :=
  match wStep1 with
  | .ok () s => s
  | .err _ s => s

private def wChain1 : Chain := commitTx wChain0 wMetas1 wSg1 wPost1

private def wStep2 : SvmStep Unit :=
  handleLiquidate ACC_MEM_LO (serializeTxWithCpi wChain1 wMetas2 wSg2 wIx2 wProgId wCpi)

private def wPost2 : SvmState :=
  match wStep2 with
  | .ok () s => s
  | .err _ s => s

private def wChain2 : Chain := commitTx wChain1 wMetas2 wSg2 wPost2

private def wStep3 : SvmStep Unit :=
  handleLiquidate ACC_MEM_LO (serializeTxWithCpi wChain2 wMetas3 wSg1 wIx3 wProgId wCpi)

private def zeroAliceCap (a : ChainAcct) : ChainAcct :=
  let pre := a.data.extract 0 88
  let post := a.data.extract 96 a.data.size
  { a with data := pre ++ wWord 0 ++ post }

private def wChain2ZeroCap : Chain :=
  { slot := wChain2.slot
    accts := fun k =>
      if k == wAliceKey then (wChain2.accts k).map zeroAliceCap else wChain2.accts k
    keysConsistent := fun k a h => by
      by_cases hk : k = wAliceKey
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases hOld : wChain2.accts wAliceKey with
        | none =>
          rw [hOld] at h
          cases h
        | some a0 =>
          rw [hOld, Option.map_some] at h
          cases h
          exact wChain2.keysConsistent wAliceKey a0 hOld
      · simp only [beq_iff_eq, hk, ↓reduceIte] at h
        exact wChain2.keysConsistent k a h }

private def wStep3ZeroCap : SvmStep Unit :=
  handleLiquidate ACC_MEM_LO (serializeTxWithCpi wChain2ZeroCap wMetas3 wSg1 wIx3 wProgId wCpi)

private def isOkUnit : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

private def errCodeOf : SvmStep Unit → Option UInt64
  | .ok () _ => none
  | .err c _ => some c

/-- **Kernel-verified 3-transaction witness for Issue #161:**
    1. Compiled Tx 1 partially liquidates Alice (`LONG 1_000_000 -> 600_000`, `cachedMm = lockedMm = 49`).
    2. Compiled Tx 2 runs a same-market opposite-side mode-0 bankruptcy on Bob (`SHORT 200_000`),
       executing active proportional ADL (`oiLong: 800_000 -> 600_000`, `buffer: 1000 -> 900`,
       `status = STATUS_ACTIVE`) while leaving Alice's leg untouched.
    3. Compiled Tx 3 retries `handleLiquidate` on Alice in the same slot (`slot = 100`) and reverts
       with exact error code `PErr.positionHealthy` (`116`) — both on `wChain2` (`freeCap = 11`)
       and on `wChain2ZeroCap` (`freeCap = 0`, isolated firewall only). -/
theorem same_market_three_tx_no_loop_witness :
    isOkUnit wStep1 = true ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).cachedMm = 49 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).lockedMm = 49 ∧
    isOkUnit wStep2 = true ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).status = STATUS_ACTIVE ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).oiLong = 600000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).rawBasisLong = 1000000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).buffer = 900 ∧
    (legOf (wChain2.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    errCodeOf wStep3 = some PErr.positionHealthy ∧
    (pflOf (wChain2ZeroCap.acctOrEmpty wAliceKey)).capital = 0 ∧
    errCodeOf wStep3ZeroCap = some PErr.positionHealthy ∧
    PErr.positionHealthy = 116 := by
  decide +kernel

end Percolator.Verify.TypedLiqSameMktWitness

#print axioms Percolator.Verify.TypedLiqSameMktWitness.same_market_three_tx_no_loop_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitness."
