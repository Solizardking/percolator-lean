import Percolator.Verify.AbstractLiqSameMktNoLoop
import Percolator.Verify.AbstractLiqSameMktKernel
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Hygiene
/-! # Concrete 3-Tx Same-Market Same-Slot Witness: Data and Kernel-Checked Transactions (Issue #161)

Accounts, chains, instruction payloads and execution steps of the witness, plus `tx1` and `tx2`: the real compiled
`Core.dispatch` runs on `serializeTxWithCpi` and commits (`commitTx`) to the closed chains `chainOf wAccts1` and
`chainOf wAccts2`.  The three liquidations make no CPI (`liqFeeBps = 0`), so each transaction is one
`AbstractLiqSameMktKernel.tx_commit`: a `stepOkVal` run and a `slotsOk` readback, all by `decide +kernel`. -/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLiqSameMktKernel

namespace Percolator.Verify.AbstractLiqSameMktTxs

def wProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
def wDexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
def wMktKey : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000003, 0, 3⟩
def wAliceKey : Pubkey := ⟨0x504552435f414c49, 0x4345000000000004, 0, 4⟩
def wAliceOwn : Pubkey := ⟨0x504552435f414c4f, 0x574e000000000005, 0, 5⟩
def wTakerKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000006, 0, 6⟩
def wTakerOwn : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩

theorem wTakerOwn_onCurve : ed25519IsOffCurve wTakerOwn = false := by decide +kernel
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

def dexD (res buf : UInt64) : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) ++
      wPubL wMintKey ++ wPubL wVaultKey ++
      wWordL 1 ++ wWordL 3 ++ wWordL 6060 ++ wWordL 5060 ++
      wWordL 0 ++ wWordL res ++ wWordL 0 ++ wWordL buf))

def mktD (pool oi rawS adlL legs buf badPaid : UInt64) : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32)) ++
      wWordL 1 ++ wPubL wDexKey ++ wPubL wOracleKey ++
      wWordL 1000 ++ wWordL 100 ++ wWordL 0 ++ wWordL 100 ++ wWordL 1000 ++ wWordL 0 ++
      wWordL 2000 ++ wWordL 1000 ++ wWordL 0 ++ wWordL 0 ++ wWordL 1000 ++ wWordL 10000000 ++
      wWordL pool ++ wWordL 0 ++ wWordL 0 ++ wWordL 0 ++
      wWordL oi ++ wWordL oi ++ wWordL 1000000 ++ wWordL rawS ++
      wWordL adlL ++ wWordL ADL_ONE ++
      wWordL K_ZERO ++ wWordL K_ZERO ++
      wWordL 0 ++ wWordL 0 ++ wWordL legs ++ wWordL 10 ++
      wZerosL 96 ++ wWordL buf ++ wZerosL 48 ++ wWordL badPaid))

def wLegBytesL (side : UInt8) (rawB entryK cMm cIm lMm : UInt64) : List UInt8 :=
  wWordL ((1 : UInt64) ||| (side.toUInt64 <<< 8) ||| ((1 : UInt64) <<< 24)) ++
    wWordL 1 ++ wPubL wMktKey ++
    wWordL rawB ++ wWordL entryK ++ wWordL 0 ++
    wWordL cMm ++ wWordL cIm ++ wWordL 100 ++ wWordL lMm

def pflD (legCount id lockTot : UInt64) (own : Pubkey) (cap mm im : UInt64) (leg : List UInt8) : ByteArray :=
  ByteArray.mk (Array.mk (
    wWordL (MAGIC_PORTFOLIO.toUInt64 ||| (legCount <<< 32)) ++
      wWordL id ++ wWordL lockTot ++ wPubL wDexKey ++ wPubL own ++
      wWordL cap ++ wWordL mm ++ wWordL im ++ wZerosL 32 ++ leg ++ wZerosL (7 * 104)))

def wDexData : ByteArray := dexD 0 1000
def wMktData : ByteArray := mktD 0 800000 800000 800000000 3 1000 0
def wAliceData : ByteArray := pflD 1 1 60 wAliceOwn 0 81 161 (wLegBytesL SIDE_LONG 1000000 K_ZERO 81 161 60)
def wTakerData : ByteArray := pflD 0 2 0 wTakerOwn 5000 0 0 (wZerosL 104)
def wBobData : ByteArray :=
  pflD 1 3 0 wBobOwn 0 20 40 (wLegBytesL SIDE_SHORT 200000 (K_ZERO + 500 * K_SCALE) 20 40 0)
/-- Alice and the taker after Tx 1 (mode-1 takeover of `400000` of Alice's `1000000` long). -/
def wAlice1 : ByteArray := pflD 1 1 49 wAliceOwn 11 49 97 (wLegBytesL SIDE_LONG 600000 K_ZERO 49 97 49)
def wTaker1 : ByteArray := pflD 0 2 33 wTakerOwn 4967 33 65 (wLegBytesL SIDE_LONG 400000 K_ZERO 33 65 33)

def acctsOf (dex mkt alice taker bob : ByteArray) : List ChainAcct :=
  [⟨wDexKey, wProgId, 1000000, dex, false⟩,
   ⟨wMktKey, wProgId, 1000000, mkt, false⟩,
   ⟨wAliceKey, wProgId, 1000000, alice, false⟩,
   ⟨wTakerKey, wProgId, 1000000, taker, false⟩,
   ⟨wTakerOwn, systemProgId, 1000000, .empty, false⟩,
   ⟨wBobKey, wProgId, 1000000, bob, false⟩,
   ⟨wLiqTokKey, splTokenProgId, 1000000, wZeros 165, false⟩,
   ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩,
   ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩,
   ⟨splTokenProgId, systemProgId, 1000000, .empty, true⟩]

def wAccts0 : List ChainAcct := acctsOf wDexData wMktData wAliceData wTakerData wBobData
/-- Accounts after Tx 1: the market gains the taker's leg (`activeLegs = 4`). -/
def wAccts1 : List ChainAcct :=
  acctsOf wDexData (mktD 0 800000 800000 800000000 4 1000 0) wAlice1 wTaker1 wBobData
/-- Accounts after Tx 2: Bob's short is closed by mode-0 bankruptcy, `100` of bad debt paid from the buffer. -/
def wAccts2 : List ChainAcct :=
  acctsOf (dexD 100 900) (mktD 100 600000 600000 600000000 3 900 100) wAlice1 wTaker1
    (pflD 1 3 0 wBobOwn 0 0 0 (wZerosL 104))

def wChain0 : Chain := chainOf wAccts0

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

def errCodeOf : SvmStep Unit → Option UInt64
  | .ok () _ => none
  | .err c _ => some c

theorem wB1 : AgaveTxBounds wChain0 wMetas1 wSg1 wIx1 := by
  unfold AgaveTxBounds
  decide +kernel

/-! ### Kernel-checked transactions -/

/-- Compiled `Core.dispatch` on the fast image of a closed chain. -/
abbrev wRun (A : List ChainAcct) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : SvmStep Unit :=
  Core.dispatch ACC_MEM_LO (fastTx (chainOf A) metas sg ix wProgId defaultCpiHandler)

private theorem run1 : stepOkVal (wRun wAccts0 wMetas1 wSg1 wIx1) () = true := by decide +kernel
private theorem chk1a : slotsOk (chainOf wAccts0) wMetas1 wSg1 (stepPost (wRun wAccts0 wMetas1 wSg1 wIx1))
    (chainOf wAccts1) [0, 3, 4, 5, 6, 8] = true := by decide +kernel
private theorem chk1b : slotsOk (chainOf wAccts0) wMetas1 wSg1 (stepPost (wRun wAccts0 wMetas1 wSg1 wIx1))
    (chainOf wAccts1) [1] = true := by decide +kernel
private theorem chk1c : slotsOk (chainOf wAccts0) wMetas1 wSg1 (stepPost (wRun wAccts0 wMetas1 wSg1 wIx1))
    (chainOf wAccts1) [2] = true := by decide +kernel
private theorem chk1d : slotsOk (chainOf wAccts0) wMetas1 wSg1 (stepPost (wRun wAccts0 wMetas1 wSg1 wIx1))
    (chainOf wAccts1) [7] = true := by decide +kernel

/-- **Tx 1 (Alice, mode 1, `reqQty = 400000`)** succeeds and commits to the closed chain `chainOf wAccts1`. -/
theorem tx1 : wStep1 = .ok () wPost1 ∧ wChain1 = chainOf wAccts1 :=
  tx_commit rfl run1 (slotsOk_append chk1a (slotsOk_append chk1b (slotsOk_append chk1c chk1d))) (by decide)
    (by decide +kernel)

private theorem run2 : stepOkVal (wRun wAccts1 wMetas2 wSg2 wIx2) () = true := by decide +kernel
private theorem chk2a : slotsOk (chainOf wAccts1) wMetas2 wSg2 (stepPost (wRun wAccts1 wMetas2 wSg2 wIx2))
    (chainOf wAccts2) [0, 3, 4, 5, 6] = true := by decide +kernel
private theorem chk2b : slotsOk (chainOf wAccts1) wMetas2 wSg2 (stepPost (wRun wAccts1 wMetas2 wSg2 wIx2))
    (chainOf wAccts2) [1] = true := by decide +kernel
private theorem chk2c : slotsOk (chainOf wAccts1) wMetas2 wSg2 (stepPost (wRun wAccts1 wMetas2 wSg2 wIx2))
    (chainOf wAccts2) [2] = true := by decide +kernel

/-- **Tx 2 (Bob, mode 0, same market)** succeeds on `wChain1` and commits to the closed chain `chainOf wAccts2`. -/
theorem tx2 : wStep2 = .ok () wPost2 ∧ wChain2 = chainOf wAccts2 :=
  tx_commit tx1.2 run2 (slotsOk_append chk2a (slotsOk_append chk2b chk2c)) (by decide) (by decide +kernel)

end Percolator.Verify.AbstractLiqSameMktTxs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqSameMktTxs."
