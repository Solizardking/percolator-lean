import Percolator.Verify.TypedOp23SettledBatch

/-!
Concrete compiled Op 23 (`TradeWithMatcher`) non-vacuity fixture for Issue #145:
a winning Long (`M.kLong = K_ZERO + 10_000_000 > LL.entryK = K_ZERO`, `LL.posPnl = 500 > 0`)
closed in `mode = 1` (`takerIsLong = 1`, `k = 1`) against a losing Short LP
(`M.kShort = K_ZERO - 10_000_000 < LS.entryK = K_ZERO`) at off-mark `execPrice = 1_001_000`
(`> M.markPrice = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch

def wProgId : Pubkey := ⟨0x504552435f434f52, 0x4500000000000001, 0, 1⟩
def wDexKey : Pubkey := ⟨0x504552435f444558, 0x0000000000000002, 0, 2⟩
def wTakerPflKey : Pubkey := ⟨0x504552435f544b52, 0x50464c0000000003, 0, 3⟩
def wTakerOwnerKey : Pubkey := ⟨0x504552435f544b52, 0x4f574e0000000004, 0, 4⟩
def wLpPflKey : Pubkey := ⟨0x504552435f4c505f, 0x50464c0000000005, 0, 5⟩
def wLpOwnerKey : Pubkey := ⟨0x504552435f4c505f, 0x4f574e0000000006, 0, 6⟩
def wMatcherProgId : Pubkey := ⟨0x504552435f4d5443, 0x4850520000000007, 0, 7⟩
def wMatcherCtxKey : Pubkey := ⟨0x504552435f4d5443, 0x4843540000000008, 0, 8⟩
def wMktKey : Pubkey := ⟨0x504552435f4d4b54, 0x0000000000000009, 0, 9⟩
def wMintKey : Pubkey := ⟨0x504552435f4d4e54, 0x000000000000000a, 0, 10⟩
def wVaultKey : Pubkey := ⟨0x504552435f564c54, 0x000000000000000b, 0, 11⟩
def wOracleKey : Pubkey := ⟨0x504552435f4f5243, 0x000000000000000c, 0, 12⟩

def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3

def wDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) ++
    wPub wMintKey ++ wPub wVaultKey ++
    wWord 2 ++ wWord 3 ++ wWord 650000 ++ wWord 600000 ++
    wWord 0 ++ wWord 50000 ++ wWord 0 ++ wWord 0

def wMktData : ByteArray :=
  wWord MAGIC_MARKET.toUInt64 ++ wWord 1 ++ wPub wDexKey ++ wPub wOracleKey ++
    wWord 1000000 ++ wWord 100 ++ wWord 0 ++ wWord 100 ++ wWord 1000 ++ wWord 0 ++
    wWord 1000 ++ wWord 500 ++ wWord 0 ++ wWord 0 ++ wWord 1000 ++ wWord 10000000 ++
    wWord 50000 ++ wWord 0 ++ wWord 500 ++ wWord 0 ++
    wWord 1000000 ++ wWord 1000000 ++ wWord 1000000 ++ wWord 1000000 ++
    wWord ADL_ONE ++ wWord ADL_ONE ++
    wWord (K_ZERO + 10000000) ++ wWord (K_ZERO - 10000000) ++
    wWord 0 ++ wWord 0 ++ wWord 2 ++ wWord 10000 ++ wZeros 160

def wLegBytes (side : UInt8) (posPnl : UInt64) : ByteArray :=
  wWord ((1 : UInt64) ||| (side.toUInt64 <<< 8)) ++ wWord 1 ++ wPub wMktKey ++
    wWord 1000000 ++ wWord K_ZERO ++ wWord posPnl ++
    wWord 50000 ++ wWord 100000 ++ wWord 100 ++ wWord 50000

def wTakerPflData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
    wWord 1 ++ wWord 50000 ++ wPub wDexKey ++ wPub wTakerOwnerKey ++
    wWord 200000 ++ wWord 50000 ++ wWord 100000 ++ wZeros 32 ++
    wLegBytes SIDE_LONG 500 ++ wZeros (7 * 104)

def wLpPflData : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
    wWord 2 ++ wWord 50000 ++ wPub wDexKey ++ wPub wLpOwnerKey ++
    wWord 300000 ++ wWord 50000 ++ wWord 100000 ++ wPub wMatcherCtxKey ++
    wLegBytes SIDE_SHORT 0 ++ wZeros (7 * 104)

def wMatcherCtxData : ByteArray := wZeros 128

def wAccts : List ChainAcct :=
  [⟨wDexKey, wProgId, 1000000, wDexData, false⟩,
   ⟨wTakerPflKey, wProgId, 1000000, wTakerPflData, false⟩,
   ⟨wTakerOwnerKey, systemProgId, 1000000, .empty, false⟩,
   ⟨wLpPflKey, wProgId, 1000000, wLpPflData, false⟩,
   ⟨wMatcherProgId, systemProgId, 1000000, .empty, true⟩,
   ⟨wMatcherCtxKey, wMatcherProgId, 1000000, wMatcherCtxData, false⟩,
   ⟨wMktKey, wProgId, 1000000, wMktData, false⟩]

def wChain : Chain :=
  { slot := 100
    accts := fun k => wAccts.find? (fun a => a.key == k)
    keysConsistent := fun k _ h => beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h) }

def wMetas : List TxAccMeta :=
  [⟨wDexKey, true⟩, ⟨wTakerPflKey, true⟩, ⟨wTakerOwnerKey, false⟩,
   ⟨wLpPflKey, true⟩, ⟨wMatcherProgId, false⟩, ⟨wMatcherCtxKey, true⟩, ⟨wMktKey, true⟩]

def wSigners : List Pubkey := [wTakerOwnerKey]

/-- Op 23 (`k = 1`), `mode = 1` (close), `takerIsLong = 1` (closing winning long),
    `maxQty = 1_000_000`, `limitPrice = 0`. -/
def wOp23Ix : ByteArray :=
  ByteArray.mk #[23, 1, 1, 1] ++ wWord 1000000 ++ wWord 0

def writeU64Mem (mem : Ptr → UInt8) (p v : UInt64) : Ptr → UInt8 :=
  fun a =>
    if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then
      u64Byte v (a.toNat - p.toNat)
    else mem a

/-- Concrete CPI matcher handler returning `(MAGIC_MRET, status = 0, seq = 1)` and off-mark quote
    `(execPrice = 1_001_000, fillQty = 1_000_000)` in `matcherCtx` (`inv.infos[0]`). -/
def wMatcherCpi : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | a :: _ =>
    let m1 := writeU64Mem mem a.dataPtr MAGIC_MRET.toUInt64
    let m2 := writeU64Mem m1 (a.dataPtr + 8) 1
    let m3 := writeU64Mem m2 (a.dataPtr + 16) 1001000
    let m4 := writeU64Mem m3 (a.dataPtr + 24) 1000000
    (0, m4)
  | [] => (1, mem)

/-- Initial serialized SVM transaction state for the winning-long Op 23 witness. -/
def wState0 : SvmState :=
  serializeTxWithCpi wChain wMetas wSigners wOp23Ix wProgId wMatcherCpi

private def svmOk {α : Type} : SvmStep α → Bool
  | .ok _ _ => true
  | .err _ _ => false

/-- Concrete `matcherFront` result and post-front state. -/
def wFrontStep : SvmStep MatcherFront := matcherFront ACC_MEM_LO wState0

def wFront : MatcherFront :=
  match wFrontStep with
  | .ok f _ => f
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩

def wStateM : SvmState :=
  match wFrontStep with
  | .ok _ sM => sM
  | .err _ sM => sM

def wCpiStep : SvmStep UInt64 :=
  sysInvokeSignedC wFront.wire.1 wFront.wire.2.1 wFront.wire.2.2 0 0 wStateM

def wStateC : SvmState :=
  match wCpiStep with
  | .ok _ sC => sC
  | .err _ sC => sC

def wSetupStep : SvmStep Unit := matcherBackSetup wFront wStateC

def wStateLoop : SvmState :=
  match wSetupStep with
  | .ok _ sL => sL
  | .err _ sL => sL

theorem wFront_ok : matcherFront ACC_MEM_LO wState0 = .ok wFront wStateM := by
  have hOk : svmOk wFrontStep = true := by decide +kernel
  unfold wFront wStateM
  change wFrontStep = _
  cases h : wFrontStep with
  | ok f sM => rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem wCpi_ok :
    sysInvokeSignedC wFront.wire.1 wFront.wire.2.1 wFront.wire.2.2 0 0 wStateM = .ok 0 wStateC := by
  have hOk : (match wCpiStep with | .ok rc _ => rc == 0 | .err _ _ => false) = true := by
    decide +kernel
  unfold wStateC
  change wCpiStep = _
  cases h : wCpiStep with
  | ok rc sC =>
    rw [h] at hOk
    have h0 : rc = 0 := beq_iff_eq.mp hOk
    subst h0
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem wSetup_ok : matcherBackSetup wFront wStateC = .ok () wStateLoop := by
  have hOk : svmOk wSetupStep = true := by decide +kernel
  unfold wStateLoop
  change wSetupStep = _
  cases h : wSetupStep with
  | ok u sL =>
    cases u
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem wHdr_ok :
    wStateC.readU32 (wFront.mcData + AmmOff.magic) = MAGIC_MRET ∧
    wStateC.readU32 (wFront.mcData + AmmOff.status) = 0 ∧
    wStateC.readU64 (wFront.mcData + AmmOff.seq) = wFront.reqSeq := by
  decide +kernel

theorem wPre_winning_long_facts :
    let mktPtr := AccountView.dataPtr (wStateLoop.readU64 wFront.mktArr)
    let M0 := Market.read wState0 mktPtr
    let LL0 := Leg.read wState0 (legPtrAt wFront.takerData 0)
    let LS0 := Leg.read wState0 (legPtrAt wFront.lpData 0)
    M0.kLong > LL0.entryK ∧
    0 < LL0.posPnl.toNat ∧
    M0.kShort < LS0.entryK ∧
    (PortfolioHeader.read wState0 wFront.takerData).capital = 200000 ∧
    (PortfolioHeader.read wState0 wFront.lpData).capital = 300000 := by
  decide +kernel

end Percolator.Verify.TypedOp23SettledWitnessFixture

#print axioms Percolator.Verify.TypedOp23SettledWitnessFixture.wFront_ok
#print axioms Percolator.Verify.TypedOp23SettledWitnessFixture.wCpi_ok
#print axioms Percolator.Verify.TypedOp23SettledWitnessFixture.wSetup_ok
#print axioms Percolator.Verify.TypedOp23SettledWitnessFixture.wPre_winning_long_facts
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessFixture."
