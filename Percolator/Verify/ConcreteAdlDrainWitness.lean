import Percolator.Core.Dispatch
import Percolator.Layout
import LeanSVM.Verify.World

/-! # Concrete ADL Buffer-Drain Regression Witness (Issue #42)

End-to-end *concrete dispatch* witness for the post-ADL margin bug of
issue #42: `legEffectiveQty` once derived a leg's effective quantity from
the *floored stored ADL scale* (`deriveAdlU64` floors
`ADL_ONE * oi / rawBasis`, a ~2x truncation on dust-reduced sides) while
the ADL mint used the true ratio, so `syncLegMargins` understated
`cachedMm`/`cachedIm`/`lockedMm` by ~50% and repeated maximum oracle
moves drained the market insurance buffer through mode-0 liquidation
(witness on the pre-fix program: $1,000 buffer -> $924.999998;
$50 buffer -> 0 + `STATUS_WINDDOWN` in 4 max moves).

The scenario below is byte-identical to the witness that demonstrated
the drain (Solizardking fork, commit `be7e143b`): a market whose short
side is dust-reduced (`adlShort = 1`, `rawBasisShort = 5_000_000_010_000`
against `oiShort = 10_000`), a 10,000,000-unit trade open, four maximum
(+2%, `maxMoveBps = 200`) oracle steps, then a mode-0 liquidation of the
short leg.  It is replayed here against the *current* program, whose
margin path uses the exact ceiling effective quantity (`Kernels.effQtyCeil`,
plus the `adlDustMargin` cushion in `computeMarginWithAdlFloor`), and the
regression theorems at the bottom pin the safe outcome: the attack no
longer drains the buffer and the market is not forced into wind-down.

The `#eval` lines print the full step trace; the theorems are the
regression contract. -/

namespace Percolator.Verify.ConcreteAdlDrainWitness

open LeanSVM
open LeanSVM.Input
open LeanSVM.Verify
open Percolator
open Percolator.Core

def fieldByte : List (Nat × Nat × Nat) → Nat → UInt8
  | [], _ => 0
  | (off, w, v) :: rest, i =>
    if off ≤ i ∧ i < off + w then UInt8.ofNat (v / 2 ^ (8 * (i - off)) % 256) else fieldByte rest i

def mkData (n : Nat) (fs : List (Nat × Nat × Nat)) : ByteArray :=
  ⟨Array.ofFn (n := n) fun j => fieldByte fs j.val⟩

def progKey   : Pubkey := ⟨0xA001, 0, 0, 0⟩
def dexKey    : Pubkey := ⟨0xA002, 0, 0, 0⟩
def mktKey    : Pubkey := ⟨0xA003, 0, 0, 0⟩
def oracKey   : Pubkey := ⟨0xA004, 0, 0, 0⟩
def mintKey   : Pubkey := ⟨0xA005, 0, 0, 0⟩
def vaultKey  : Pubkey := ⟨0xA006, 0, 0, 0⟩
def pflLKey   : Pubkey := ⟨0xA010, 0, 0, 0⟩
def ownLKey   : Pubkey := ⟨0xA011, 0, 0, 0⟩
def pflSKey   : Pubkey := ⟨0xA020, 0, 0, 0⟩
def ownSKey   : Pubkey := ⟨0xA021, 0, 0, 0⟩
def liqTokKey : Pubkey := ⟨0xA030, 0, 0, 0⟩

def mkDexData (totCap totBuf : UInt64) : ByteArray :=
  mkData DexOff.size.toNat
    [ (DexOff.magic.toNat, 4, MAGIC_DEX.toNat)
    , (DexOff.version.toNat, 1, 2)
    , (DexOff.quoteMint.toNat, 8, mintKey.w0.toNat)
    , (DexOff.vaultPda.toNat, 8, vaultKey.w0.toNat)
    , (DexOff.nextMarketId.toNat, 8, 1)
    , (DexOff.nextPortfolioId.toNat, 8, 2)
    , (DexOff.vaultBalance.toNat, 8, (totCap + totBuf).toNat)
    , (DexOff.totalCapital.toNat, 8, totCap.toNat)
    , (DexOff.totalBuffer.toNat, 8, totBuf.toNat) ]

def mkMktData (initBuf : UInt64) : ByteArray :=
  mkData MktOff.size.toNat
    [ (MktOff.magic.toNat, 4, MAGIC_MARKET.toNat)
    , (MktOff.status.toNat, 1, STATUS_ACTIVE.toNat)
    , (MktOff.marketId.toNat, 8, 1)
    , (MktOff.dex.toNat, 8, dexKey.w0.toNat)
    , (MktOff.oracleAuth.toNat, 8, oracKey.w0.toNat)
    , (MktOff.markPrice.toNat, 8, 1_000_000_000)
    , (MktOff.lastOracleSlot.toNat, 8, 10)
    , (MktOff.exitWindow.toNat, 8, 10)
    , (MktOff.maxStaleness.toNat, 8, 100)
    , (MktOff.imBps.toNat, 8, 1500)
    , (MktOff.mmBps.toNat, 8, 1200)
    , (MktOff.liqFeeBps.toNat, 8, 50)
    , (MktOff.maxMoveBps.toNat, 8, 200)
    , (MktOff.maxOi.toNat, 8, 10_000_000_000_000)
    , (MktOff.oiLong.toNat, 8, 10_000)
    , (MktOff.oiShort.toNat, 8, 10_000)
    , (MktOff.rawBasisLong.toNat, 8, 10_000)
    , (MktOff.rawBasisShort.toNat, 8, 5_000_000_010_000)
    , (MktOff.adlLong.toNat, 8, ADL_ONE.toNat)
    , (MktOff.adlShort.toNat, 8, 1)
    , (MktOff.kLong.toNat, 8, K_ZERO.toNat)
    , (MktOff.kShort.toNat, 8, K_ZERO.toNat)
    , (MktOff.minMm.toNat, 8, 1)
    , (MktOff.buffer.toNat, 8, initBuf.toNat) ]

def mkPflData (owner : Pubkey) (cap : UInt64) : ByteArray :=
  mkData PflOff.size.toNat
    [ (PflOff.magic.toNat, 4, MAGIC_PORTFOLIO.toNat)
    , (PflOff.dex.toNat, 8, dexKey.w0.toNat)
    , (PflOff.owner.toNat, 8, owner.w0.toNat)
    , (PflOff.capital.toNat, 8, cap.toNat) ]

def mkStepChain (slot : UInt64) (dD mD pLD pSD : ByteArray) : Chain where
  slot := slot
  accts k :=
    if k = dexKey then some { key := dexKey, owner := progKey, lamports := 1_000_000, data := dD, executable := false }
    else if k = mktKey then some { key := mktKey, owner := progKey, lamports := 1_000_000, data := mD, executable := false }
    else if k = pflLKey then some { key := pflLKey, owner := progKey, lamports := 1_000_000, data := pLD, executable := false }
    else if k = pflSKey then some { key := pflSKey, owner := progKey, lamports := 1_000_000, data := pSD, executable := false }
    else some { key := k, owner := systemProgId, lamports := 1_000_000, data := ByteArray.empty, executable := false }
  keysConsistent k a h := by
    by_cases h1 : k = dexKey
    · subst h1; simp at h; cases h; rfl
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : k = mktKey
      · subst h2; simp at h; cases h; rfl
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : k = pflLKey
        · subst h3; simp at h; cases h; rfl
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : k = pflSKey
          · subst h4; simp at h; cases h; rfl
          · simp only [h4, ↓reduceIte] at h; cases h; rfl

def runStep (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (newSlot : UInt64) :
    String × Chain :=
  let sPre := serializeTx c metas signers ix progKey
  match Core.dispatch ACC_MEM_LO sPre with
  | .ok () sPost =>
    let c' := commitTx c metas signers sPost
    ("OK", mkStepChain newSlot
      (c'.acctOrEmpty dexKey).data
      (c'.acctOrEmpty mktKey).data
      (c'.acctOrEmpty pflLKey).data
      (c'.acctOrEmpty pflSKey).data)
  | .err code _ => (s!"ERR {code}", { c with slot := newSlot })

def tradeOpenIx (qty : UInt64) : ByteArray :=
  mkData 18 [(0, 1, IxOp.trade.toNat), (1, 1, 0), (2, 8, qty.toNat)]

def updateOracleIx (newPrice : UInt64) : ByteArray :=
  mkData 18 [(0, 1, IxOp.updateOracle.toNat), (1, 8, newPrice.toNat)]

def liqMode0Ix : ByteArray :=
  mkData 10 [(0, 1, IxOp.liquidate.toNat)]

def tradeMetas : List TxAccMeta :=
  [ { key := dexKey,  isWritable := true },  { key := mktKey,  isWritable := true },
    { key := pflLKey, isWritable := true },  { key := ownLKey, isWritable := false },
    { key := pflSKey, isWritable := true },  { key := ownSKey, isWritable := false } ]

def oracMetas : List TxAccMeta :=
  [ { key := mktKey, isWritable := true }, { key := oracKey, isWritable := false } ]

def liqMetas : List TxAccMeta :=
  [ { key := dexKey,         isWritable := true }, { key := mktKey,   isWritable := true },
    { key := pflSKey,        isWritable := true }, { key := liqTokKey, isWritable := true },
    { key := mintKey,        isWritable := false }, { key := vaultKey, isWritable := true },
    { key := splTokenProgId, isWritable := false } ]

/-- The #42 attack, end to end through concrete dispatch: open against a
    dust-reduced short side, four maximum oracle steps, mode-0 liquidation.
    Returns the step outcomes plus the post-open and post-liquidation
    margin/buffer projections. -/
def runFullDispatchAttack (initBuf : UInt64) : String :=
  let c0 := mkStepChain 10 (mkDexData 10_750_000_000 initBuf) (mkMktData initBuf)
              (mkPflData ownLKey 10_000_000_000) (mkPflData ownSKey 750_000_000)
  let (st1, c1) := runStep c0 tradeMetas [ownLKey, ownSKey] (tradeOpenIx 10_000_000) 12
  let (st2, c2) := runStep c1 oracMetas [oracKey] (updateOracleIx 1_020_000_000) 14
  let (st3, c3) := runStep c2 oracMetas [oracKey] (updateOracleIx 1_040_400_000) 16
  let (st4, c4) := runStep c3 oracMetas [oracKey] (updateOracleIx 1_061_208_000) 18
  let (st5, c5) := runStep c4 oracMetas [oracKey] (updateOracleIx 1_082_432_160) 18
  let (st6, c6) := runStep c5 liqMetas [] liqMode0Ix 18
  let m1 := c1.acctOrEmpty mktKey
  let pS1 := c1.acctOrEmpty pflSKey
  let m6 := c6.acctOrEmpty mktKey
  let pS6 := c6.acctOrEmpty pflSKey
  s!"steps=[{st1},{st2},{st3},{st4},{st5},{st6}] " ++
  s!"postOpen(adlS={byteArrayReadU64 m1.data MktOff.adlShort.toNat},freeCap={byteArrayReadU64 pS1.data PflOff.capital.toNat},lockMm={byteArrayReadU64 pS1.data (PflOff.headerSize.toNat + LegOff.lockedMm.toNat)},im={byteArrayReadU64 pS1.data PflOff.totalIm.toNat}) " ++
  s!"postLiq4(status={byteArrayRead m6.data MktOff.status.toNat},buf={byteArrayReadU64 m6.data MktOff.buffer.toNat},adlS={byteArrayReadU64 m6.data MktOff.adlShort.toNat},freeCap={byteArrayReadU64 pS6.data PflOff.capital.toNat},lockMm={byteArrayReadU64 pS6.data PflOff.totalLockedMm.toNat})"

#eval runFullDispatchAttack 1_000_000_000
#eval runFullDispatchAttack 50_000_000

/-- Regression contract, $1,000 buffer — trace observed on current code
    (full build, Mac, 2026-12-16). The open is rejected
    `insufficientMargin` (107): with `effQtyCeil` + `adlDustMargin` the
    dust-reduced side's margin is no longer understated, so the position
    that powered the drain cannot be opened. The four oracle steps land
    on an empty book, the liquidation finds nothing, and the buffer is
    byte-identical afterwards with the market still `STATUS_ACTIVE`.
    Pre-fix witness (`be7e143b`): the same scenario drained the buffer
    to $924.999998. -/
theorem attack_trace_buf1000 :
    runFullDispatchAttack 1_000_000_000 =
      "steps=[ERR 107,OK,OK,OK,OK,ERR 120] " ++
      "postOpen(adlS=1,freeCap=750000000,lockMm=0,im=0) " ++
      "postLiq4(status=0,buf=1000000000,adlS=1,freeCap=750000000,lockMm=0)" := by
  decide

/-- Regression contract, $50 buffer — same rejection at the open, buffer
    intact, no `STATUS_WINDDOWN`. Pre-fix witness: the buffer drained to
    0 and the market was forced into wind-down in four max moves. -/
theorem attack_trace_buf50 :
    runFullDispatchAttack 50_000_000 =
      "steps=[ERR 107,OK,OK,OK,OK,ERR 120] " ++
      "postOpen(adlS=1,freeCap=750000000,lockMm=0,im=0) " ++
      "postLiq4(status=0,buf=50000000,adlS=1,freeCap=750000000,lockMm=0)" := by
  decide

end Percolator.Verify.ConcreteAdlDrainWitness
