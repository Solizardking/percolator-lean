import Percolator.Verify.AbstractWinnerMode4Chain
import Percolator.Verify.AbstractWinnerFastCpiBase
import Percolator.Verify.AbstractWinnerFrontedWitnessBase
import Percolator.Verify.AbstractOp23LpGrowWitnessCommon
import LeanSVM.Verify.Hygiene

/-!
Concrete `mode = 4` LP-growing fixture (`m4Chain0` on `concreteTypedWorld` / `fKeys` with real SHA-256
vault PDA, 2-leg Taker closing Long BTC at slot 0 + sibling Long ETH at slot 1, unallocated AMM LP)
and O(1) `fastSerializeTxWithCpi` agreement (`m4Serialize_eq_fast`) (Issue #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Fixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractOp23LpGrowWitnessCommon
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedFixture
open Percolator.Verify.AbstractWinnerFrontedHarness Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerFastCpiBase Percolator.Verify.AbstractWinnerMode4Setup

def m4DexPieces : List BufPiece :=
  [.word (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40)), .pub fMintKey, .pub fVaultKey,
   .word 3, .word 3, .word 21000000, .word 20000000, .word 50000, .word 50000, .word 0, .word 0]
def m4MktPieces : List BufPiece :=
  [.word MAGIC_MARKET.toUInt64, .word 1, .pub fDexKey, .pub fOracleKey, .word 1000000, .word 99, .word 0,
   .word 99, .word 1000, .word 0, .word 1000, .word 500, .word 10, .word 0, .word 1000, .word 10000000,
   .word 50000, .word 0, .word 500, .word 0, .word 800000, .word 800000, .word 1000000, .word 1000000,
   .word 800000, .word 800000, .word (K_ZERO + 10000000), .word K_ZERO, .word 0, .word 0, .word 1,
   .word 500, .word 0, .pub fRewardRecip, .zeros 120]
def m4TakerPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((2 : UInt64) <<< 32)), .word 1, .word 75000, .pub fDexKey,
   .pub fOwnerWKey, .word 500000, .word 75000, .word 150000, .zeros 32,
   .word ((1 : UInt64) ||| (SIDE_LONG.toUInt64 <<< 8)), .word 1, .pub fMktKey, .word 500000, .word K_ZERO,
   .word 500, .word 25000, .word 50000, .word 100, .word 25000] ++
  mkLegPieces 2 mEthMktKey SIDE_LONG ++ [.zeros (6 * 104)]
def m4LpPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)), .word 2, .word 0, .pub fDexKey,
   .pub fLpOwnerKey, .word 10000000, .word 0, .word 0, .pub fMatcherCtxKey, .zeros (8 * 104)]

def m4D0Val : Dex := { mkDexVal 3 21000000 20000000 50000 with totalResidual := 50000 }
def m4M0Val : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, fDexKey, fOracleKey, 1000000, 99, 0, 99, 1000, 1000, 500, 10, 0, 1000,
   10000000, 50000, 0, 500, 0, 800000, 800000, 1000000, 1000000, 800000, 800000,
   K_ZERO + 10000000, K_ZERO, 0, 0, 1, 500, 0, fRewardRecip, 0, 0, 0, ⟨0,0,0,0⟩, 0, ⟨0,0,0,0⟩, 0, 0, 0⟩
def m4EthMktVal : Market := { mkMktVal K_ZERO K_ZERO with marketId := 2, insFronted := 0, cumFronted := 0 }
def m4HT0Val : PortfolioHeader := ⟨MAGIC_PORTFOLIO, 2, 1, 75000, fDexKey, fOwnerWKey, 500000, 75000, 150000, ⟨0,0,0,0⟩⟩
def m4HL0Val : PortfolioHeader := ⟨MAGIC_PORTFOLIO, 1, 2, 0, fDexKey, fLpOwnerKey, 10000000, 0, 0, fMatcherCtxKey⟩
def m4LT0Val : Leg := ⟨1, SIDE_LONG, 0, 0, 1, fMktKey, 500000, K_ZERO, 500, 25000, 50000, 100, 25000⟩
def m4LL0Val : Leg := ⟨0, 0, 0, 0, 0, ⟨0,0,0,0⟩, 0, 0, 0, 0, 0, 0, 0⟩
def m4SibVal : Leg := ⟨1, SIDE_LONG, 0, 0, 2, mEthMktKey, 1000000, K_ZERO, 0, 50000, 100000, 100, 50000⟩

def m4DexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces m4DexPieces)
def m4MktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces m4MktPieces)
def m4PflWAcct : ChainAcct := mkAcct fPflWKey fProgId 1000000 (baOfPieces m4TakerPieces)
def m4LpPflAcct : ChainAcct := mkAcct fLpPflKey fProgId 1000000 (baOfPieces m4LpPieces)
def m4CtxAcct : ChainAcct := mkAcct fMatcherCtxKey fMatcherProgKey 1000000 (baOfPieces (mkAmmCtxPieces 20 10))
def m4VaultAcct : ChainAcct := mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 21000000))
def m4Accts : List ChainAcct :=
  [m4DexAcct, m4PflWAcct, fOwnerWAcct, m4LpPflAcct, fMatcherProgAcct, m4CtxAcct,
   m4MktAcct, fFeedAcct, mEthMktAcct, fTokWAcct, fMintAcct, m4VaultAcct]
def m4Chain0 : Chain := mkChain 100 m4Accts
def m4Metas23 : List TxAccMeta := op23Mode4Metas fKeys [mEthMktKey]
def m4Op23Ix : ByteArray := baOfPieces [.u8 23, .u8 1, .u8 4, .u8 0, .word 400000, .word 0]
def m4Spec8 : SerializedAccSpec :=
  { isWritable := 0, isSigner := 0, isExecutable := 0, key := mEthMktKey, owner := fProgId,
    lamports := 1000000, dataLen := 464 }
def m4Specs9 : List SerializedAccSpec := fSpecs23 ++ [m4Spec8]
def m4Dpairs9 :=
  mkDpairs23 m4DexPieces m4TakerPieces m4LpPieces (mkAmmCtxPieces 20 10) m4MktPieces ++ [(mEthMktPieces, 464, m4Spec8)]
def m4FastState0 : SvmState :=
  fastSerializeTxWithCpi m4Chain0 m4Specs9 m4Dpairs9 9 (totalAccsBytes m4Specs9) m4Op23Ix fProgId fRealOracleAmmCpi

theorem m4Serialize_eq_fast :
    serializeTxWithCpi m4Chain0 m4Metas23 [fOwnerWKey] m4Op23Ix fProgId fRealOracleAmmCpi = m4FastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi m4Chain0 m4Metas23 [fOwnerWKey] m4Op23Ix fProgId
    fRealOracleAmmCpi m4Specs9 m4Dpairs9 9 (totalAccsBytes m4Specs9) (by decide +kernel) rfl (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact ⟨rfl, rfl, rfl⟩
  | j + 9 =>
    have : m4Dpairs9.length = 9 := rfl
    omega

theorem m4Chain0_cdb : ChainDataBounded m4Chain0 :=
  cdb_of_forall_mem fun a ha => by
    simp only [m4Accts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def m4Bundle : TxSlotBundle m4Chain0 m4Metas23 [fOwnerWKey] m4Op23Ix fProgId 9 :=
  AgaveConstructiveStep.ofChainDataBounded (progId := fProgId) (metas := m4Metas23)
    (signers := [fOwnerWKey]) m4Chain0_cdb
    (by simp [m4Metas23, op23Mode4Metas, AbstractWinnerFrontedOp23Core.op23AmmMetas, MAX_TX_ACCOUNTS])
    (by decide) (by decide)

theorem m4Nd : ∀ i : Fin 9, m4Bundle.nonDup i = true := by
  intro ⟨n, hn⟩
  match n with
  | 0 => exact (by decide +kernel : m4Bundle.nonDup ⟨0, by decide⟩ = true)
  | 1 => exact (by decide +kernel : m4Bundle.nonDup ⟨1, by decide⟩ = true)
  | 2 => exact (by decide +kernel : m4Bundle.nonDup ⟨2, by decide⟩ = true)
  | 3 => exact (by decide +kernel : m4Bundle.nonDup ⟨3, by decide⟩ = true)
  | 4 => exact (by decide +kernel : m4Bundle.nonDup ⟨4, by decide⟩ = true)
  | 5 => exact (by decide +kernel : m4Bundle.nonDup ⟨5, by decide⟩ = true)
  | 6 => exact (by decide +kernel : m4Bundle.nonDup ⟨6, by decide⟩ = true)
  | 7 => exact (by decide +kernel : m4Bundle.nonDup ⟨7, by decide⟩ = true)
  | 8 => exact (by decide +kernel : m4Bundle.nonDup ⟨8, by decide⟩ = true)
  | n + 9 => exact absurd hn (by omega)

def m4CpiIx : ByteArray :=
  baOfPieces [.word 258, .word 10000000, .word 100, .word 1,
    .word ((4 : UInt64) ||| ((2 : UInt64) <<< 16)), .word 1, .word 400000, .word 0,
    .word 1000000, .word 500]
def m4AmmDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(mkAmmCtxPieces 20 10, 1856, fSpec5), (fFeedPieces, 32, fSpec7), (m4LpPieces, 976, fSpec3Ro)]
def m4Amm0 : SvmState := ammFastState m4AmmDpairs m4CpiIx
private def m4AmmRun := OracleAmmMatcher.dispatch ACC_MEM_LO m4Amm0
def m4Amm1 : SvmState := match m4AmmRun with | .ok _ s => s | .err _ s => s

theorem m4Amm_ok : OracleAmmMatcher.dispatch ACC_MEM_LO m4Amm0 = .ok () m4Amm1 := by
  obtain ⟨u, s, h⟩ := of_stepOk_val (step := m4AmmRun) (by decide +kernel)
  cases u
  unfold m4Amm1
  change m4AmmRun = .ok () s at h
  rw [h]
  exact h

theorem m4AmmHdr_ok :
    m4Amm1.readU32 (ACC_MEM_LO + 96 + AmmOff.magic) = MAGIC_MRET ∧
    m4Amm1.readU32 (ACC_MEM_LO + 96 + AmmOff.status) = 0 ∧
    m4Amm1.readU64 (ACC_MEM_LO + 96 + AmmOff.seq) = 1 ∧
    m4Amm1.readU64 (ACC_MEM_LO + 96 + AmmOff.quotesBase) = 996800 ∧
    m4Amm1.readU64 (ACC_MEM_LO + 96 + (AmmOff.quotesBase + 8)) = 400000 := by decide +kernel

theorem m4Front_ok : fastFrontCheck m4FastState0 m4CpiIx 4 0 400000 9 gPidV = true := by
  decide +kernel

theorem m4InLp0 (j : UInt64) (hj : j.toNat < 8) :
    (Leg.read m4FastState0 (legPtrAt gLpDataV j)).active = 0 := by
  match hN : j.toNat with
  | 0 => exact (show j = 0 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 1 => exact (show j = 1 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 2 => exact (show j = 2 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 3 => exact (show j = 3 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 4 => exact (show j = 4 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 5 => exact (show j = 5 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 6 => exact (show j = 6 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 7 => exact (show j = 7 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | _ + 8 => omega

theorem m4InTk0 (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (Leg.read m4FastState0 (legPtrAt gTakerDataV j)).active = 0 := by
  match hN : j.toNat with
  | 0 => exact absurd (UInt64.toNat_inj.mp hN) h0
  | 1 => exact absurd (UInt64.toNat_inj.mp hN) h1
  | 2 => exact (show j = 2 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 3 => exact (show j = 3 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 4 => exact (show j = 4 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 5 => exact (show j = 5 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 6 => exact (show j = 6 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | 7 => exact (show j = 7 from UInt64.toNat_inj.mp hN) ▸ by decide +kernel
  | _ + 8 => omega

#print axioms m4Serialize_eq_fast
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Fixture."

end Percolator.Verify.AbstractWinnerMode4Fixture