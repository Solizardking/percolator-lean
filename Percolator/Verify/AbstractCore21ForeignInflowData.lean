/-
  Percolator.Verify.AbstractCore21ForeignInflowData
  Multi-DEX concrete `AccountDb` fixture and kernel-checked pre-state facts for
  `AbstractCore21ForeignInflowWitness` (`percolator-lean#190`).
-/
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21ForeignInflowData

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers

def inflowPid : Pubkey := concreteTypedWorld.progId
def inflowDexA : Pubkey := ⟨0x20, 0, 0, 0⟩
def inflowVaultA : Pubkey := ⟨0x30, 0, 0, 0⟩
def inflowDexB : Pubkey := concreteTypedWorld.dexKey
def inflowVaultB : Pubkey := concreteTypedWorld.vaultKey
def inflowMint : Pubkey := ⟨0x10, 0, 0, 0⟩
def inflowPflB : Pubkey := ⟨0x40, 0, 0, 0⟩
def inflowOwnB : Pubkey := ⟨0x50, 0, 0, 0⟩

private def wSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩
private def wU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]
private def wU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  wU32 off v.toUInt32 ++ wU32 (off + 4) (v >>> 32).toUInt32
private def wPub (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wU64 off k.w0 ++ wU64 (off + 8) k.w1 ++ wU64 (off + 16) k.w2 ++ wU64 (off + 24) k.w3

def inflowDexAData : ByteArray :=
  wSparse Dex.size.toNat (wU32 Dex.magicOff.toNat MAGIC_DEX ++
    [(Dex.vaultBumpOff.toNat, 255), (Dex.decimalsOff.toNat, 6)] ++
    wPub Dex.quoteMintOff.toNat inflowMint ++ wPub Dex.vaultPdaOff.toNat inflowVaultA)
def inflowVaultAData : ByteArray := wSparse 165 (wPub 0 inflowMint ++ wPub 32 inflowVaultA ++ [(108, 1)])
def inflowDexBData : ByteArray :=
  wSparse Dex.size.toNat (wU32 Dex.magicOff.toNat MAGIC_DEX ++
    [(Dex.vaultBumpOff.toNat, 255), (Dex.decimalsOff.toNat, 6)] ++
    wPub Dex.quoteMintOff.toNat inflowMint ++ wPub Dex.vaultPdaOff.toNat inflowVaultB ++
    wU64 Dex.nextMarketIdOff.toNat 1 ++ wU64 Dex.vaultBalanceOff.toNat 10 ++ wU64 Dex.totalCapitalOff.toNat 10)
def inflowVaultBData : ByteArray :=
  wSparse 165 (wPub 0 inflowMint ++ wPub 32 inflowVaultB ++ wU64 64 10 ++ [(108, 1)])
def inflowPflBData : ByteArray :=
  wSparse portfolioLayout.totalSize.toNat (wU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    wPub PortfolioHeader.dexOff.toNat inflowDexB ++ wPub PortfolioHeader.ownerOff.toNat inflowOwnB ++
    wU64 PortfolioHeader.capitalOff.toNat 10)
def inflowMintData : ByteArray := wSparse 82 [(44, 6), (45, 1)]

def inflowDexAAcct : ChainAcct := ⟨inflowDexA, inflowPid, 1, inflowDexAData, false⟩
def inflowVaultAAcct : ChainAcct := ⟨inflowVaultA, splTokenProgId, 1, inflowVaultAData, false⟩
def inflowDexBAcct : ChainAcct := ⟨inflowDexB, inflowPid, 1, inflowDexBData, false⟩
def inflowVaultBAcct : ChainAcct := ⟨inflowVaultB, splTokenProgId, 1, inflowVaultBData, false⟩
def inflowPflBAcct : ChainAcct := ⟨inflowPflB, inflowPid, 1, inflowPflBData, false⟩
def inflowMintAcct : ChainAcct := ⟨inflowMint, splTokenProgId, 1, inflowMintData, false⟩

private def inflowAccts (k : Pubkey) : Option ChainAcct :=
  if k = inflowDexA then some inflowDexAAcct
  else if k = inflowVaultA then some inflowVaultAAcct
  else if k = inflowDexB then some inflowDexBAcct
  else if k = inflowVaultB then some inflowVaultBAcct
  else if k = inflowPflB then some inflowPflBAcct
  else if k = inflowMint then some inflowMintAcct
  else none

private theorem inflowAccts_cases {k : Pubkey} {a : ChainAcct} (h : inflowAccts k = some a) :
    (k = inflowDexA ∧ a = inflowDexAAcct) ∨ (k = inflowVaultA ∧ a = inflowVaultAAcct) ∨
    (k = inflowDexB ∧ a = inflowDexBAcct) ∨ (k = inflowVaultB ∧ a = inflowVaultBAcct) ∨
    (k = inflowPflB ∧ a = inflowPflBAcct) ∨ (k = inflowMint ∧ a = inflowMintAcct) := by
  unfold inflowAccts at h
  split at h
  · exact Or.inl ⟨‹_›, (Option.some.inj h).symm⟩
  split at h
  · exact Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩)
  split at h
  · exact Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩)))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩))))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, (Option.some.inj h).symm⟩))))
  cases h

/-- Multi-DEX concrete `AccountDb` with protected DEX A (vault `inflowVaultA`, balance `0`) and
    foreign DEX B (vault `inflowVaultB`, balance `10`, portfolio `inflowPflB` with capital `10`). -/
def inflowDb : AccountDb where
  slot := 1
  accts := inflowAccts
  keysConsistent := fun _ _ h => by
    rcases inflowAccts_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals rfl

def inflowMetas : List TxAccMeta :=
  withdrawMetas inflowDexB inflowPflB inflowOwnB inflowVaultA inflowMint inflowVaultB splTokenProgId

theorem inflowDexA_ok :
    inflowDexAData.size = Dex.size.toNat ∧ (Dex.readBytes inflowDexAData).magic = MAGIC_DEX ∧
    (Dex.readBytes inflowDexAData).quoteMint = inflowMint ∧ (Dex.readBytes inflowDexAData).vaultPda = inflowVaultA ∧
    (Dex.readBytes inflowDexAData).vaultBalance = 0 ∧ (Dex.readBytes inflowDexAData).totalCapital = 0 ∧
    DexBucketsConserved (dexOf inflowDexAAcct) := by
  unfold DexBucketsConserved dexOf
  dsimp only [inflowDexAAcct]
  decide +kernel

theorem inflowVaultA_ok :
    inflowVaultAAcct.isInitSplTokenV1 ∧ inflowVaultAAcct.splAmount = 0 ∧ inflowVaultAAcct.splAmount.toNat = 0 ∧
    byteArrayReadPubkey inflowVaultAData 0 = inflowMint ∧ byteArrayReadU32 inflowVaultAData 109 = 0 := by
  unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState ChainAcct.splAmount
  dsimp only [inflowVaultAAcct]
  decide +kernel

theorem inflowDexB_ok :
    inflowDexBAcct.data.size = Dex.size.toNat ∧ (Dex.readBytes inflowDexBAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes inflowDexBAcct.data).quoteMint = inflowMint ∧
    (Dex.readBytes inflowDexBAcct.data).vaultPda = inflowVaultB ∧
    (Dex.readBytes inflowDexBAcct.data).vaultBump = 255 ∧ (Dex.readBytes inflowDexBAcct.data).decimals = 6 ∧
    (Dex.readBytes inflowDexBAcct.data).totalCapital = 10 ∧
    (Dex.readBytes inflowDexBAcct.data).vaultBalance = 10 := by
  dsimp only [inflowDexBAcct]
  decide +kernel

theorem inflowVaultB_ok :
    inflowVaultBAcct.isInitSplTokenV1 ∧ byteArrayReadPubkey inflowVaultBData 0 = inflowMint ∧
    byteArrayReadPubkey inflowVaultBData 32 = inflowVaultB ∧ byteArrayReadU32 inflowVaultBData 109 = 0 ∧
    byteArrayReadU32 inflowVaultBData 72 = 0 ∧ inflowVaultBAcct.splAmount = 10 ∧
    inflowVaultBAcct.splAmount.toNat = 10 := by
  unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState ChainAcct.splAmount
  dsimp only [inflowVaultBAcct]
  decide +kernel

theorem inflowPflB_ok :
    inflowPflBAcct.data.size = portfolioLayout.totalSize.toNat ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).dex = inflowDexB ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).owner = inflowOwnB ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).capital = 10 ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes inflowPflBAcct.data).totalIm = 0 ∧
    (List.range 8).all (fun n => (portfolioLayout.readSlotBytes inflowPflBAcct.data n).active == 0) = true := by
  dsimp only [inflowPflBAcct]
  decide +kernel

theorem inflowMint_ok :
    inflowMintData.size = 82 ∧ byteArrayRead inflowMintData 44 = 6 ∧ byteArrayRead inflowMintData 45 = 1 := by
  decide +kernel

theorem inflowDb_dexA : inflowDb.accts inflowDexA = some inflowDexAAcct := by
  simp only [inflowDb, inflowAccts, ↓reduceIte]
theorem inflowDb_vaultA : inflowDb.accts inflowVaultA = some inflowVaultAAcct := by
  simp only [inflowDb, inflowAccts, show inflowVaultA ≠ inflowDexA by decide, ↓reduceIte]
theorem inflowDb_dexB : inflowDb.accts inflowDexB = some inflowDexBAcct := by
  simp only [inflowDb, inflowAccts, show inflowDexB ≠ inflowDexA by decide,
    show inflowDexB ≠ inflowVaultA by decide, ↓reduceIte]
theorem inflowDb_vaultB : inflowDb.accts inflowVaultB = some inflowVaultBAcct := by
  simp only [inflowDb, inflowAccts, show inflowVaultB ≠ inflowDexA by decide,
    show inflowVaultB ≠ inflowVaultA by decide, show inflowVaultB ≠ inflowDexB by decide, ↓reduceIte]
theorem inflowDb_pflB : inflowDb.accts inflowPflB = some inflowPflBAcct := by
  simp only [inflowDb, inflowAccts, show inflowPflB ≠ inflowDexA by decide,
    show inflowPflB ≠ inflowVaultA by decide, show inflowPflB ≠ inflowDexB by decide,
    show inflowPflB ≠ inflowVaultB by decide, ↓reduceIte]
theorem inflowDb_mint : inflowDb.accts inflowMint = some inflowMintAcct := by
  simp only [inflowDb, inflowAccts, show inflowMint ≠ inflowDexA by decide,
    show inflowMint ≠ inflowVaultA by decide, show inflowMint ≠ inflowDexB by decide,
    show inflowMint ≠ inflowVaultB by decide, show inflowMint ≠ inflowPflB by decide, ↓reduceIte]

theorem inflowDb_cdb : ChainDataBounded inflowDb := fun _ _ ha => by
  rcases inflowAccts_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Nat.le_trans (Nat.le_of_eq inflowDexA_ok.1) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq inflowVaultA_ok.1.2.1) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq inflowDexB_ok.1) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq inflowVaultB_ok.1.2.1) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq inflowPflB_ok.1) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq inflowMint_ok.1) (by decide)

theorem inflow_abs_tierA :
    let w₀ := abstractOf inflowPid inflowDb
    AbsRel inflowPid inflowDb w₀ ∧ TierAInv inflowDexA inflowMint inflowVaultA w₀ := by
  have hR := absRel_abstractOf inflowPid inflowDb
  refine ⟨hR, ⟨dexOf inflowDexAAcct, 0, ?_, inflowDexA_ok.2.2.2.2.2.2, ?_,
    by rw [show (dexOf inflowDexAAcct).vaultBalance = 0 from inflowDexA_ok.2.2.2.2.1]
       decide,
    inflowDexA_ok.2.2.1, inflowDexA_ok.2.2.2.1,
    AbstractCore21CapHelpers.pflCap_empty ?_ inflowDexA_ok.2.2.2.2.2.1⟩, ?_⟩
  · exact (hR.dexRel inflowDexA (dexOf inflowDexAAcct)).mpr
      ⟨inflowDexAAcct, inflowDb_dexA, ⟨rfl, inflowDexA_ok.1, inflowDexA_ok.2.1⟩, rfl⟩
  · rw [show (dexOf inflowDexAAcct).vaultPda = inflowVaultA from inflowDexA_ok.2.2.2.1]
    exact (hR.splRel inflowVaultA 0).mpr ⟨inflowVaultAAcct, inflowDb_vaultA,
      inflowVaultA_ok.1, inflowVaultA_ok.2.2.1⟩
  · intro k p hP hPD
    obtain ⟨aP, haP, hIsP, hHdrP, _⟩ := (hR.pflRel k p).mp hP
    rcases inflowAccts_cases haP with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (inflowDexA_ok.1.symm.trans hIsP.2.1) (by decide)
    · exact absurd (inflowVaultA_ok.1.2.1.symm.trans hIsP.2.1) (by decide)
    · exact absurd (inflowDexB_ok.1.symm.trans hIsP.2.1) (by decide)
    · exact absurd (inflowVaultB_ok.1.2.1.symm.trans hIsP.2.1) (by decide)
    · exact (by decide : inflowDexB ≠ inflowDexA)
        (inflowPflB_ok.2.2.1.symm.trans ((congrArg PortfolioHeader.dex hHdrP).trans hPD))
    · exact absurd (inflowMint_ok.1.symm.trans hIsP.2.1) (by decide)
  · intro k m hM _
    obtain ⟨aM, haM, hIsM, _⟩ := (hR.mktRel k m).mp hM
    rcases inflowAccts_cases haM with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (inflowDexA_ok.1.symm.trans hIsM.2.1) (by decide)
    · exact absurd (inflowVaultA_ok.1.2.1.symm.trans hIsM.2.1) (by decide)
    · exact absurd (inflowDexB_ok.1.symm.trans hIsM.2.1) (by decide)
    · exact absurd (inflowVaultB_ok.1.2.1.symm.trans hIsM.2.1) (by decide)
    · exact absurd (inflowPflB_ok.1.symm.trans hIsM.2.1) (by decide)
    · exact absurd (inflowMint_ok.1.symm.trans hIsM.2.1) (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21ForeignInflowData."

end Percolator.Verify.AbstractCore21ForeignInflowData
