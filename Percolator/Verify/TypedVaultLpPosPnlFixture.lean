import Percolator.Verify.TypedVaultLpWitnessFixture
import Percolator.Verify.TypedVaultLpFlatCpiBridge
import LeanSVM.Verify.Hygiene

/-!
Concrete positive-PnL flat-leg portfolio fixture (`active = 1`, `side = SIDE_FLAT`,
`posPnl = 200000 > 0`) shared by `TypedVaultLpPosPnlCore` and `TypedVaultLpPosPnlWitness`
(Issue #150).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpPosPnlFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpFlatCpiBridge

/-- 976-byte open `PortfolioHeader` (`capital = 1000000`, `totalIm = 0`) with an active flat leg
carrying `posPnl = 200000 > 0` (`totCap = 1000000`, `navDep = 1200000`). -/
def samplePflDataPosPnl : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wZeros 32 ++
    wWord 1 ++ wWord 1 ++ wZeros 32 ++ wWord 0 ++ wWord 0 ++ wWord 200000 ++ wZeros 32 ++ wZeros 728

def sampleLpPflPosPnlAcct : ChainAcct :=
  wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 samplePflDataPosPnl

def samplePosPnlAccts : List ChainAcct :=
  [sampleLpPflPosPnlAcct, sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
    sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
    sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct, samplePayerAcct]

def sampleDbPosPnl : AccountDb where
  slot := 10
  accts := fun k => samplePosPnlAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def wdrPosPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPosPvSigners : List Pubkey := [sampleUser2Key]
def wdrPosPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000

def wdrPosCoreDb : AccountDb := { sampleDbPosPnl with slot := 0 }
def wdrPosCoreMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩]
def wdrPosCoreSigners : List Pubkey := [sampleVaultAuthPda]
def wdrPosCoreIx : ByteArray := ByteArray.mk #[IxOp.withdrawCollateral] ++ wWord 200000

abbrev wdrPosFlatPre : SvmState :=
  flatCalleeState wdrPosCoreDb wdrPosCoreMetas wdrPosCoreSigners wdrPosCoreIx sampleVaultLpConfig.w.progId
abbrev wdrPosSpecs : List SerializedAccSpec := txAccSpecs wdrPosCoreDb wdrPosCoreMetas wdrPosCoreSigners
abbrev wdrPosSlot (i : Nat) : AccountView := accPtr ACC_MEM_LO wdrPosSpecs i

private theorem samplePosPnlAccts_stride_all :
    samplePosPnlAccts.all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

theorem sampleDbPosPnl_stride_bound (k : Pubkey) :
    (sampleDbPosPnl.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbPosPnl
  dsimp only
  cases h : samplePosPnlAccts.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true (List.all_eq_true.mp samplePosPnlAccts_stride_all a (List.mem_of_find?_eq_some h))

private theorem memEqRangeBool_self (m : UInt64 → UInt8) (base : UInt64) :
    ∀ k, memEqRangeBool m m base k = true
  | 0 => rfl
  | k + 1 => by
    simp only [memEqRangeBool, beq_self_eq_true, Bool.true_and]
    exact memEqRangeBool_self m (base + 1) k

theorem cpiDirectDiffValid_self {m : UInt64 → UInt8} {progId : List UInt8}
    {slots : List (UInt64 × Bool)}
    (hLen : ∀ p ∈ slots, (memReadU64 m (p.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiDirectDiffValid m m progId slots = true := by
  unfold cpiDirectDiffValid
  apply List.all_eq_true.mpr
  intro p hp
  have hLe : memReadU64 m (p.1 + 80) ≤ memReadU64 m (p.1 + 80) + MAX_PERMITTED_DATA_INCREASE := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (hLen p hp)]
    omega
  cases p.2
  · simp [memEqRangeBool_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ge_iff_le, UInt64.le_refl,
      decide_true, beq_self_eq_true, memEqRangeBool_self, Bool.and_self, hLe]
    cases (memReadBytes m (p.1 + 40) 32 == progId)
    · rfl
    · rfl

#print axioms sampleDbPosPnl_stride_bound
#print axioms cpiDirectDiffValid_self

end Percolator.Verify.TypedVaultLpPosPnlFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpPosPnlFixture."
