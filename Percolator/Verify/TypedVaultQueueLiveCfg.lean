import Percolator.Verify.TypedVaultQueueStory
import Percolator.Verify.TypedVaultQueueNiFixture
import LeanSVM.Verify.Hygiene

/-!
Concrete `TypedWorld` and `VaultLpConfig` matching `TypedVaultQueueNiFixture` (Issue #152).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveCfg

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultQueueNiFixture

private def vPdaVault : Pubkey :=
  ⟨11703486192864892242, 8509357049681600472, 3493541733018856545, 17410152851765046804⟩

private def vPdaSeeds : List UInt8 := pda3SeedsBytes TAG_DEX_VAULT vDexKey 255

private theorem vPdaVault_valid :
    pdaDerive vPdaSeeds (pubkeyToBytes vPercProg) = pubkeyToBytes vPdaVault ∧
    ConcreteIsOffCurvePda vPdaVault :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

/-- Concrete `TypedWorld` matching `TypedVaultQueueNiFixture`'s `vPercProg` and `vDexKey`. -/
def vTypedWorld : TypedWorld where
  progId := vPercProg
  dexKey := vDexKey
  vaultKey := vPdaVault
  vaultBump := 255
  allowedSigners := fun k => k ≠ vPdaVault
  allowedInboundPdas := fun k => k ≠ vPdaVault
  hVaultOff := vPdaVault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := vPdaVault_valid.1
  vaultSeedDomain := fun seeds => seeds = vPdaSeeds
  hVaultInDomain := rfl
  hVaultUnique := by
    rintro _ rfl _
    rfl
  hProgNe2022 := by decide +kernel

/-- Concrete `VaultLpConfig` for the warm serialized fixture `vChain0`. -/
def vVaultLpCfg : VaultLpConfig where
  w := vTypedWorld
  vaultProgId := vVaultProg
  vaultKey := vVaultKey
  vaultAuthPda := vVaultAuth
  lpPflKey := vPflKey
  allowedMatcherProg := ⟨0x4d415443, 0, 0, 0⟩
  hProgNeSpl := by decide +kernel
  hVaultNeCore := by decide +kernel
  hVaultNeSpl := by decide +kernel
  hVaultNe2022 := by decide +kernel
  hMatcherNeSpl := by decide +kernel
  hMatcherNeSys := by decide +kernel

end Percolator.Verify.TypedVaultQueueLiveCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveCfg."
