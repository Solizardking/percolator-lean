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

def vPdaVault : Pubkey :=
  ⟨11703486192864892242, 8509357049681600472, 3493541733018856545, 17410152851765046804⟩

private def vPdaSeeds : List UInt8 := pda3SeedsBytes TAG_DEX_VAULT vDexKey 255

private theorem vPdaVault_valid :
    pdaDerive vPdaSeeds (pubkeyToBytes vPercProg) = pubkeyToBytes vPdaVault ∧
    ConcreteIsOffCurvePda vPdaVault :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

/-- Genuine canonical off-curve vault authority PDA (`bump = 254`) for `vVaultKey` under `vVaultProg`. -/
def wVaultAuthPda : Pubkey :=
  ⟨13172416110784217661, 17147057411228562355, 16368728175085738031, 4405839489221343403⟩

theorem wVaultAuthPda_valid :
    wVaultAuthPda = createProgramAddress
      ([u64Byte PercolatorVault.TAG_PV_AUTH.toUInt64 0, u64Byte PercolatorVault.TAG_PV_AUTH.toUInt64 1,
        u64Byte PercolatorVault.TAG_PV_AUTH.toUInt64 2, u64Byte PercolatorVault.TAG_PV_AUTH.toUInt64 3] ++
        pubkeyToBytes vVaultKey ++ [254]) vVaultProg ∧
    ed25519IsOffCurve wVaultAuthPda = true := by
  decide +kernel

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

/-- Concrete `VaultLpConfig` for the warm serialized fixture `wChain0`. -/
def vVaultLpCfg : VaultLpConfig where
  w := vTypedWorld
  vaultProgId := vVaultProg
  vaultKey := vVaultKey
  vaultAuthPda := wVaultAuthPda
  lpPflKey := vPflKey
  allowedMatcherProg := ⟨0x4d415443, 0, 0, 0⟩
  hProgNeSpl := by decide +kernel
  hVaultNeCore := by decide +kernel
  hVaultNeSpl := by decide +kernel
  hVaultNe2022 := by decide +kernel
  hMatcherNeSpl := by decide +kernel
  hMatcherNeSys := by decide +kernel

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {sg : List Pubkey} {sRev : List Pubkey} {ms : List TxAccMeta}
    (hEq : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allMetas sg sRev ms = txAccSpecsAux c2 allMetas sg sRev ms := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m (List.Mem.head _)]
    rw [hm, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} {rel : Nat}
    {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hEq : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) :
    readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p rest ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hEq p (List.Mem.head _)]
    rw [hp, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

theorem serializeTx_congr_eq {c1 c2 : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hSl : c1.slot = c2.slot) (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hRt : c1.rent = c2.rent)
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeTx c1 metas sg ix progId = serializeTx c2 metas sg ix progId ∧
    (AgaveTxBounds c1 metas sg ix → AgaveTxBounds c2 metas sg ix) := by
  have hSp : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg := txAccSpecsAux_congr hEq
  have hMem : serializeMem c1 metas sg ix progId = serializeMem c2 metas sg ix progId := by
    funext addr
    unfold serializeMem
    rw [hSp]
    split
    · rfl
    · dsimp only
      split
      · rfl
      · split
        · exact readAccsMem_congr (fun p hp => hEq p.1 (List.of_mem_zip hp).1)
        · rfl
  refine ⟨?_, fun hB => ⟨hB.1, fun m hm => ?_, hSp ▸ hB.2.2⟩⟩
  · unfold serializeTx
    rw [hMem, hSp, hSl, hTs, hEs, hEp, hLs, hRt]
  · have h1 := hB.2.1 m hm
    unfold Chain.acctOrEmpty at h1 ⊢
    rw [← hEq m hm]
    exact h1

end Percolator.Verify.TypedVaultQueueLiveCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveCfg."
