/-
  Percolator.Verify.AbstractComp6VaultTakeoverCpi
  CPI-backed `PercolatorVault` Op 4 as a compiled step of the 6-program trace (Issue #176, foreign DEX only).

  `CompiledVaultTakeoverCpiStep.takeover` is the compiled `PercolatorVault` Op 4 handler
  (`handleVaultTakeoverLiquidate`) on `serializeLinkedCoreTx` under the clock-carrying linked Core handler
  `AbstractLinkedCoreClock.linkedCoreClock coreProgId c`. Its PDA-signed CPI into Core Op 12 (`Liquidate`,
  nine accounts plus the trailing markets) and, when a keeper fee was realized, its PDA-signed 7-account CPI
  into Core Op 6 (`DepositCollateral`) both run the real `Core.dispatch` with the Clock of the pre-state `c`.
  `compiled_vaultTakeoverCpi_refines` refines it to a chain of one or two exact Core 21-op steps
  (`CoreChain`), and `compiled_vaultTakeoverCpi_shares` shows the share projection is unchanged.

  Scope. Every premise of the constructor other than the handler run is a static fact or a fact about the
  pre-state `c`. None is about an intermediate chain or the post-state, and none is derived from the run:
  `WritablePresent` (writable keys are present accounts), `SizesOk` (no account above the runtime's maximal
  data length), the Core program key at account 11, initialized SPL vaults for the liquidated DEX at account
  2 and for the protected DEX `dexKey`, `DexVaultPdaOwned` for the protected DEX, its vault PDA not being the
  vault authority at account 10, the liquidated DEX's vault PDA being account 7, and the account at slot 0
  being a `PercolatorVault` record. `ForeignVaultDistinct` restricts the step to a liquidated DEX other than
  the protected DEX `dexKey`: a takeover on the protected DEX itself is not covered.
-/
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractVaultLinkedTakeover
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultTakeoverCpi

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractInsLinkedDeposit Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractComp6CpiTrace Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedTakeoverMid Percolator.Verify.AbstractVaultLinkedTakeoverLiq
open Percolator.Verify.AbstractVaultLinkedTakeover

/-- Two consecutive `CoreOrId` transitions: a transaction with up to two Core CPIs. -/
def CoreChain (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  ∃ wMid, CoreOrId dexKey w wMid ∧ CoreOrId dexKey wMid w'

theorem coreChain_of_coreOrId {dexKey : Pubkey} {w w' : AbstractWorld} (h : CoreOrId dexKey w w') :
    CoreChain dexKey w w' := ⟨w', h, Or.inr rfl⟩

theorem coreChain_tierA {dexKey qMint vPda : Pubkey} (w w' : AbstractWorld)
    (hI : TierAInv dexKey qMint vPda w) (h : CoreChain dexKey w w') : TierAInv dexKey qMint vPda w' :=
  let ⟨wMid, h1, h2⟩ := h
  coreOrId_tierA wMid w' (coreOrId_tierA w wMid hI h1) h2

/-- Compiled CPI-backed `PercolatorVault` takeover over `AccountDb`, run under the clock-carrying linked
    Core handler of the pre-state `c`, for a liquidated DEX other than the protected DEX `dexKey`. -/
inductive CompiledVaultTakeoverCpiStep (coreProgId vaultProgId dexKey : Pubkey) :
    AccountDb → AccountDb → Prop where
  | takeover {c metas signers ix post} (hNeCore : vaultProgId ≠ coreProgId)
      (hNeSpl : vaultProgId ≠ splTokenProgId) (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hB : AgaveTxBounds c metas signers ix) (hPres : WritablePresent c metas) (hMax : SizesOk c metas)
      (hCore11 : metaKeyOrZero metas 11 = coreProgId) (hVSpl : SingleDexHasVaultSpl coreProgId c dexKey)
      (hV0 : SingleDexHasVaultSpl coreProgId c (metaKeyOrZero metas 2))
      (hDisj : ForeignVaultDistinct coreProgId dexKey c (metaKeyOrZero metas 2))
      (hOwnA : DexVaultPdaOwned coreProgId c dexKey)
      (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct coreProgId dA →
        (dexOf dA).vaultPda ≠ metaKeyOrZero metas 10)
      (hVaultKey : ∀ a, c.accts (metaKeyOrZero metas 2) = some a → IsDexAcct coreProgId a →
        (dexOf a).vaultPda = metaKeyOrZero metas 7)
      (hVaultRec : ∀ a, c.accts (metaKeyOrZero metas 0) = some a →
        a.owner = vaultProgId ∧ a.data.size = PvOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVAULT)
      (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO (serializeLinkedCoreTx coreProgId c metas signers ix
        vaultProgId (linkedCoreClock coreProgId c)) = .ok () post) :
      CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey c (commitTx c metas signers post)

/-- Layer-1 forward simulation: a linked `PercolatorVault` takeover is one exact Core 21-op step (Core
    Op 12), followed by a second one (Core Op 6) when the keeper fee is swept. -/
theorem compiled_vaultTakeoverCpi_refines (coreProgId vaultProgId dexKey : Pubkey) :
    RefinesStep (AbsRel coreProgId) (CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey)
      (CoreChain dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | takeover hNeCore hNeSpl hNe22 hB hPres hMax hCore11 hVSpl hV0 hDisj hOwnA hNoSig hVaultKey hVaultRec hRun =>
    obtain ⟨wMid, w', hR', h1, h2, _⟩ := vault_takeover_linked_core_refines hR hB hPres hMax hNeCore hNeSpl
      hNe22 hCore11 hVSpl hV0 hDisj hOwnA hNoSig hVaultKey hVaultRec hRun
    exact ⟨w', hR', wMid, Or.inl h1, h2.elim Or.inr Or.inl⟩

/-- The share projection is unchanged across a linked takeover. -/
theorem compiled_vaultTakeoverCpi_shares {coreProgId vaultProgId dexKey : Pubkey} {track : List Pubkey}
    (hSep : CoreSep coreProgId track) {c c' : AccountDb} {w : AbstractWorld} (hR : AbsRel coreProgId c w)
    (hStep : CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey c c') :
    sharesOf track c' = sharesOf track c := by
  cases hStep with
  | takeover hNeCore hNeSpl hNe22 hB hPres hMax hCore11 hVSpl hV0 hDisj hOwnA hNoSig hVaultKey hVaultRec hRun =>
    obtain ⟨_, _, _, _, _, hSh⟩ := vault_takeover_linked_core_refines hR hB hPres hMax hNeCore hNeSpl
      hNe22 hCore11 hVSpl hV0 hDisj hOwnA hNoSig hVaultKey hVaultRec hRun
    exact hSh track hSep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultTakeoverCpi."
end Percolator.Verify.AbstractComp6VaultTakeoverCpi
