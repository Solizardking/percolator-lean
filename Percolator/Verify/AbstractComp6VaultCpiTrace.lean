/-
  Percolator.Verify.AbstractComp6VaultCpiTrace
  CPI-backed `PercolatorVault` Op 2 in the compiled 6-program trace (Issue #176).

  `CompiledVaultCpiStep.deposit` is the compiled `PercolatorVault` Op 2 handler (`handleDepositVault`) on
  `serializeLinkedCoreTx` under the linked Core handler: its 7-account CPI into Core Op 6
  (`DepositCollateral`) runs the real `Core.dispatch` and the nested SPL `TransferChecked`.
  `compiled_vaultCpi_refines` refines it to the exact Core `AbstractCore21Step` (the top-level collateral
  deposit), with no premise on the post-state beyond the foreign-vault frame every Core step of the 21-op
  relation carries. `compiled_6prog_vaultCpi_tierA_trace` extends the 6-program Tier-A trace of
  `AbstractComp6CpiTrace` with it.

  `Compiled6VaultCpiStep` also carries the linked `PercolatorVault` Op 3 withdrawal
  (`AbstractComp6VaultWithdrawCpi`), the linked `PercolatorVault` Op 4 takeover
  (`AbstractComp6VaultTakeoverCpi`, for a liquidated DEX other than `dexKey`) and the linked `OracleAdapter`
  Op 1 crank (`AbstractComp6OracleCpiTrace`), all run under the clock-carrying linked Core handler
  `linkedCoreClock`. A takeover makes up to two Core CPIs, so the combined relation refines `CoreChain`, two
  consecutive `CoreOrId` transitions.

  Scope. This trace is over the Core `AbstractWorld` only. The paired `CompWorld` trace that also carries
  `ShareSafe` across these steps is `AbstractComp6VaultCpiShares.compiled_6prog_vaultCpi_rg_trace`.
  A `PercolatorVault` Op 4 takeover on the protected DEX `dexKey` itself is not a step of this relation.
-/
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractVaultLinkedDeposit
import Percolator.Verify.AbstractComp6VaultWithdrawCpi
import Percolator.Verify.AbstractComp6OracleCpiTrace
import Percolator.Verify.AbstractComp6VaultTakeoverCpi
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultCpiTrace

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractComp6CpiTrace Percolator.Verify.AbstractVaultLinkedDeposit
open Percolator.Verify.AbstractComp6VaultWithdrawCpi Percolator.Verify.AbstractComp6OracleCpiTrace
open Percolator.Verify.AbstractComp6VaultTakeoverCpi

/-- Compiled CPI-backed `PercolatorVault` steps over `AccountDb`, run under the linked Core handler. -/
inductive CompiledVaultCpiStep (coreProgId vaultProgId dexKey : Pubkey) : AccountDb → AccountDb → Prop where
  | deposit {c metas signers ix post} (hNeCore : vaultProgId ≠ coreProgId)
      (hNeSpl : vaultProgId ≠ splTokenProgId) (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hB : AgaveTxBounds c metas signers ix) (hCore9 : metaKeyOrZero metas 9 = coreProgId)
      (hV : SingleDexHasVaultSpl coreProgId c (metaKeyOrZero metas 4))
      (hRun : PercolatorVault.handleDepositVault ACC_MEM_LO
        (serializeLinkedCoreTx coreProgId c metas signers ix vaultProgId (linkedCore coreProgId)) = .ok () post)
      (hCF : ConcreteForeignVaultFrame coreProgId dexKey c (commitTx c metas signers post)) :
      CompiledVaultCpiStep coreProgId vaultProgId dexKey c (commitTx c metas signers post)

/-- Layer-1 forward simulation: a linked `PercolatorVault` deposit is an exact Core 21-op step (Core Op 6). -/
theorem compiled_vaultCpi_refines (coreProgId vaultProgId dexKey : Pubkey) :
    RefinesStep (AbsRel coreProgId) (CompiledVaultCpiStep coreProgId vaultProgId dexKey)
      (AbstractCore21Step dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | deposit hNeCore hNeSpl hNe22 hB hCore9 hV hRun hCF =>
    obtain ⟨w', hR', hCore⟩ := vault_deposit_linked_core_refines hR hB hNeCore hNeSpl hNe22 hCore9 hV hRun
    exact ⟨w', hR', .core14 (.core9 (.core hCore)) (foreignVaultIsolated_of_concrete hR hR' hCF)⟩

/-- The 6-program compiled step relation with the linked `InsuranceModule` Ops 1/2 of both pool programs,
    the linked `PercolatorVault` Ops 2, 3 and 4 (Op 4 for a liquidated DEX other than `dexKey`) and the
    linked `OracleAdapter` Op 1. -/
inductive Compiled6VaultCpiStep (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey : Pubkey) (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | base {c c' : AccountDb} :
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c' →
      Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultCpi {c c' : AccountDb} : CompiledVaultCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultWithdrawCpi {c c' : AccountDb} : CompiledVaultWithdrawCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | oracleCpi {c c' : AccountDb} : CompiledOracleCpiStep coreProgId adpProgId dexKey c c' →
      Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultTakeoverCpi {c c' : AccountDb} : CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'

theorem compiled_6prog_vaultCpi_refines (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId)
      (Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi)
      (CoreChain dexKey) := by
  rintro c c' w hR (hBase | hVault | hWd | hOrc | hTk)
  · exact let ⟨w', hR', hA⟩ := compiled_6prog_cpi_refines coreProgId insProgId bufProgId vaultProgId adpProgId
            matcherProgId dexKey hCpi c c' w hR hBase
          ⟨w', hR', coreChain_of_coreOrId hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_vaultCpi_refines coreProgId vaultProgId dexKey c c' w hR hVault
          ⟨w', hR', coreChain_of_coreOrId (Or.inl hA)⟩
  · exact let ⟨w', hR', hA⟩ := compiled_vaultWithdrawCpi_refines coreProgId vaultProgId dexKey c c' w hR hWd
          ⟨w', hR', coreChain_of_coreOrId hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_oracleCpi_refines coreProgId adpProgId dexKey c c' w hR hOrc
          ⟨w', hR', coreChain_of_coreOrId (Or.inl hA)⟩
  · exact compiled_vaultTakeoverCpi_refines coreProgId vaultProgId dexKey c c' w hR hTk

/-- **6-Program Tier-A Trace with CPI-backed `InsuranceModule`, `PercolatorVault` and `OracleAdapter` Steps**:
    arbitrary interleaved compiled histories of all 21 Core opcodes, the companion queue / init / exit-queue
    ops, linked `InsuranceModule` Ops 1/2 of both pool programs (CPIs into Core Ops 8 / 24 / 9 / 25), linked
    `PercolatorVault` Op 2 (CPI into Core Op 6), linked `PercolatorVault` Op 3 (CPI into Core Op 7), linked
    `PercolatorVault` Op 4 on a DEX other than `dexKey` (CPIs into Core Ops 12 and 6) and linked
    `OracleAdapter` Op 1 (CPI into Core Op 4) preserve Core's `TierAInv`, from `AbsRel` and `TierAInv` of the
    initial state alone. -/
theorem compiled_6prog_vaultCpi_tierA_trace (coreProgId insProgId bufProgId vaultProgId adpProgId
    matcherProgId dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb}
    {w₀ : AbstractWorld} (hR₀ : AbsRel coreProgId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace
      (Compiled6VaultCpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi)
      c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ ∧
      (∀ k m, wₙ.markets k = some m → m.dex = dexKey → m.status = STATUS_RESOLVED →
        m.resolvedNum.toNat ≤ m.resolvedDen.toNat) := by
  obtain ⟨wₙ, hRₙ, hIₙ⟩ := sim_lifts_inv (compiled_6prog_vaultCpi_refines coreProgId insProgId bufProgId
    vaultProgId adpProgId matcherProgId dexKey hCpi) coreChain_tierA hR₀ hI₀ hTr
  exact ⟨wₙ, hRₙ, hIₙ, fun k m hm hMD hRes => (hIₙ.mktGlobal k m hm hMD).2.2.2.2.2 hRes⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultCpiTrace."
end Percolator.Verify.AbstractComp6VaultCpiTrace
