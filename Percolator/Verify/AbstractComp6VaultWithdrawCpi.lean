/-
  Percolator.Verify.AbstractComp6VaultWithdrawCpi
  CPI-backed `PercolatorVault` Op 3 as a compiled step of the 6-program trace (Issue #176).

  `CompiledVaultWithdrawCpiStep.withdraw` is the compiled `PercolatorVault` Op 3 handler
  (`handleWithdrawVault`) on `serializeLinkedCoreTx` under the clock-carrying linked Core handler
  `AbstractLinkedCoreClock.linkedCoreClock coreProgId c`: its PDA-signed CPI into Core Op 7 (seven accounts
  plus the trailing markets)
  (`WithdrawCollateral`) runs the real `Core.dispatch` with the Clock of the pre-state `c` and the nested
  SPL `TransferChecked`. `compiled_vaultWithdrawCpi_refines` refines it to the exact Core 21-op step, or to
  the identity on the Core world for a zero-payout burn.

  Scope. The step covers every successful run: any burn size, including a full burn that closes the receipt
  and moves lamports before the CPI, and any number of trailing market accounts. Its premises are static key
  facts, `AgaveTxBounds`, the Core program key at account 10, a classic-SPL DEX vault for the DEX at account
  4, the handler run and the foreign-vault frame.
-/
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultWithdrawCpi

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractComp6CpiTrace Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny

/-- Compiled CPI-backed `PercolatorVault` withdrawal over `AccountDb`, run under the clock-carrying linked
    Core handler of the pre-state `c`. -/
inductive CompiledVaultWithdrawCpiStep (coreProgId vaultProgId dexKey : Pubkey) :
    AccountDb → AccountDb → Prop where
  | withdraw {c metas signers ix post} (hNeCore : vaultProgId ≠ coreProgId)
      (hNeSpl : vaultProgId ≠ splTokenProgId) (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hB : AgaveTxBounds c metas signers ix)
      (hCore10 : metaKeyOrZero metas 10 = coreProgId)
      (hV : SingleDexHasVaultSpl coreProgId c (metaKeyOrZero metas 4))
      (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO (serializeLinkedCoreTx coreProgId c metas signers
        ix vaultProgId (linkedCoreClock coreProgId c)) = .ok () post)
      (hCF : ConcreteForeignVaultFrame coreProgId dexKey c (commitTx c metas signers post)) :
      CompiledVaultWithdrawCpiStep coreProgId vaultProgId dexKey c (commitTx c metas signers post)

/-- Layer-1 forward simulation: a linked `PercolatorVault` withdrawal is an exact Core 21-op step (Core
    Op 7), or the identity on the Core world when the payout is zero. -/
theorem compiled_vaultWithdrawCpi_refines (coreProgId vaultProgId dexKey : Pubkey) :
    RefinesStep (AbsRel coreProgId) (CompiledVaultWithdrawCpiStep coreProgId vaultProgId dexKey)
      (CoreOrId dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | withdraw hNeCore hNeSpl hNe22 hB hCore10 hV hRun hCF =>
    obtain ⟨w', hR', hCore | hId⟩ :=
      vault_withdraw_linked_core_refines_trail hR hB hNeCore hNeSpl hNe22 hCore10 hV hRun
    · exact ⟨w', hR', Or.inl (.core14 (.core9 (.core hCore)) (foreignVaultIsolated_of_concrete hR hR' hCF))⟩
    · exact ⟨w', hR', Or.inr hId⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultWithdrawCpi."
end Percolator.Verify.AbstractComp6VaultWithdrawCpi
