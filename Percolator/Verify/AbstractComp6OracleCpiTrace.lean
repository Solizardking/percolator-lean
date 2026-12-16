/-
  Percolator.Verify.AbstractComp6OracleCpiTrace
  CPI-backed `OracleAdapter` Op 1 as a compiled step of the 6-program trace (Issue #176).

  `CompiledOracleCpiStep.crank` is the compiled `OracleAdapter` Op 1 handler (`handleCrank`) on
  `serializeLinkedCoreTx` under the clock-carrying linked Core handler
  `AbstractLinkedCoreClock.linkedCoreClock coreProgId c`: its 2-account PDA-signed CPI into Core Op 4
  (`UpdateOracle`) runs the real `Core.dispatch` with the Clock of the chain state `c` the transaction was
  serialized from, so the Core rate limit `curSlot > lastOracleSlot` is checked against the caller's slot.
  `compiled_oracleCpi_refines` refines it to the exact Core `AbstractCore21Step` (the top-level oracle
  update), with no premise on the post-state beyond the foreign-vault frame every Core step of the 21-op
  relation carries.
-/
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractOracleLinked
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6OracleCpiTrace

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractComp6CpiTrace Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractOracleLinked

/-- Compiled CPI-backed `OracleAdapter` crank over `AccountDb`, run under the clock-carrying linked Core
    handler of the pre-state `c`. -/
inductive CompiledOracleCpiStep (coreProgId adpProgId dexKey : Pubkey) : AccountDb → AccountDb → Prop where
  | crank {c metas signers ix post} (hNeCore : adpProgId ≠ coreProgId) (hNeSpl : adpProgId ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix) (hCore4 : metaKeyOrZero metas 4 = coreProgId)
      (hRun : OracleAdapter.handleCrank ACC_MEM_LO (serializeLinkedCoreTx coreProgId c metas signers ix
        adpProgId (linkedCoreClock coreProgId c)) = .ok () post)
      (hCF : ConcreteForeignVaultFrame coreProgId dexKey c (commitTx c metas signers post)) :
      CompiledOracleCpiStep coreProgId adpProgId dexKey c (commitTx c metas signers post)

/-- Layer-1 forward simulation: a linked `OracleAdapter` crank is an exact Core 21-op step (Core Op 4). -/
theorem compiled_oracleCpi_refines (coreProgId adpProgId dexKey : Pubkey) :
    RefinesStep (AbsRel coreProgId) (CompiledOracleCpiStep coreProgId adpProgId dexKey)
      (AbstractCore21Step dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | crank hNeCore hNeSpl hB hCore4 hRun hCF =>
    obtain ⟨w', hR', hA⟩ := oracle_crank_linked_core_refines hR hB hNeCore hNeSpl hCore4 hRun
    exact ⟨w', hR', .core14 (.admin hA) (foreignVaultIsolated_of_concrete hR hR' hCF)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6OracleCpiTrace."
end Percolator.Verify.AbstractComp6OracleCpiTrace
