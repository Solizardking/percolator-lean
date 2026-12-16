/-
  Percolator.Verify.AbstractComp6CpiTrace
  CPI-backed `InsuranceModule` steps in the compiled 6-program trace (Issue #176).

  `CompiledInsCpiStep` is the compiled `InsuranceModule` Op 1 (`handleDepositK`) and Op 2 (`handleWithdrawK`)
  handlers, for both pool kinds, on `serializeLinkedCoreTx` under the linked Core handler: their CPIs into Core
  Ops 8 / 24 (owner-signed) and 9 / 25 (PDA-signed) run the real `Core.dispatch`. `compiled_insCpi_refines`
  refines each to the exact Core `AbstractCore21Step` (the top-level pool step) or, for a zero-payout
  withdrawal, to the identity on the Core world. `compiled_6prog_cpi_tierA_trace` extends the 6-program trace
  with them: every interleaved history preserves Core's `TierAInv`. This trace is over the Core `AbstractWorld`
  only. Share mint and burn are not projected, so `ShareSafe` is not carried across these steps.
-/
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.AbstractInsLinkedDeposit
import Percolator.Verify.AbstractInsLinkedWithdraw
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6CpiTrace

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCompLpOps
open Percolator.Verify.AbstractComp6Ops Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractComp6Demo Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractInsLinkedWithdraw

/-- Compiled CPI-backed `InsuranceModule` steps over `AccountDb`, run under the linked Core handler. -/
inductive CompiledInsCpiStep (coreProgId insProgId dexKey : Pubkey) : AccountDb → AccountDb → Prop where
  | deposit {c metas signers ix post} (isBuf : Bool) (hNeCore : insProgId ≠ coreProgId)
      (hNeSpl : insProgId ≠ splTokenProgId)
      (hNe22 : coreProgId ≠ splToken2022ProgId) (hB : AgaveTxBounds c metas signers ix)
      (hCore9 : metaKeyOrZero metas 9 = coreProgId)
      (hTot : 0 < insTotalShares c (metaKeyOrZero metas 0))
      (hV : SingleDexHasVaultSpl coreProgId c (metaKeyOrZero metas 3))
      (hRun : InsuranceModule.handleDepositK (if isBuf then 1 else 0) ACC_MEM_LO
        (serializeLinkedCoreTx coreProgId c metas signers ix insProgId (linkedCore coreProgId)) = .ok () post)
      (hCF : ConcreteForeignVaultFrame coreProgId dexKey c (commitTx c metas signers post)) :
      CompiledInsCpiStep coreProgId insProgId dexKey c (commitTx c metas signers post)
  | withdraw {c metas signers ix post} (isBuf : Bool) (hNeCore : insProgId ≠ coreProgId)
      (hNeSpl : insProgId ≠ splTokenProgId)
      (hNe22 : coreProgId ≠ splToken2022ProgId) (hB : AgaveTxBounds c metas signers ix)
      (hCore9 : metaKeyOrZero metas 9 = coreProgId)
      (hMktSz : MktOff.size.toNat ≤ (c.acctOrEmpty (metaKeyOrZero metas 4)).data.size)
      (hV : SingleDexHasVaultSpl coreProgId c (metaKeyOrZero metas 3))
      (hRun : InsuranceModule.handleWithdrawK (if isBuf then 1 else 0) ACC_MEM_LO
        (serializeLinkedCoreTx coreProgId c metas signers ix insProgId (linkedCore coreProgId)) = .ok () post)
      (hCF : ConcreteForeignVaultFrame coreProgId dexKey c (commitTx c metas signers post)) :
      CompiledInsCpiStep coreProgId insProgId dexKey c (commitTx c metas signers post)

/-- Core projection of the 6-program relation: a Core 21-op step or the identity. -/
def CoreOrId (dexKey : Pubkey) (w w' : AbstractWorld) : Prop := AbstractCore21Step dexKey w w' ∨ w' = w

/-- Layer-1 forward simulation: a linked `InsuranceModule` deposit or paying withdrawal is an exact Core
    21-op step (Core Ops 8 / 24 / 9 / 25), and a zero-payout withdrawal is the identity on the Core world. -/
theorem compiled_insCpi_refines (coreProgId insProgId dexKey : Pubkey) :
    RefinesStep (AbsRel coreProgId) (CompiledInsCpiStep coreProgId insProgId dexKey) (CoreOrId dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | deposit isBuf hNeCore hNeSpl hNe22 hB hCore9 hTot hV hRun hCF =>
    obtain ⟨w', hR', hPool⟩ := ins_deposit_linked_core_refines isBuf hR hB hNeCore hNeSpl hNe22 hCore9 hTot hV hRun
    exact ⟨w', hR', Or.inl (.core14 (.core9 (.pool hPool)) (foreignVaultIsolated_of_concrete hR hR' hCF))⟩
  | withdraw isBuf hNeCore hNeSpl hNe22 hB hCore9 hMktSz hV hRun hCF =>
    obtain ⟨w', hR', hPool | hEq⟩ :=
      ins_withdraw_linked_core_refines isBuf hR hB hNeCore hNeSpl hNe22 hCore9 hMktSz hV hRun
    · exact ⟨w', hR', Or.inl (.core14 (.core9 (.pool hPool)) (foreignVaultIsolated_of_concrete hR hR' hCF))⟩
    · exact ⟨w', hR', Or.inr hEq⟩

theorem percolator6Rel_core {dexKey : Pubkey} {x x' : CompWorld} (h : Percolator6Rel dexKey x x') :
    CoreOrId dexKey x.core x'.core := by
  rcases h with hC | hLp | hV | hO | hM
  · exact Or.inl hC.1
  · exact Or.inr (abstractLpStep_core_eq hLp.1)
  · exact Or.inr (abstractVaultStep_core_eq hV.1)
  · exact Or.inr (abstractOracleAdapterStep_core_eq hO.1)
  · exact Or.inr (abstractMatcherStep_core_eq hM.1)

theorem coreOrId_tierA {dexKey qMint vPda : Pubkey} (w w' : AbstractWorld)
    (hI : TierAInv dexKey qMint vPda w) (h : CoreOrId dexKey w w') : TierAInv dexKey qMint vPda w' :=
  h.elim (fun hC => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hC).1) (fun hEq => hEq ▸ hI)

/-- The 6-program compiled step relation over the Core world, extended with the linked `InsuranceModule`
    Ops 1/2. It is built from the bare per-program compiled relations: no share-frame premise on Core steps
    and no tracked-program side condition on the adapter and matcher. -/
inductive Compiled6CpiStep (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey : Pubkey)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | insLp {c c' : AccountDb} : CompiledCompLpStep coreProgId insProgId hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | bufLp {c c' : AccountDb} : CompiledCompLpStep coreProgId bufProgId hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vault {c c' : AccountDb} : CompiledVaultStep coreProgId vaultProgId hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | oracleAdapter {c c' : AccountDb} : CompiledOracleAdapterStep coreProgId adpProgId hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | matcher {c c' : AccountDb} : CompiledMatcherStep coreProgId matcherProgId hCpi c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | insCpi {c c' : AccountDb} : CompiledInsCpiStep coreProgId insProgId dexKey c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | bufCpi {c c' : AccountDb} : CompiledInsCpiStep coreProgId bufProgId dexKey c c' →
      Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'

theorem compiled_6prog_cpi_refines (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId)
      (Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi)
      (CoreOrId dexKey) := by
  rintro c c' w hR (hC | hIns | hBuf | hV | hO | hM | hInsC | hBufC)
  · exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
          ⟨w', hR', Or.inl hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId insProgId hCpi c c' w hR hIns
          ⟨w', hR', Or.inr (abstractLpStep_core_eq hA)⟩
  · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId bufProgId hCpi c c' w hR hBuf
          ⟨w', hR', Or.inr (abstractLpStep_core_eq hA)⟩
  · exact let ⟨w', hR', hA⟩ := compiled_vault_refines coreProgId vaultProgId hCpi c c' w hR hV
          ⟨w', hR', Or.inr (abstractVaultStep_core_eq hA)⟩
  · exact let ⟨w', hR', hA⟩ := compiled_oracleAdapter_refines coreProgId adpProgId hCpi c c' w hR hO
          ⟨w', hR', Or.inr (abstractOracleAdapterStep_core_eq hA)⟩
  · exact let ⟨w', hR', hA⟩ := compiled_matcher_refines coreProgId matcherProgId hCpi c c' w hR hM
          ⟨w', hR', Or.inr (abstractMatcherStep_core_eq hA)⟩
  · exact compiled_insCpi_refines coreProgId insProgId dexKey c c' w hR hInsC
  · exact compiled_insCpi_refines coreProgId bufProgId dexKey c c' w hR hBufC

/-- **6-Program Tier-A Trace with CPI-backed `InsuranceModule` Steps**: arbitrary interleaved compiled
    histories of all 21 Core opcodes, the companion queue / init / exit-queue ops and linked `InsuranceModule`
    Ops 1/2 of both pool programs (CPIs into Core Ops 8 / 24 / 9 / 25) preserve Core's `TierAInv`, with no
    share-frame premise. -/
theorem compiled_6prog_cpi_tierA_trace (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel coreProgId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace
      (Compiled6CpiStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ :=
  sim_lifts_inv (compiled_6prog_cpi_refines coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey hCpi) coreOrId_tierA hR₀ hI₀ hTr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6CpiTrace."
end Percolator.Verify.AbstractComp6CpiTrace
