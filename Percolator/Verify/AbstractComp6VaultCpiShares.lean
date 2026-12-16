/-
  Percolator.Verify.AbstractComp6VaultCpiShares
  The CPI-backed `PercolatorVault` and `OracleAdapter` steps as branches of the 6-program relation over
  `CompWorld` (Issue #176).

  `Percolator6CpiRel` extends `AbstractComp6Demo.Percolator6Rel` with two branches: a Core 21-op step paired
  with a vault share mint (`VaultMintUpd`), and a Core 21-op step or the identity paired with a vault share
  burn (`VaultBurnUpd`). `compiled_vaultCpi_inv6` takes the compiled linked `handleDepositVault` step through
  the first, `compiled_vaultWithdrawCpi_inv6` takes the compiled linked `handleWithdrawVault` step through
  the second, and `compiled_oracleCpi_inv6` takes the compiled linked `handleCrank` step through the Core
  branch of `Percolator6Rel` (a Core step with an unchanged share projection). In each case the share side
  is derived from the same handler run. A third branch pairs `CoreChain` (up to two Core steps) with an
  unchanged share projection: `compiled_vaultTakeoverCpi_inv6` takes the compiled linked
  `handleVaultTakeoverLiquidate` step through it. `compiled_6prog_vaultCpi_rg_trace` is the paired trace: histories
  interleaving the six programs' compiled steps of `Compiled6ProgStep` with these linked steps preserve
  Core's `TierAInv` and `ShareSafe` of the share projection, under the static `Deploy6` premises.

  Scope. The share mint of the linked `InsuranceModule` Ops 1/2 is not projected, so those steps are not in
  this paired trace. A `PercolatorVault` Op 4 takeover on the protected DEX `dexKey`
  itself is not a step of any trace.
-/
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.AbstractComp6VaultCpiTrace
import Percolator.Verify.AbstractComp6VaultMint
import Percolator.Verify.AbstractVaultLinkedDepositShares
import Percolator.Verify.AbstractVaultLinkedWithdrawShares
import Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny
import Percolator.Verify.AbstractOracleLinkedShares
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultCpiShares

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractCore21Helpers
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractComp6Shares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractComp6Demo
open Percolator.Verify.AbstractComp6VaultMint Percolator.Verify.AbstractComp6VaultCpiTrace
open Percolator.Verify.AbstractVaultLinkedDepositShares Percolator.Verify.AbstractVaultLinkedWithdrawShares
open Percolator.Verify.AbstractOracleLinkedShares Percolator.Verify.AbstractComp6CpiTrace
open Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny
open Percolator.Verify.AbstractComp6VaultWithdrawCpi Percolator.Verify.AbstractComp6OracleCpiTrace
open Percolator.Verify.AbstractComp6VaultTakeoverCpi

/-- The 6-program relation over `CompWorld` with the CPI-backed vault deposit (a Core step paired with a
    share mint) and withdrawal (a Core step or the identity paired with a share burn). The CPI-backed oracle
    crank is a Core step with unchanged shares, which is already a branch of `Percolator6Rel`. It never
    mentions an invariant. -/
def Percolator6CpiRel (dexKey : Pubkey) (x x' : CompWorld) : Prop :=
  Percolator6Rel dexKey x x' ∨ PairStep (AbstractCore21Step dexKey) VaultMintUpd x x' ∨
  PairStep (CoreOrId dexKey) VaultBurnUpd x x' ∨ PairStep (CoreChain dexKey) ShareId x x'

/-- Every transition of `Percolator6CpiRel` preserves `Inv6` (Core `TierAInv` and `ShareSafe`). -/
theorem percolator6CpiRel_inv6 (dexKey qMint vPda : Pubkey) {x x' : CompWorld}
    (hI : Inv6 dexKey qMint vPda x) (h : Percolator6CpiRel dexKey x x') : Inv6 dexKey qMint vPda x' := by
  rcases h with h | h | h | h
  · exact let hP := percolator6Rel_tierA dexKey qMint vPda hI h
          ⟨hP.1.1, hP.2⟩
  · exact ⟨(abstractCore21Step_tierA dexKey qMint vPda _ _ hI.1 h.1).1, shareSafe_vaultMint hI.2 h.2⟩
  · exact ⟨coreOrId_tierA _ _ hI.1 h.1, shareSafe_vaultBurn hI.2 h.2⟩
  · exact ⟨coreChain_tierA _ _ hI.1 h.1, shareSafe_shareId hI.2 h.2⟩

/-- Paired effect of the linked vault deposit: from related states it reaches a related `CompWorld` by the
    vault-deposit branch of `Percolator6CpiRel` (an exact Core step and a share mint), hence keeps `Inv6`. -/
theorem compiled_vaultCpi_inv6 (coreProgId vaultProgId dexKey qMint vPda : Pubkey) {track : List Pubkey}
    (hSep : CoreSep coreProgId track) {c c' : AccountDb} {x : CompWorld} (hR : AbsRelS coreProgId track c x)
    (hStep : CompiledVaultCpiStep coreProgId vaultProgId dexKey c c') (x' : CompWorld)
    (hR' : AbsRelS coreProgId track c' x') (hI : Inv6 dexKey qMint vPda x) : Inv6 dexKey qMint vPda x' := by
  obtain ⟨w', hRw', hA⟩ := compiled_vaultCpi_refines coreProgId vaultProgId dexKey c c' x.core hR.1 hStep
  have hMint : VaultMintUpd x.shares (sharesOf track c') := by
    cases hStep with
    | deposit hNeCore hNeSpl hNe22 hB hCore9 hV hRun _ =>
      exact hR.2 ▸ ⟨_, _, vault_deposit_linked_shares hR.1 hB hNeCore hNeSpl hNe22 hCore9 hV hSep hRun⟩
  have hEq : x' = ⟨w', sharesOf track c'⟩ := AbsRelS.unique hR' ⟨hRw', rfl⟩
  exact hEq ▸ percolator6CpiRel_inv6 dexKey qMint vPda hI (Or.inr (Or.inl ⟨hA, hMint⟩))

/-- Paired effect of the linked vault withdrawal: it reaches a related `CompWorld` by the burn branch of
    `Percolator6CpiRel` (an exact Core step or the identity, and a share burn), hence keeps `Inv6`. -/
theorem compiled_vaultWithdrawCpi_inv6 (coreProgId vaultProgId dexKey qMint vPda : Pubkey)
    {track : List Pubkey} (hSep : CoreSep coreProgId track) {c c' : AccountDb} {x : CompWorld}
    (hR : AbsRelS coreProgId track c x)
    (hStep : CompiledVaultWithdrawCpiStep coreProgId vaultProgId dexKey c c') (x' : CompWorld)
    (hR' : AbsRelS coreProgId track c' x') (hI : Inv6 dexKey qMint vPda x) : Inv6 dexKey qMint vPda x' := by
  obtain ⟨w', hRw', hA⟩ :=
    compiled_vaultWithdrawCpi_refines coreProgId vaultProgId dexKey c c' x.core hR.1 hStep
  have hBurn : VaultBurnUpd x.shares (sharesOf track c') := by
    cases hStep with
    | withdraw hNeCore hNeSpl hNe22 hB hCore10 hV hRun _ =>
      exact hR.2 ▸ ⟨_, _, vault_withdraw_linked_shares_trail hR.1 hB hNeCore hNeSpl hNe22 hCore10 hV
        hSep hRun⟩
  have hEq : x' = ⟨w', sharesOf track c'⟩ := AbsRelS.unique hR' ⟨hRw', rfl⟩
  exact hEq ▸ percolator6CpiRel_inv6 dexKey qMint vPda hI (Or.inr (Or.inr (Or.inl ⟨hA, hBurn⟩)))

/-- Paired effect of the linked vault takeover: it reaches a related `CompWorld` by the `CoreChain` branch
    of `Percolator6CpiRel` (one or two exact Core steps, share projection unchanged), hence keeps `Inv6`. -/
theorem compiled_vaultTakeoverCpi_inv6 (coreProgId vaultProgId dexKey qMint vPda : Pubkey)
    {track : List Pubkey} (hSep : CoreSep coreProgId track) {c c' : AccountDb} {x : CompWorld}
    (hR : AbsRelS coreProgId track c x)
    (hStep : CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey c c') (x' : CompWorld)
    (hR' : AbsRelS coreProgId track c' x') (hI : Inv6 dexKey qMint vPda x) : Inv6 dexKey qMint vPda x' := by
  obtain ⟨w', hRw', hA⟩ :=
    compiled_vaultTakeoverCpi_refines coreProgId vaultProgId dexKey c c' x.core hR.1 hStep
  have hSh : ShareId x.shares (sharesOf track c') :=
    hR.2 ▸ compiled_vaultTakeoverCpi_shares hSep hR.1 hStep
  have hEq : x' = ⟨w', sharesOf track c'⟩ := AbsRelS.unique hR' ⟨hRw', rfl⟩
  exact hEq ▸ percolator6CpiRel_inv6 dexKey qMint vPda hI (Or.inr (Or.inr (Or.inr ⟨hA, hSh⟩)))

/-- Paired effect of the linked oracle crank: it reaches a related `CompWorld` by the Core branch of
    `Percolator6Rel` (an exact Core step with the share projection unchanged), hence keeps `Inv6`. -/
theorem compiled_oracleCpi_inv6 (coreProgId adpProgId dexKey qMint vPda : Pubkey) {track : List Pubkey}
    (hSep : CoreSep coreProgId track) (hAdp : adpProgId ∉ track) {c c' : AccountDb} {x : CompWorld}
    (hR : AbsRelS coreProgId track c x) (hStep : CompiledOracleCpiStep coreProgId adpProgId dexKey c c')
    (x' : CompWorld) (hR' : AbsRelS coreProgId track c' x') (hI : Inv6 dexKey qMint vPda x) :
    Inv6 dexKey qMint vPda x' := by
  obtain ⟨w', hRw', hA⟩ := compiled_oracleCpi_refines coreProgId adpProgId dexKey c c' x.core hR.1 hStep
  have hSh : ShareId x.shares (sharesOf track c') := by
    cases hStep with
    | crank hNeCore hNeSpl hB hCore4 hRun _ =>
      exact hR.2 ▸ oracle_crank_linked_shares hR.1 hB hNeCore hNeSpl hCore4 hSep hAdp hRun
  have hEq : x' = ⟨w', sharesOf track c'⟩ := AbsRelS.unique hR' ⟨hRw', rfl⟩
  exact hEq ▸ percolator6CpiRel_inv6 dexKey qMint vPda hI (Or.inl (Or.inl ⟨hA, hSh⟩))

/-- The share-tracking 6-program compiled step relation with the linked `PercolatorVault` Ops 2, 3 and 4
    (Op 4 for a liquidated DEX other than `dexKey`) and the linked `OracleAdapter` Op 1. -/
inductive Compiled6VaultShareStep (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey : Pubkey) (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | base {c c' : AccountDb} :
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c' →
      Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultCpi {c c' : AccountDb} : CompiledVaultCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultWithdrawCpi {c c' : AccountDb} : CompiledVaultWithdrawCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | oracleCpi {c c' : AccountDb} : CompiledOracleCpiStep coreProgId adpProgId dexKey c c' →
      Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vaultTakeoverCpi {c c' : AccountDb} : CompiledVaultTakeoverCpiStep coreProgId vaultProgId dexKey c c' →
      Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'

/-- **6-Program Compiled Trace over `CompWorld` with CPI-backed Vault and Oracle Steps**: arbitrary
    interleaved compiled histories of the six programs (`Compiled6ProgStep`), linked `PercolatorVault` Op 2
    deposits (CPI into Core Op 6), linked `PercolatorVault` Op 3 withdrawals (CPI into Core Op 7), linked
    `PercolatorVault` Op 4 takeovers on a DEX other than `dexKey` (CPIs into Core Ops 12 and 6) and linked
    `OracleAdapter` Op 1 cranks (CPI into Core Op 4) preserve
    Core's `TierAInv` and `ShareSafe` of the companion share projection. -/
theorem compiled_6prog_vaultCpi_rg_trace (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId
    dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler)
    (hDep : Deploy6 coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId hCpi)
    {c₀ cₙ : AccountDb} {x₀ : CompWorld}
    (hR₀ : AbsRelS coreProgId (track6 insProgId bufProgId vaultProgId) c₀ x₀)
    (hInv₀ : Inv6 dexKey qMint vPda x₀)
    (hTr : AbstractTrace (Compiled6VaultShareStep coreProgId insProgId bufProgId vaultProgId adpProgId
      matcherProgId dexKey hCpi) c₀ cₙ) :
    ∃ xₙ, AbsRelS coreProgId (track6 insProgId bufProgId vaultProgId) cₙ xₙ ∧
      TierAInv dexKey qMint vPda xₙ.core ∧ ShareSafe xₙ.shares :=
  sim_lifts_inv (AStep := fun x x' => Inv6 dexKey qMint vPda x → Inv6 dexKey qMint vPda x') (by
    rintro c c' x hR (hBase | hVault | hWd | hOrc | hTk)
    · obtain ⟨x', hR'⟩ := AbsRelS.total coreProgId (track6 insProgId bufProgId vaultProgId) c'
      refine ⟨x', hR', fun hI => ?_⟩
      obtain ⟨xₙ, hRₙ, hT, hS, _⟩ := compiled_6prog_rg_trace coreProgId insProgId bufProgId vaultProgId
        adpProgId matcherProgId dexKey qMint vPda hCpi hDep hR hI (.step (.refl c) hBase)
      exact AbsRelS.unique hRₙ hR' ▸ ⟨hT, hS⟩
    · obtain ⟨x', hR'⟩ := AbsRelS.total coreProgId (track6 insProgId bufProgId vaultProgId) c'
      exact ⟨x', hR', compiled_vaultCpi_inv6 coreProgId vaultProgId dexKey qMint vPda hDep.coreSep hR hVault x'
        hR'⟩
    · obtain ⟨x', hR'⟩ := AbsRelS.total coreProgId (track6 insProgId bufProgId vaultProgId) c'
      exact ⟨x', hR', compiled_vaultWithdrawCpi_inv6 coreProgId vaultProgId dexKey qMint vPda hDep.coreSep hR
        hWd x' hR'⟩
    · obtain ⟨x', hR'⟩ := AbsRelS.total coreProgId (track6 insProgId bufProgId vaultProgId) c'
      exact ⟨x', hR', compiled_oracleCpi_inv6 coreProgId adpProgId dexKey qMint vPda hDep.coreSep hDep.adapter
        hR hOrc x' hR'⟩
    · obtain ⟨x', hR'⟩ := AbsRelS.total coreProgId (track6 insProgId bufProgId vaultProgId) c'
      exact ⟨x', hR', compiled_vaultTakeoverCpi_inv6 coreProgId vaultProgId dexKey qMint vPda hDep.coreSep hR
        hTk x' hR'⟩)
    (fun _ _ hI h => h hI) hR₀ hInv₀ hTr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultCpiShares."
end Percolator.Verify.AbstractComp6VaultCpiShares
