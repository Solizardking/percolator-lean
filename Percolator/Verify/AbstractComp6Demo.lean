/-
  Percolator.Verify.AbstractComp6Demo
  Pillar 3 (M10) Complete 6-Program Compiled Rely-Guarantee Composition over `AbstractWorld`.

  Instantiates `percolator6Modules : Fin 6 → RGModule CompWorld` covering all 6 Percolator
  programs with genuine relational Rely/Guarantee predicates (zero circular `hM`) over the Core
  `AbstractWorld` paired with the companion share projection (`AbstractCompShares`, Issue #176):
    `0`: Core (all 21 refined opcodes via `AbstractCore21TierA`),
    `1`: InsuranceLp (compiled `AbstractCompLpOps`),
    `2`: BufferLp (compiled `AbstractCompLpOps`),
    `3`: PercolatorVault (compiled `AbstractComp6Ops`),
    `4`: OracleAdapter (compiled `AbstractComp6Ops`),
    `5`: OracleAmmMatcher (compiled `AbstractComp6Ops`).

  Proves `percolator6Modules_compat`, `abstract_6prog_rg_trace` (via `rg_n_compose`),
  `compiled_6prog_rg_trace` (via `rg_lifts_compiled` over `Compiled6ProgStep`), and a concrete
  non-vacuity witness on `AbstractCoreWitness.witnessWorld`. Companion queue ops update share words
  exactly (non-identity steps). The CPI-backed companion handlers are not yet steps of the relation.
-/
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCompLpOps
import Percolator.Verify.AbstractComp6Shares
import Percolator.Verify.AbstractCoreShareFrameAll
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6Demo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractCompLpOps Percolator.Verify.AbstractComp6Ops
open Percolator.Verify.AbstractCoreWitness Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCompQueueShares Percolator.Verify.AbstractComp6Shares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreShareFrameAll
open Percolator.Verify.TypedCoreMatcherHelpers

/-! ## 1. Pure Layer-2 Step Theorems Across All 6 Programs over `CompWorld` -/

private theorem tierA_refl {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hEq : w' = w) : TierAStepPost dexKey qMint vPda w w' := by
  subst hEq
  exact ⟨hI, ⟨dexFrz_refl dexKey w', mktFrz_refl dexKey w'⟩, fun _ d d' v v' hD hD' hV hV' => by
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    obtain rfl := Option.some.inj (hV.symm.trans hV')
    exact Nat.le_refl _⟩

/-- Every `AbstractVaultStep` is the identity on the Core `AbstractWorld`. -/
theorem abstractVaultStep_core_eq {w w' : AbstractWorld} (h : AbstractVaultStep w w') : w' = w := by
  cases h with
  | requestWithdraw _ _ _ _ _ | cancelWithdraw _ _ => rfl
/-- Every `AbstractOracleAdapterStep` is the identity on the Core `AbstractWorld`. -/
theorem abstractOracleAdapterStep_core_eq {w w' : AbstractWorld} (h : AbstractOracleAdapterStep w w') :
    w' = w := by
  cases h with
  | initAdapter _ => rfl
/-- Every `AbstractMatcherStep` is the identity on the Core `AbstractWorld`. -/
theorem abstractMatcherStep_core_eq {w w' : AbstractWorld} (h : AbstractMatcherStep w w') : w' = w := by
  cases h with
  | requestAmmExit | cancelAmmExit => rfl

/-- Tracked companion programs whose pool, vault and receipt accounts form the share projection. -/
abbrev track6 (insProgId bufProgId vaultProgId : Pubkey) : List Pubkey := [insProgId, bufProgId, vaultProgId]

/-- Genuine relational environment transition predicate over all 6 Percolator programs on `CompWorld`:
    never mentions any invariant. Core steps and the two share-neutral companions leave the share
    projection unchanged. `InsuranceLp` / `BufferLp` and `PercolatorVault` queue steps leave the Core world
    unchanged and update receipt (and vault) share words exactly, so they are not the identity. -/
def Percolator6Rel (dexKey : Pubkey) (x x' : CompWorld) : Prop :=
  PairStep (AbstractCore21Step dexKey) ShareId x x' ∨ PairStep AbstractLpStep InsQueueUpd x x' ∨
  PairStep AbstractVaultStep VaultQueueUpd x x' ∨ PairStep AbstractOracleAdapterStep ShareId x x' ∨
  PairStep AbstractMatcherStep ShareId x x'

/-- Combined 6-program invariant: Core's `TierAInv` plus share safety of every tracked receipt. -/
def Inv6 (dexKey qMint vPda : Pubkey) (x : CompWorld) : Prop :=
  TierAInv dexKey qMint vPda x.core ∧ ShareSafe x.shares

/-- Every transition in `Percolator6Rel` satisfies all 3 Tier-A promises and preserves share safety. -/
theorem percolator6Rel_tierA (dexKey qMint vPda : Pubkey) {x x' : CompWorld}
    (hI : Inv6 dexKey qMint vPda x) (hRel : Percolator6Rel dexKey x x') :
    TierAStepPost dexKey qMint vPda x.core x'.core ∧ ShareSafe x'.shares := by
  rcases hRel with hC | hLp | hV | hO | hM
  · exact ⟨abstractCore21Step_tierA dexKey qMint vPda _ _ hI.1 hC.1, shareSafe_shareId hI.2 hC.2⟩
  · exact ⟨tierA_refl hI.1 (abstractLpStep_core_eq hLp.1), shareSafe_insQueue hI.2 hLp.2⟩
  · exact ⟨tierA_refl hI.1 (abstractVaultStep_core_eq hV.1), shareSafe_vaultQueue hI.2 hV.2⟩
  · exact ⟨tierA_refl hI.1 (abstractOracleAdapterStep_core_eq hO.1), shareSafe_shareId hI.2 hO.2⟩
  · exact ⟨tierA_refl hI.1 (abstractMatcherStep_core_eq hM.1), shareSafe_shareId hI.2 hM.2⟩

/-! ## 2. 6-Program `RGModule CompWorld` Roster (All Preserving `Inv6`) -/

/-- One Percolator program as an `RGModule CompWorld`: its guarantee is its own step, its rely is the
    whole 6-program relation, and its invariant is `Inv6` (zero circular `hM`). -/
def module6 (dexKey qMint vPda : Pubkey) (step : CompWorld → CompWorld → Prop)
    (hSub : ∀ x x', step x x' → Percolator6Rel dexKey x x') : RGModule CompWorld where
  step := step
  rely := Percolator6Rel dexKey
  guar := step
  inv := Inv6 dexKey qMint vPda
  guar_sound := fun _ _ _ h => h
  inv_step := fun _ _ hI hS =>
    let h := percolator6Rel_tierA dexKey qMint vPda hI (hSub _ _ hS)
    ⟨h.1.1, h.2⟩
  inv_rely := fun _ _ hI hR =>
    let h := percolator6Rel_tierA dexKey qMint vPda hI hR
    ⟨h.1.1, h.2⟩
/-- Complete 6-program Percolator Rely-Guarantee roster:
    `0`: Core, `1`: InsuranceLp, `2`: BufferLp, `3`: PercolatorVault, `4`: OracleAdapter, `5`: OracleAmmMatcher. -/
def percolator6Modules (dexKey qMint vPda : Pubkey) (i : Fin 6) : RGModule CompWorld :=
  match i.val with
  | 0 => module6 dexKey qMint vPda (PairStep (AbstractCore21Step dexKey) ShareId) fun _ _ => Or.inl
  | 1 => module6 dexKey qMint vPda (PairStep AbstractLpStep InsQueueUpd) fun _ _ h => Or.inr (Or.inl h)
  | 2 => module6 dexKey qMint vPda (PairStep AbstractLpStep InsQueueUpd) fun _ _ h => Or.inr (Or.inl h)
  | 3 => module6 dexKey qMint vPda (PairStep AbstractVaultStep VaultQueueUpd) fun _ _ h =>
    Or.inr (Or.inr (Or.inl h))
  | 4 => module6 dexKey qMint vPda (PairStep AbstractOracleAdapterStep ShareId) fun _ _ h =>
    Or.inr (Or.inr (Or.inr (Or.inl h)))
  | _ => module6 dexKey qMint vPda (PairStep AbstractMatcherStep ShareId) fun _ _ h =>
    Or.inr (Or.inr (Or.inr (Or.inr h)))
private theorem module_guar_rel (dexKey qMint vPda : Pubkey) (i : Fin 6) {x x' : CompWorld}
    (hG : (percolator6Modules dexKey qMint vPda i).guar x x') : Percolator6Rel dexKey x x' := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | i
  · exact Or.inl hG
  · exact Or.inr (Or.inl hG)
  · exact Or.inr (Or.inl hG)
  · exact Or.inr (Or.inr (Or.inl hG))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hG)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hG)))
  · omega
private theorem module_rely_eq (dexKey qMint vPda : Pubkey) (j : Fin 6) :
    (percolator6Modules dexKey qMint vPda j).rely = Percolator6Rel dexKey := by
  rcases j with ⟨j, hj⟩
  rcases j with _ | _ | _ | _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega
private theorem module_inv_eq (dexKey qMint vPda : Pubkey) (j : Fin 6) :
    (percolator6Modules dexKey qMint vPda j).inv = Inv6 dexKey qMint vPda := by
  rcases j with ⟨j, hj⟩
  rcases j with _ | _ | _ | _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega
/-- All 6 Percolator programs are pairwise Rely-Guarantee compatible (`(Ms i).guar ≤ (Ms j).rely`). -/
theorem percolator6Modules_compat (dexKey qMint vPda : Pubkey) :
    PairwiseCompatible (percolator6Modules dexKey qMint vPda) := fun i j _ _ _ hG =>
  (module_rely_eq dexKey qMint vPda j).symm ▸ module_guar_rel dexKey qMint vPda i hG
/-- Pure Layer-2 6-program trace preservation via `rg_n_compose`. -/
theorem abstract_6prog_rg_trace (dexKey qMint vPda : Pubkey) {x₀ xₙ : CompWorld}
    (hInv₀ : ∀ i, (percolator6Modules dexKey qMint vPda i).inv x₀)
    (hTr : AbstractRelyGuarantee.Star (MultiModuleStep (percolator6Modules dexKey qMint vPda)) x₀ xₙ) :
    ∀ i, (percolator6Modules dexKey qMint vPda i).inv xₙ :=
  rg_n_compose (percolator6Modules dexKey qMint vPda) (percolator6Modules_compat dexKey qMint vPda) hInv₀ hTr

/-! ## 3. Compiled 6-Program Interleaved Trace Lift (`rg_lifts_compiled`) & Non-Vacuity Witness -/

/-- Interleaved compiled concrete step relation over `AccountDb` for ALL 6 Percolator programs
    (backed by actual compiled handlers via `serializeTxWithCpi`/`commitTx`). No step carries a share-frame
    premise: the share frame of Core steps is derived (`compiledCore21_sharesFrame`). -/
inductive Compiled6ProgStep (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey : Pubkey)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | insLp {c c' : AccountDb} : CompiledCompLpStep coreProgId insProgId hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | bufLp {c c' : AccountDb} : CompiledCompLpStep coreProgId bufProgId hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | vault {c c' : AccountDb} : CompiledVaultStep coreProgId vaultProgId hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | oracleAdapter {c c' : AccountDb} : CompiledOracleAdapterStep coreProgId adpProgId hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'
  | matcher {c c' : AccountDb} : CompiledMatcherStep coreProgId matcherProgId hCpi c c' →
      Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi c c'

/-- Static deployment separation of the 6-program system: Core, the token programs, the adapter and the
    matcher are not tracked share programs, and no tracked program succeeds as a matcher callee of Core. -/
structure Deploy6 (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId : Pubkey)
    (hCpi : VerifyCpiHandler) : Prop where
  coreSep : CoreSep coreProgId (track6 insProgId bufProgId vaultProgId)
  noMatcher : ∀ q ∈ track6 insProgId bufProgId vaultProgId, MatcherPreservesModule q hCpi
  adapter : adpProgId ∉ track6 insProgId bufProgId vaultProgId
  matcher : matcherProgId ∉ track6 insProgId bufProgId vaultProgId

/-- Layer-1 forward simulation for the complete 6-program compiled interleaved system over `CompWorld`. -/
theorem compiled_6prog_refines (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey
    qMint vPda : Pubkey) (hCpi : VerifyCpiHandler)
    (hDep : Deploy6 coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId hCpi) :
    RefinesStep (AbsRelS coreProgId (track6 insProgId bufProgId vaultProgId))
      (Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi)
      (MultiModuleStep (percolator6Modules dexKey qMint vPda)) := by
  rintro c c' x hR (hC | hIns | hBuf | hV | hO | hM)
  · exact let ⟨x', hR', hA⟩ := refines_pair_rel (S := ShareId) (compiled_core21_refines coreProgId dexKey hCpi)
            (fun _ _ _ hRw h => compiledCore21_sharesFrame hDep.coreSep hDep.noMatcher hRw h) c c' x hR hC
          ⟨x', hR', .step (0 : Fin 6) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_compLp_refinesS coreProgId insProgId hCpi (by simp) c c' x hR hIns
          ⟨x', hR', .step (1 : Fin 6) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_compLp_refinesS coreProgId bufProgId hCpi (by simp) c c' x hR hBuf
          ⟨x', hR', .step (2 : Fin 6) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_vault_refinesS coreProgId vaultProgId hCpi (by simp) c c' x hR hV
          ⟨x', hR', .step (3 : Fin 6) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_oracleAdapter_refinesS coreProgId adpProgId hCpi hDep.adapter c c' x hR hO
          ⟨x', hR', .step (4 : Fin 6) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_matcher_refinesS coreProgId matcherProgId hCpi hDep.matcher c c' x hR hM
          ⟨x', hR', .step (5 : Fin 6) hA⟩

/-- **6-Program Compiled Rely-Guarantee Trace Theorem**: arbitrary interleaved compiled `AccountDb` traces
    across the 6 Percolator programs (`Core` 21 ops, `InsuranceLp` / `BufferLp` queue ops, `PercolatorVault`
    queue ops, `OracleAdapter` init, `OracleAmmMatcher` exit queue ops) preserve Core's `TierAInv` (custody /
    5-bucket conservation, frozen DEX authorities, `MktGlobalInv`, and `resolvedNum ≤ resolvedDen` on every
    resolved market of `dexKey`) and `ShareSafe` of the companion share projection. The CPI-backed
    companion handlers (`InsuranceModule` Ops 1/2, `PercolatorVault` Ops 2/3/4, `OracleAdapter` Op 1) are
    not steps of this relation. -/
theorem compiled_6prog_rg_trace (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey
    qMint vPda : Pubkey) (hCpi : VerifyCpiHandler)
    (hDep : Deploy6 coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId hCpi)
    {c₀ cₙ : AccountDb} {x₀ : CompWorld}
    (hR₀ : AbsRelS coreProgId (track6 insProgId bufProgId vaultProgId) c₀ x₀)
    (hInv₀ : Inv6 dexKey qMint vPda x₀)
    (hTr : AbstractRelyGuarantee.Star
      (Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi) c₀ cₙ) :
    ∃ xₙ, AbsRelS coreProgId (track6 insProgId bufProgId vaultProgId) cₙ xₙ ∧
      TierAInv dexKey qMint vPda xₙ.core ∧ ShareSafe xₙ.shares ∧
      (∀ k m, xₙ.core.markets k = some m → m.dex = dexKey → m.status = STATUS_RESOLVED →
        m.resolvedNum.toNat ≤ m.resolvedDen.toNat) := by
  obtain ⟨xₙ, hRₙ, hInvₙ⟩ := rg_lifts_compiled (percolator6Modules dexKey qMint vPda)
    (compiled_6prog_refines coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey qMint vPda hCpi
      hDep)
    (percolator6Modules_compat dexKey qMint vPda) hR₀
    (fun i => (module_inv_eq dexKey qMint vPda i).symm ▸ hInv₀) hTr
  have hI : Inv6 dexKey qMint vPda xₙ := hInvₙ (0 : Fin 6)
  exact ⟨xₙ, hRₙ, hI.1, hI.2, fun k m hm hMD hRes => (hI.1.mktGlobal k m hm hMD).2.2.2.2.2 hRes⟩

/-- **Assumption-free Core-only corollary** (the original M10 guarantee): arbitrary interleaved compiled
    traces of the 6 programs preserve Core's `TierAInv`, with `resolvedNum ≤ resolvedDen` on every resolved
    market of `dexKey`, from `AbsRel` and `TierAInv` alone (no `Deploy6`, no initial `ShareSafe`). -/
theorem compiled_6prog_tierA_trace (coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey
    qMint vPda : Pubkey) (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel coreProgId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractRelyGuarantee.Star
      (Compiled6ProgStep coreProgId insProgId bufProgId vaultProgId adpProgId matcherProgId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ ∧
      (∀ k m, wₙ.markets k = some m → m.dex = dexKey → m.status = STATUS_RESOLVED →
        m.resolvedNum.toNat ≤ m.resolvedDen.toNat) := by
  obtain ⟨wₙ, hRₙ, hIₙ⟩ := sim_lifts_inv
    (AStep := fun w w' => TierAInv dexKey qMint vPda w → TierAInv dexKey qMint vPda w') (by
      rintro c c' w hR (hC | hIns | hBuf | hV | hO | hM)
      · exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
              ⟨w', hR', fun hI => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hA).1⟩
      · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId insProgId hCpi c c' w hR hIns
              ⟨w', hR', fun hI => abstractLpStep_core_eq hA ▸ hI⟩
      · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId bufProgId hCpi c c' w hR hBuf
              ⟨w', hR', fun hI => abstractLpStep_core_eq hA ▸ hI⟩
      · exact let ⟨w', hR', hA⟩ := compiled_vault_refines coreProgId vaultProgId hCpi c c' w hR hV
              ⟨w', hR', fun hI => abstractVaultStep_core_eq hA ▸ hI⟩
      · exact let ⟨w', hR', hA⟩ := compiled_oracleAdapter_refines coreProgId adpProgId hCpi c c' w hR hO
              ⟨w', hR', fun hI => abstractOracleAdapterStep_core_eq hA ▸ hI⟩
      · exact let ⟨w', hR', hA⟩ := compiled_matcher_refines coreProgId matcherProgId hCpi c c' w hR hM
              ⟨w', hR', fun hI => abstractMatcherStep_core_eq hA ▸ hI⟩)
    (fun _ _ hI h => h hI) hR₀ hI₀ hTr
  exact ⟨wₙ, hRₙ, hIₙ, fun k m hm hMD hRes => (hIₙ.mktGlobal k m hm hMD).2.2.2.2.2 hRes⟩

/-- Concrete non-vacuity witness on `AbstractCoreWitness.witnessWorld` paired with the empty share map. -/
theorem comp6_demo_witness_inv :
    Inv6 witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
      ⟨witnessWorld, fun _ => none⟩ :=
  ⟨core21_tierA_witness_inv, shareSafe_empty⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6Demo."
end Percolator.Verify.AbstractComp6Demo
