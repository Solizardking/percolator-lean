/-
  Percolator.Verify.AbstractCompLpDemo
  Pillar 3 (M9) Multi-Program Rely-Guarantee Composition for Core (21 opcodes) +
  Compiled Companion LP (`InsuranceLp` & `BufferLp`) + External Runtime over `CompWorld`.

  Instantiates `compLpRGModule : RGModule CompWorld` over `AbstractLpStep` paired with the exact receipt
  queue update `InsQueueUpd`, composes it with `core21RGModule` (`AbstractCore21TierA`) and
  `externalRGModule` via `rg_n_compose` and `rg_lifts_compiled`, and proves `LpExitSafeInv`: Core's Tier-A
  vault backing / 5-bucket conservation together with share safety of every tracked receipt. `LpExitSafeInv`
  is strictly stronger than `TierAInv` (`lpExitSafe_strictly_stronger`, Issue #176). It yields the Layer-2
  delayed-exit payout floor `⌊burn · exitCap / pending⌋` (`lpExitSafe_exit_floor`), and queue requests stay
  accepted on resolved (`status = 2`) markets (`#174`).
-/
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractComp6Shares
import Percolator.Verify.AbstractCoreShareFrameAll
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompLpDemo
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCore21CapHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCompLpOps Percolator.Verify.AbstractCoreWitness
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCompQueueShares
open Percolator.Verify.AbstractComp6Shares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractCoreShareFrameAll Percolator.Verify.TypedCoreMatcherHelpers

/-! ## 1. `LpExitSafeInv`: Tier-A Backing plus Share Safety, and the Exit Floor (#174, #176) -/

/-- Pure Layer-2 LP share-cap bound: pro-rata redemption of `burnShares ≤ totalShares`
    never exceeds available pool `cash`. -/
theorem lp_share_cap_le_cash {burnShares totalShares cash : Nat}
    (hLe : burnShares ≤ totalShares) (hPos : 0 < totalShares) :
    (burnShares * cash) / totalShares ≤ cash := by
  have hMul : burnShares * cash ≤ totalShares * cash := Nat.mul_le_mul_right cash hLe
  calc (burnShares * cash) / totalShares
      ≤ (totalShares * cash) / totalShares := Nat.div_le_div_right hMul
    _ = cash := Nat.mul_div_cancel_left cash hPos

/-- Combined Tier-A Core backing + LP share-safety invariant over `CompWorld`. -/
structure LpExitSafeInv (dexKey qMint vPda : Pubkey) (x : CompWorld) : Prop where
  core : TierAInv dexKey qMint vPda x.core
  shareSafe : ShareSafe x.shares

/-- **`LpExitSafeInv` is strictly stronger than `TierAInv`** (Issue #176): it implies `TierAInv`, and some
    world satisfies `TierAInv` while a tracked receipt queues more shares than it holds. -/
theorem lpExitSafe_strictly_stronger :
    (∀ dexKey qMint vPda x, LpExitSafeInv dexKey qMint vPda x → TierAInv dexKey qMint vPda x.core) ∧
    ∃ x : CompWorld, TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
        x.core ∧
      ¬ LpExitSafeInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda x :=
  ⟨fun _ _ _ _ h => h.core, ⟨witnessWorld, badShares⟩, core21_tierA_witness_inv,
    fun h => badShares_not_safe h.shareSafe⟩

/-- Every companion LP queue step preserves `LpExitSafeInv`. -/
theorem abstractLpStep_preserves_inv (dexKey qMint vPda : Pubkey) {x x' : CompWorld}
    (hI : LpExitSafeInv dexKey qMint vPda x) (hStep : PairStep AbstractLpStep InsQueueUpd x x') :
    LpExitSafeInv dexKey qMint vPda x' :=
  ⟨(abstractLpStep_core_eq hStep.1).symm ▸ hI.core, shareSafe_insQueue hI.shareSafe hStep.2⟩

/-- **Issue `#174` Post-`ResolveMarket` (`status = 2`) Delayed Exit Request**: on any resolved market, a
    companion queue step (`RequestWithdraw` / `CancelWithdraw`) is accepted, keeps the market record
    unchanged (still resolved, `resolvedNum ≤ resolvedDen`) and preserves `LpExitSafeInv`. -/
theorem post_resolve_delayed_exit_safe {dexKey qMint vPda mktKey : Pubkey} {x x' : CompWorld} {m : Market}
    (hI : LpExitSafeInv dexKey qMint vPda x)
    (hM : x.core.markets mktKey = some m) (hMD : m.dex = dexKey) (hRes : m.status = STATUS_RESOLVED)
    (hStep : PairStep AbstractLpStep InsQueueUpd x x') :
    LpExitSafeInv dexKey qMint vPda x' ∧ x'.core.markets mktKey = some m ∧
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat :=
  ⟨abstractLpStep_preserves_inv dexKey qMint vPda hI hStep, (abstractLpStep_core_eq hStep.1).symm ▸ hM,
    (hI.core.mktGlobal mktKey m hM hMD).2.2.2.2.2 hRes⟩

/-- **Exit floor under `LpExitSafeInv`** (Layer-2 payout model, independent of market status): every
    tracked receipt that burns `burn ≤ pending` queued shares is covered by its shares, is paid at most its
    snapshot `exitCap`, and is paid at least `⌊burn · exitCap / pending⌋` whenever the live pro-rata payout
    has not fallen below that cap. No compiled withdrawal step is tied to this bound yet. -/
theorem lpExitSafe_exit_floor {dexKey qMint vPda : Pubkey} {x : CompWorld}
    (hI : LpExitSafeInv dexKey qMint vPda x) {k : Pubkey} {r : ShareRec} (hr : x.shares k = some r)
    (hRec : r.isReceipt) {burn live : Nat} (hB : burn ≤ r.pending)
    (hLive : burn * r.exitCap / r.pending ≤ live) :
    burn ≤ r.shares ∧ burn * r.exitCap / r.pending ≤ exitPayout burn live r.exitCap r.pending ∧
      exitPayout burn live r.exitCap r.pending ≤ r.exitCap :=
  exit_floor hI.shareSafe hr hRec hB hLive

/-! ## 2. Genuine Relational Rely-Guarantee Instantiation (Core 21-Op + Compiled LP + External) -/

/-- Environment transition that never mutates Core-owned accounts and never debits the DEX vault PDA. -/
def NoCoreMutNoVaultDebit (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  w'.dex = w.dex ∧ w'.markets = w.markets ∧ w'.portfolios = w.portfolios ∧
  ∀ d vBal, w.dex dexKey = some d → w.splBalances d.vaultPda = some vBal →
    ∃ vBal', w'.splBalances d.vaultPda = some vBal' ∧ vBal ≤ vBal'

/-- External SPL & Clock step: slot advance, non-vault SPL transfer, or vault SPL donation. -/
inductive ExternalStep (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | slotAdvance {w : AbstractWorld} (s' : Nat) : w.slot ≤ s' → ExternalStep dexKey w { w with slot := s' }
  | splTransfer {w : AbstractWorld} (src dst : Pubkey) (sBal dBal : Nat) :
      (∀ d, w.dex dexKey = some d → src ≠ d.vaultPda ∧ dst ≠ d.vaultPda) →
      ExternalStep dexKey w { w with splBalances := mapUpdate (mapUpdate w.splBalances src sBal) dst dBal }
  | vaultDonation {w : AbstractWorld} (d : Dex) (vBal amt : Nat) : w.dex dexKey = some d →
      w.splBalances d.vaultPda = some vBal →
      ExternalStep dexKey w { w with splBalances := mapUpdate w.splBalances d.vaultPda (vBal + amt) }

private theorem tierAInv_of_noCoreMut {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hNC : NoCoreMutNoVaultDebit dexKey w w') :
    TierAInv dexKey qMint vPda w' := by
  obtain ⟨hD, hM, hP, hV⟩ := hNC
  obtain ⟨⟨d, v, hDk, hCon, hSpl, hLe, hQ, hVP, hCap⟩, hMk⟩ := hI
  obtain ⟨v', hSpl', hMon⟩ := hV d v hDk hSpl
  exact ⟨⟨d, v', hD.symm ▸ hDk, hCon, hSpl', Nat.le_trans hLe hMon, hQ, hVP, pflCap_of_eq hCap hP rfl⟩,
    fun k x hx hDex => hMk k x (hM ▸ hx) hDex⟩

private theorem externalStep_noCoreMut {dexKey : Pubkey} {w w' : AbstractWorld}
    (hStep : ExternalStep dexKey w w') : NoCoreMutNoVaultDebit dexKey w w' := by
  rcases hStep with ⟨_, _⟩ | ⟨_, _, _, _, hNe⟩ | ⟨d0, v0, amt, hD0, hV0⟩
  · exact ⟨rfl, rfl, rfl, fun _ v _ hv => ⟨v, hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => ⟨v, ((mapUpdate_ne _ _ (Ne.symm (hNe d hD).2)).trans
      (mapUpdate_ne _ _ (Ne.symm (hNe d hD).1))).trans hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => by
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain rfl := Option.some.inj (hv.symm.trans hV0)
      exact ⟨v + amt, mapUpdate_self .., Nat.le_add_right _ _⟩⟩

/-- The three step relations of the M9 system over `CompWorld`. -/
abbrev CoreS (dexKey : Pubkey) := PairStep (AbstractCore21Step dexKey) ShareId
abbrev LpS := PairStep AbstractLpStep InsQueueUpd
abbrev ExtS (dexKey : Pubkey) := PairStep (NoCoreMutNoVaultDebit dexKey) ShareId

private theorem inv_coreS {dexKey qMint vPda : Pubkey} {x x' : CompWorld}
    (hI : LpExitSafeInv dexKey qMint vPda x) (h : CoreS dexKey x x') : LpExitSafeInv dexKey qMint vPda x' :=
  ⟨(abstractCore21Step_tierA dexKey qMint vPda _ _ hI.core h.1).1, shareSafe_shareId hI.shareSafe h.2⟩
private theorem inv_extS {dexKey qMint vPda : Pubkey} {x x' : CompWorld}
    (hI : LpExitSafeInv dexKey qMint vPda x) (h : ExtS dexKey x x') : LpExitSafeInv dexKey qMint vPda x' :=
  ⟨tierAInv_of_noCoreMut hI.core h.1, shareSafe_shareId hI.shareSafe h.2⟩

/-- Core 21-opcode `RGModule CompWorld` with genuine relational Rely/Guarantee predicates. -/
def core21RGModule (dexKey qMint vPda : Pubkey) : RGModule CompWorld where
  step := CoreS dexKey
  rely := fun x x' => LpS x x' ∨ ExtS dexKey x x'
  guar := CoreS dexKey
  inv := LpExitSafeInv dexKey qMint vPda
  guar_sound := fun _ _ _ h => h
  inv_step := fun _ _ hI hS => inv_coreS hI hS
  inv_rely := fun _ _ hI hR => hR.elim (abstractLpStep_preserves_inv dexKey qMint vPda hI) (inv_extS hI)

/-- Compiled `InsuranceLp` & `BufferLp` companion `RGModule CompWorld`. -/
def compLpRGModule (dexKey qMint vPda : Pubkey) : RGModule CompWorld where
  step := LpS
  rely := fun x x' => CoreS dexKey x x' ∨ ExtS dexKey x x'
  guar := LpS
  inv := LpExitSafeInv dexKey qMint vPda
  guar_sound := fun _ _ _ h => h
  inv_step := fun _ _ hI hS => abstractLpStep_preserves_inv dexKey qMint vPda hI hS
  inv_rely := fun _ _ hI hR => hR.elim (inv_coreS hI) (inv_extS hI)

/-- External SPL & Clock runtime `RGModule CompWorld` with `NoCoreMutNoVaultDebit` guarantee. -/
def externalRGModule (dexKey qMint vPda : Pubkey) : RGModule CompWorld where
  step := PairStep (ExternalStep dexKey) ShareId
  rely := fun x x' => CoreS dexKey x x' ∨ LpS x x'
  guar := ExtS dexKey
  inv := LpExitSafeInv dexKey qMint vPda
  guar_sound := fun _ _ _ h => ⟨externalStep_noCoreMut h.1, h.2⟩
  inv_step := fun _ _ hI hS => inv_extS hI ⟨externalStep_noCoreMut hS.1, hS.2⟩
  inv_rely := fun _ _ hI hR => hR.elim (inv_coreS hI) (abstractLpStep_preserves_inv dexKey qMint vPda hI)

/-- Full 3-program Rely-Guarantee roster: Core 21-op (0), Compiled LP Companion (1), External (2). -/
def fullModules (dexKey qMint vPda : Pubkey) (i : Fin 3) : RGModule CompWorld :=
  match i.val with
  | 0 => core21RGModule dexKey qMint vPda
  | 1 => compLpRGModule dexKey qMint vPda
  | _ => externalRGModule dexKey qMint vPda

/-- All 3 modules are pairwise Rely-Guarantee compatible (`(Ms i).guar ≤ (Ms j).rely`). -/
theorem fullModules_compat (dexKey qMint vPda : Pubkey) :
    PairwiseCompatible (fullModules dexKey qMint vPda) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hNe _ _ hG
  have hNe' : i ≠ j := fun h => hNe (Fin.ext h)
  rcases i with _ | _ | _ | i
  · rcases j with _ | _ | _ | j
    · exact absurd rfl hNe'
    · exact Or.inl hG
    · exact Or.inl hG
    · omega
  · rcases j with _ | _ | _ | j
    · exact Or.inl hG
    · exact absurd rfl hNe'
    · exact Or.inr hG
    · omega
  · rcases j with _ | _ | _ | j
    · exact Or.inr hG
    · exact Or.inr hG
    · exact absurd rfl hNe'
    · omega
  · omega

private theorem fullModules_inv_eq (dexKey qMint vPda : Pubkey) (i : Fin 3) :
    (fullModules dexKey qMint vPda i).inv = LpExitSafeInv dexKey qMint vPda := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · omega

/-- Pure Layer-2 N-program trace preservation via `rg_n_compose`. -/
theorem abstract_full_rg_trace (dexKey qMint vPda : Pubkey)
    {x₀ xₙ : CompWorld} (hInv₀ : ∀ i, (fullModules dexKey qMint vPda i).inv x₀)
    (hTr : AbstractRelyGuarantee.Star (MultiModuleStep (fullModules dexKey qMint vPda)) x₀ xₙ) :
    ∀ i, (fullModules dexKey qMint vPda i).inv xₙ :=
  rg_n_compose (fullModules dexKey qMint vPda) (fullModules_compat dexKey qMint vPda) hInv₀ hTr

/-! ## 3. Compiled Multi-Program Trace Lift (`rg_lifts_compiled`) & Non-Vacuity Witness -/

/-- Concrete external runtime step over `AccountDb` (monotone clock slot advance, never `abstractOf`). -/
inductive CompiledExternalStep : AccountDb → AccountDb → Prop where
  | slotAdvance {c : AccountDb} (s' : UInt64) (hLe : c.slot.toNat ≤ s'.toNat) :
      CompiledExternalStep c { c with slot := s' }

/-- Interleaved compiled concrete step over `AccountDb` for Core (21 ops) +
    Compiled `InsuranceLp`/`BufferLp` Companion queue ops + Concrete External Clock. No step carries a
    share-frame premise: the share frame of Core steps is derived (`compiledCore21_sharesFrame`). -/
inductive CompiledFullStep (coreProgId compProgId dexKey : Pubkey)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'
  | compLp {c c' : AccountDb} : CompiledCompLpStep coreProgId compProgId hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'
  | external {c c' : AccountDb} : CompiledExternalStep c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'

/-- Layer-1 forward simulation for the compiled 3-program interleaved system over `CompWorld`. -/
theorem compiled_full_refines (coreProgId compProgId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) (hSep : CoreSep coreProgId [compProgId])
    (hMod : MatcherPreservesModule compProgId hCpi) :
    RefinesStep (AbsRelS coreProgId [compProgId])
      (CompiledFullStep coreProgId compProgId dexKey hCpi)
      (MultiModuleStep (fullModules dexKey qMint vPda)) := by
  rintro c c' x hR (hC | hLp | hExt)
  · exact let ⟨x', hR', hA⟩ := refines_pair_rel (S := ShareId) (compiled_core21_refines coreProgId dexKey hCpi)
            (fun _ _ _ hRw h => compiledCore21_sharesFrame hSep
              (fun q hq => List.mem_singleton.mp hq ▸ hMod) hRw h) c c' x hR hC
          ⟨x', hR', .step (0 : Fin 3) hA⟩
  · exact let ⟨x', hR', hA⟩ := compiled_compLp_refinesS coreProgId compProgId hCpi (by simp) c c' x hR hLp
          ⟨x', hR', .step (1 : Fin 3) hA⟩
  · cases hExt with
    | slotAdvance s' hLe =>
      exact ⟨⟨{ x.core with slot := s'.toNat }, x.shares⟩,
        ⟨⟨rfl, hR.1.dexRel, hR.1.mktRel, hR.1.pflRel, hR.1.splRel⟩, hR.2⟩,
        .step (2 : Fin 3) ⟨.slotAdvance s'.toNat (hR.1.slotEq ▸ hLe), rfl⟩⟩

/-- **Compiled Multi-Program Rely-Guarantee Trace Theorem**: arbitrary interleaved compiled traces
    of all 21 Core opcodes + compiled `InsuranceLp`/`BufferLp` companion queue ops + External Clock
    preserve `LpExitSafeInv`: Core's Tier-A vault backing / 5-bucket conservation AND share safety of every
    tracked receipt (hence the exit floor of `AbstractComp6Shares.exit_floor`). -/
theorem compiled_full_rg_trace (coreProgId compProgId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) (hSep : CoreSep coreProgId [compProgId])
    (hMod : MatcherPreservesModule compProgId hCpi) {c₀ cₙ : AccountDb} {x₀ : CompWorld}
    (hR₀ : AbsRelS coreProgId [compProgId] c₀ x₀) (hInv₀ : LpExitSafeInv dexKey qMint vPda x₀)
    (hTr : AbstractRelyGuarantee.Star
      (CompiledFullStep coreProgId compProgId dexKey hCpi) c₀ cₙ) :
    ∃ xₙ, AbsRelS coreProgId [compProgId] cₙ xₙ ∧ LpExitSafeInv dexKey qMint vPda xₙ := by
  obtain ⟨xₙ, hRₙ, hInvₙ⟩ := rg_lifts_compiled (fullModules dexKey qMint vPda)
    (compiled_full_refines coreProgId compProgId dexKey qMint vPda hCpi hSep hMod)
    (fullModules_compat dexKey qMint vPda) hR₀
    (fun i => (fullModules_inv_eq dexKey qMint vPda i).symm ▸ hInv₀) hTr
  exact ⟨xₙ, hRₙ, hInvₙ (1 : Fin 3)⟩

/-- **Assumption-free Core-only corollary**: `TierAInv` alone, no deployment premise or `ShareSafe`. -/
theorem compiled_full_tierA_trace (coreProgId compProgId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld} (hR₀ : AbsRel coreProgId c₀ w₀)
    (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractRelyGuarantee.Star (CompiledFullStep coreProgId compProgId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ :=
  sim_lifts_inv (AStep := fun w w' => TierAInv dexKey qMint vPda w → TierAInv dexKey qMint vPda w') (by
    rintro c c' w hR (hC | hLp | ⟨s', hLe⟩)
    · exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
            ⟨w', hR', fun hI => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hA).1⟩
    · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId compProgId hCpi c c' w hR hLp
            ⟨w', hR', fun hI => abstractLpStep_core_eq hA ▸ hI⟩
    · exact ⟨{ w with slot := s'.toNat }, ⟨rfl, hR.dexRel, hR.mktRel, hR.pflRel, hR.splRel⟩, fun hI =>
        tierAInv_of_noCoreMut hI (externalStep_noCoreMut (.slotAdvance s'.toNat (hR.slotEq ▸ hLe)))⟩)
    (fun _ _ hI h => h hI) hR₀ hI₀ hTr

/-- Concrete non-vacuity witness on `AbstractCoreWitness.witnessWorld` paired with the empty share map. -/
theorem compLp_demo_witness_inv :
    LpExitSafeInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
      ⟨witnessWorld, fun _ => none⟩ :=
  ⟨core21_tierA_witness_inv, shareSafe_empty⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompLpDemo."
end Percolator.Verify.AbstractCompLpDemo
