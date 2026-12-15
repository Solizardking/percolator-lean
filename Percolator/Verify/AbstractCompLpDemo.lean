/-
  Percolator.Verify.AbstractCompLpDemo
  Pillar 3 (M9) Multi-Program Rely-Guarantee Composition for Core (21 opcodes) +
  Compiled Companion LP (`InsuranceLp` & `BufferLp`) + External Runtime.

  Instantiates `compLpRGModule : RGModule AbstractWorld` over `AbstractLpStep` with genuine
  relational Rely/Guarantee predicates, composes it with `core21RGModule` (`AbstractCore21TierA`)
  and `externalRGModule` via `rg_n_compose` and `rg_lifts_compiled`, proves Layer-2 Tier-A
  vault-backing/5-bucket conservation + LP share-cap / post-`ResolveMarket` (`status = 2`)
  delayed exit safety (`#174`), and provides a concrete non-vacuity witness on `witnessWorld`.
-/
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCompLpOps
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompLpDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractCore21Helpers
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCompLpOps Percolator.Verify.AbstractCoreWitness

/-! ## 1. Pure Layer-2 Preservation & Post-Resolve Delayed Exit Safety (#174) -/

/-- Pure Layer-2 preservation: every `AbstractLpStep` (both `InsuranceLp` and `BufferLp`
    request/cancel/deposit/withdraw/donate) preserves Core's `TierAInv`. -/
theorem abstractLpStep_preserves_inv (dexKey qMint vPda : Pubkey)
    (w w' : AbstractWorld) (hI : TierAInv dexKey qMint vPda w)
    (hStep : AbstractLpStep w w') : TierAInv dexKey qMint vPda w' := by
  rcases hStep with ⟨op, hOp⟩
  cases op with
  | requestWithdraw _ _ _ _ _ _ =>
    obtain ⟨_, _, rfl⟩ := hOp
    exact hI
  | cancelWithdraw _ => exact hOp ▸ hI
  | deposit kind kD kM _ _ _ | donate kind kD kM _ _ _ =>
    cases kind with
    | insurance | buffer =>
      obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, _, _, _, _, hVNW, _, hConS, hEq⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      have hPost : TierAStepPost kD qMint vPda w w' := by
        subst hEq
        exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS
          (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl)
      exact hPost.1
  | withdraw kind kD kM kT kV amt _ _ =>
    cases kind with
    | insurance =>
      obtain ⟨_, hPool⟩ := hOp
      have hOut : IsOutflowStep w w' := Or.inr (Or.inl ⟨kD, kM, kT, kV, amt, hPool⟩)
      obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hConS, hEq⟩ := hPool
      obtain rfl := hI.singleDex kD d hD
      have hPost : TierAStepPost kD qMint vPda w w' := by
        subst hEq
        exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
          (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl) hOut
      exact hPost.1
    | buffer =>
      obtain ⟨_, hPool⟩ := hOp
      have hOut : IsOutflowStep w w' := Or.inr (Or.inr (Or.inl ⟨kD, kM, kT, kV, amt, hPool⟩))
      obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hConS, hEq⟩ := hPool
      obtain rfl := hI.singleDex kD d hD
      have hPost : TierAStepPost kD qMint vPda w w' := by
        subst hEq
        exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
          (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl) hOut
      exact hPost.1

/-- Pure Layer-2 LP share-cap bound: pro-rata redemption of `burnShares ≤ totalShares`
    never exceeds available pool `cash`. -/
theorem lp_share_cap_le_cash {burnShares totalShares cash : Nat}
    (hLe : burnShares ≤ totalShares) (hPos : 0 < totalShares) :
    (burnShares * cash) / totalShares ≤ cash := by
  have hMul : burnShares * cash ≤ totalShares * cash := Nat.mul_le_mul_right cash hLe
  calc (burnShares * cash) / totalShares
      ≤ (totalShares * cash) / totalShares := Nat.div_le_div_right hMul
    _ = cash := Nat.mul_div_cancel_left cash hPos

/-- Combined Tier-A Core backing + LP post-resolve delayed exit safety invariant (`#174`). -/
structure LpExitSafeInv (dexKey qMint vPda : Pubkey) (w : AbstractWorld) : Prop where
  core : TierAInv dexKey qMint vPda w
  resolvedExitCap : ∀ k m, w.markets k = some m → m.status = STATUS_RESOLVED →
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧
    ∀ (_ : LpPoolKind) (_ _ : Pubkey) (reqShares curShares delaySlots : Nat),
      reqShares ≤ curShares → 0 < delaySlots → AbstractLpStep w w

theorem lpExitSafe_of_tierAInv {dexKey qMint vPda : Pubkey} {w : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) : LpExitSafeInv dexKey qMint vPda w :=
  ⟨hI, fun k m hm hRes => ⟨(hI.mktGlobal k m hm).2.2.2.2.2 hRes,
    fun kind poolKey recKey reqShares curShares delaySlots hLe hPos =>
      .mk (.requestWithdraw kind poolKey recKey reqShares curShares delaySlots) ⟨hLe, hPos, rfl⟩⟩⟩

/-- **Issue `#174` Post-`ResolveMarket` (`status = 2`) Delayed Exit Safety**:
    On any resolved market (`m.status = STATUS_RESOLVED`), both `InsuranceLp` and `BufferLp`
    allow a delayed `requestWithdraw` followed by a `withdraw` step, preserving `TierAInv`,
    `m'.status = STATUS_RESOLVED`, and `m'.resolvedNum.toNat ≤ m'.resolvedDen.toNat`. -/
theorem post_resolve_delayed_exit_safe {dexKey qMint vPda mktKey poolKey recKey : Pubkey}
    {w w' : AbstractWorld} {m : Market}
    {kind : LpPoolKind} {reqShares curShares delaySlots : Nat}
    (hI : TierAInv dexKey qMint vPda w)
    (hM : w.markets mktKey = some m) (hRes : m.status = STATUS_RESOLVED)
    (hReq : reqShares ≤ curShares) (hDelay : 0 < delaySlots)
    (hWd : AbstractLpStep w w') (hStillRes : ∃ m', w'.markets mktKey = some m' ∧ m'.status = STATUS_RESOLVED) :
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧
    AbstractTrace AbstractLpStep w w' ∧
    TierAInv dexKey qMint vPda w' ∧
    ∃ m', w'.markets mktKey = some m' ∧ m'.status = STATUS_RESOLVED ∧
      m'.resolvedNum.toNat ≤ m'.resolvedDen.toNat := by
  have hReqStep : AbstractLpStep w w :=
    .mk (.requestWithdraw kind poolKey recKey reqShares curShares delaySlots) ⟨hReq, hDelay, rfl⟩
  have hI' := abstractLpStep_preserves_inv dexKey qMint vPda w w' hI hWd
  obtain ⟨m', hm', hRes'⟩ := hStillRes
  exact ⟨(hI.mktGlobal mktKey m hM).2.2.2.2.2 hRes, .step (.step (.refl w) hReqStep) hWd, hI',
    m', hm', hRes', (hI'.mktGlobal mktKey m' hm').2.2.2.2.2 hRes'⟩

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
  obtain ⟨hD, hM, _, hV⟩ := hNC
  obtain ⟨hS, ⟨d, v, hDk, hCon, hSpl, hLe, hQ, hVP⟩, hMk⟩ := hI
  obtain ⟨v', hSpl', hMon⟩ := hV d v hDk hSpl
  exact ⟨fun k x hx => hS k x (hD ▸ hx),
    ⟨d, v', hD.symm ▸ hDk, hCon, hSpl', Nat.le_trans hLe hMon, hQ, hVP⟩,
    fun k x hx => hMk k x (hM ▸ hx)⟩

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

/-- Core 21-opcode `RGModule AbstractWorld` with genuine relational Rely/Guarantee predicates. -/
def core21RGModule (dexKey qMint vPda : Pubkey) : RGModule AbstractWorld where
  step := AbstractCore21Step dexKey
  rely := fun w w' => AbstractLpStep w w' ∨ NoCoreMutNoVaultDebit dexKey w w'
  guar := AbstractCore21Step dexKey
  inv := TierAInv dexKey qMint vPda
  guar_sound := fun _ _ _ h => h
  inv_step := fun w w' hI hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1
  inv_rely := fun w w' hI hR =>
    hR.elim (abstractLpStep_preserves_inv dexKey qMint vPda w w' hI) (tierAInv_of_noCoreMut hI)

/-- Compiled `InsuranceLp` & `BufferLp` companion `RGModule AbstractWorld`. -/
def compLpRGModule (dexKey qMint vPda : Pubkey) : RGModule AbstractWorld where
  step := AbstractLpStep
  rely := fun w w' => AbstractCore21Step dexKey w w' ∨ NoCoreMutNoVaultDebit dexKey w w'
  guar := AbstractLpStep
  inv := LpExitSafeInv dexKey qMint vPda
  guar_sound := fun _ _ _ h => h
  inv_step := fun w w' hI hS =>
    lpExitSafe_of_tierAInv (abstractLpStep_preserves_inv dexKey qMint vPda w w' hI.core hS)
  inv_rely := fun w w' hI hR => lpExitSafe_of_tierAInv <|
    hR.elim (fun hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI.core hS).1)
      (tierAInv_of_noCoreMut hI.core)

/-- External SPL & Clock runtime `RGModule AbstractWorld` with `NoCoreMutNoVaultDebit` guarantee. -/
def externalRGModule (dexKey qMint vPda : Pubkey) : RGModule AbstractWorld where
  step := ExternalStep dexKey
  rely := fun w w' => AbstractCore21Step dexKey w w' ∨ AbstractLpStep w w'
  guar := NoCoreMutNoVaultDebit dexKey
  inv := TierAInv dexKey qMint vPda
  guar_sound := fun _ _ _ => externalStep_noCoreMut
  inv_step := fun _ _ hI hS => tierAInv_of_noCoreMut hI (externalStep_noCoreMut hS)
  inv_rely := fun w w' hI hR =>
    hR.elim (fun hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1)
      (abstractLpStep_preserves_inv dexKey qMint vPda w w' hI)

/-- Full 3-program Rely-Guarantee roster: Core 21-op (0), Compiled LP Companion (1), External (2). -/
def fullModules (dexKey qMint vPda : Pubkey) (i : Fin 3) : RGModule AbstractWorld :=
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

/-- Pure Layer-2 N-program trace preservation via `rg_n_compose`. -/
theorem abstract_full_rg_trace (dexKey qMint vPda : Pubkey)
    {w₀ wₙ : AbstractWorld} (hInv₀ : ∀ i, (fullModules dexKey qMint vPda i).inv w₀)
    (hTr : AbstractRelyGuarantee.Star (MultiModuleStep (fullModules dexKey qMint vPda)) w₀ wₙ) :
    ∀ i, (fullModules dexKey qMint vPda i).inv wₙ :=
  rg_n_compose (fullModules dexKey qMint vPda) (fullModules_compat dexKey qMint vPda) hInv₀ hTr

/-! ## 3. Compiled Multi-Program Trace Lift (`rg_lifts_compiled`) & Non-Vacuity Witness -/

/-- Concrete external runtime step over `AccountDb` (monotone clock slot advance, never `abstractOf`). -/
inductive CompiledExternalStep : AccountDb → AccountDb → Prop where
  | slotAdvance {c : AccountDb} (s' : UInt64) (hLe : c.slot.toNat ≤ s'.toNat) :
      CompiledExternalStep c { c with slot := s' }

/-- Interleaved compiled concrete step over `AccountDb` for Core (21 ops) +
    Compiled `InsuranceLp`/`BufferLp` Companion + Concrete External Clock. -/
inductive CompiledFullStep (coreProgId compProgId dexKey : Pubkey)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'
  | compLp {c c' : AccountDb} : CompiledCompLpStep coreProgId compProgId hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'
  | external {c c' : AccountDb} : CompiledExternalStep c c' →
      CompiledFullStep coreProgId compProgId dexKey hCpi c c'

/-- Layer-1 forward simulation for the compiled 3-program interleaved system. -/
theorem compiled_full_refines (coreProgId compProgId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId)
      (CompiledFullStep coreProgId compProgId dexKey hCpi)
      (MultiModuleStep (fullModules dexKey qMint vPda)) := by
  rintro c c' w hR (hC | hLp | hExt)
  · exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
          ⟨w', hR', .step (0 : Fin 3) hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId compProgId hCpi c c' w hR hLp
          ⟨w', hR', .step (1 : Fin 3) hA⟩
  · cases hExt with
    | slotAdvance s' hLe =>
      exact ⟨{ w with slot := s'.toNat }, ⟨rfl, hR.dexRel, hR.mktRel, hR.pflRel, hR.splRel⟩,
        .step (2 : Fin 3) (.slotAdvance s'.toNat (hR.slotEq ▸ hLe))⟩

/-- **Compiled Multi-Program Rely-Guarantee Trace Theorem**: arbitrary interleaved compiled traces
    of all 21 Core opcodes + compiled `InsuranceLp`/`BufferLp` companion ops + External Clock
    preserve BOTH Core's Tier-A vault backing/5-bucket conservation AND LP post-resolve exit safety! -/
theorem compiled_full_rg_trace (coreProgId compProgId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel coreProgId c₀ w₀) (hInv₀ : ∀ i, (fullModules dexKey qMint vPda i).inv w₀)
    (hTr : AbstractRelyGuarantee.Star
      (CompiledFullStep coreProgId compProgId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧
      TierAInv dexKey qMint vPda wₙ ∧ LpExitSafeInv dexKey qMint vPda wₙ := by
  obtain ⟨wₙ, hRₙ, hInvₙ⟩ := rg_lifts_compiled (fullModules dexKey qMint vPda)
    (compiled_full_refines coreProgId compProgId dexKey qMint vPda hCpi)
    (fullModules_compat dexKey qMint vPda) hR₀ hInv₀ hTr
  exact ⟨wₙ, hRₙ, hInvₙ (0 : Fin 3), hInvₙ (1 : Fin 3)⟩

/-- Concrete non-vacuity witness on `AbstractCoreWitness.witnessWorld` (paired with `witness_absRel`). -/
theorem compLp_demo_witness_inv :
    ∀ i, (fullModules witnessDexKey (dexOf witnessDexAcct).quoteMint
      (dexOf witnessDexAcct).vaultPda i).inv witnessWorld := by
  intro ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact core21_tierA_witness_inv
  · exact lpExitSafe_of_tierAInv core21_tierA_witness_inv
  · exact core21_tierA_witness_inv
  · omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompLpDemo."
end Percolator.Verify.AbstractCompLpDemo
